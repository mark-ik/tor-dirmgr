//! Net document storage backed by redb, a pure-Rust embedded database.
//!
//! We store most objects in redb tables, except for very large ones
//! (consensuses), which we store as "blob" files in a separate directory so
//! that they can be memory-mapped.
//!
//! A blob is always written before the row that names it, and a row is always
//! removed before its blob.  So a crash can leave an unreferenced blob, which
//! [`RedbStore::remove_unreferenced_blobs`] cleans up.  A blob can also vanish
//! from under its row if something else empties the cache directory; readers
//! treat such a row as absent.

use super::ExpirationConfig;
use crate::docmeta::{AuthCertMeta, ConsensusMeta};
use crate::err::ReadOnlyStorageError;
use crate::storage::{InputString, Store};
use crate::{Error, Result};

use fs_mistrust::CheckedDir;
use tor_basic_utils::PathExt as _;
use tor_error::{into_internal, warn_report};
use tor_netdoc::doc::authcert::AuthCertKeyIds;
use tor_netdoc::doc::microdesc::MdDigest;
use tor_netdoc::doc::netstatus::{ConsensusFlavor, Lifetime, ProtoStatuses};
#[cfg(feature = "routerdesc")]
use tor_netdoc::doc::routerdesc::RdDigest;
use web_time_compat::SystemTimeExt;

#[cfg(feature = "bridge-client")]
pub(crate) use {crate::storage::CachedBridgeDescriptor, tor_guardmgr::bridge::BridgeConfig};

use std::collections::{HashMap, HashSet};
use std::fs::OpenOptions;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::SystemTime;

use fslock_guard::LockFileGuard;
use redb::{
    Database, DatabaseError, Key, ReadOnlyDatabase, ReadTransaction, ReadableDatabase,
    ReadableTable, TableDefinition, Value, WriteTransaction,
};
use time::OffsetDateTime;
use tracing::{trace, warn};

/// A point in time, in nanoseconds since the Unix epoch.
type Nanos = i128;

/// The version of the table layout, under [`SCHEMA_KEY`].
const SCHEMA: TableDefinition<'_, &str, u32> = TableDefinition::new("schema");
/// The only key of [`SCHEMA`].
const SCHEMA_KEY: &str = "tor-dir-storage";
/// Version number of the table layout that this code writes and reads.
const SCHEMA_VERSION: u32 = 1;

/// A row of [`CONSENSUSES`]: valid-after, fresh-until, valid-until, flavor,
/// pending, SHA3-256 of the signed part.
type ConsensusRow = (Nanos, Nanos, Nanos, &'static str, bool, [u8; 32]);
/// Consensuses, by SHA3-256 of the whole document.
const CONSENSUSES: TableDefinition<'_, [u8; 32], ConsensusRow> =
    TableDefinition::new("consensuses");
/// The key of [`AUTHCERTS`]: identity and signing key fingerprints.
type AuthCertKey = ([u8; 20], [u8; 20]);
/// Authority certificates, by identity and signing key fingerprints: published,
/// expires, contents.
const AUTHCERTS: TableDefinition<'_, AuthCertKey, (Nanos, Nanos, &str)> =
    TableDefinition::new("authcerts");
/// Microdescriptors, by SHA-256: last listed, contents.
const MICRODESCS: TableDefinition<'_, [u8; 32], (Nanos, &str)> = TableDefinition::new("microdescs");
/// Router descriptors, by SHA-1: published, contents.
const ROUTERDESCS: TableDefinition<'_, [u8; 20], (Nanos, &str)> =
    TableDefinition::new("routerdescs");
/// Bridge descriptors, by bridge line: fetched, until, contents.
pub(crate) const BRIDGEDESCS: TableDefinition<'_, &str, (Nanos, Nanos, &str)> =
    TableDefinition::new("bridgedescs");
/// The latest protocol recommendations: valid-after, JSON.
const PROTOCOLS: TableDefinition<'_, (), (Nanos, &str)> = TableDefinition::new("protocols");

/// Convert a time to its stored form.
fn nanos(when: SystemTime) -> Nanos {
    OffsetDateTime::from(when).unix_timestamp_nanos()
}

/// Convert a time back from its stored form.
fn from_nanos(when: Nanos) -> Result<SystemTime> {
    OffsetDateTime::from_unix_timestamp_nanos(when)
        .map(SystemTime::from)
        .map_err(|_| Error::CacheCorruption("time out of range in database"))
}

/// The name of the blob file that holds a consensus.
fn blob_name(flavor: &str, digest: &[u8; 32]) -> String {
    format!("con_{}_sha3-256-{}", flavor, hex::encode(digest))
}

/// The database, as far as this process can use it.
enum Db {
    /// We hold the lock, and can write.
    ReadWrite(Arc<Database>),
    /// We can read, because no other process is writing.
    ReadOnly(ReadOnlyDatabase),
    /// Another process is writing.  redb doesn't share a database between a
    /// writer and readers, so the cache looks empty until we get the lock.
    Busy,
}

/// Local directory cache using redb.
pub(crate) struct RedbStore {
    /// The database.
    db: Db,
    /// Location of the database, used to reopen it.
    db_path: PathBuf,
    /// Location to store blob files.
    blob_dir: CheckedDir,
    /// Location of the lockfile that keeps other processes from writing to the
    /// database and the blob directory.
    lock_path: PathBuf,
    /// The lock, if we have it.
    lock: Option<LockFileGuard>,
}

/// Open a database that another process may be writing to.
fn open_readonly(path: &Path) -> Result<Db> {
    if !path.try_exists().map_err(Error::from_lockfile)? {
        return Err(ReadOnlyStorageError::NoDatabase.into());
    }
    let db = match ReadOnlyDatabase::open(path) {
        Ok(db) => db,
        Err(DatabaseError::DatabaseAlreadyOpen) => return Ok(Db::Busy),
        Err(e) => return Err(e.into()),
    };
    let found = schema_version(&db.begin_read()?)?;
    match found {
        None => Err(ReadOnlyStorageError::NoDatabase.into()),
        Some(SCHEMA_VERSION) => Ok(Db::ReadOnly(db)),
        Some(schema) => Err(ReadOnlyStorageError::IncompatibleSchema {
            schema,
            supported: SCHEMA_VERSION,
        }
        .into()),
    }
}

/// Open or create a database for which we hold the lock.
fn open_readwrite(path: &Path) -> Result<Db> {
    let db = Database::create(path)?;
    let tx = db.begin_write()?;
    {
        let mut schema = tx.open_table(SCHEMA)?;
        let found = schema.get(SCHEMA_KEY)?.map(|version| version.value());
        match found {
            None => {
                schema.insert(SCHEMA_KEY, SCHEMA_VERSION)?;
            }
            Some(SCHEMA_VERSION) => {}
            Some(schema) => {
                return Err(Error::UnrecognizedSchema {
                    schema,
                    supported: SCHEMA_VERSION,
                });
            }
        }
        tx.open_table(CONSENSUSES)?;
        tx.open_table(AUTHCERTS)?;
        tx.open_table(MICRODESCS)?;
        tx.open_table(ROUTERDESCS)?;
        tx.open_table(BRIDGEDESCS)?;
        tx.open_table(PROTOCOLS)?;
    }
    tx.commit()?;
    Ok(Db::ReadWrite(Arc::new(db)))
}

/// Read the layout version of an open database.
fn schema_version(tx: &ReadTransaction) -> Result<Option<u32>> {
    match tx.open_table(SCHEMA) {
        Ok(schema) => Ok(schema.get(SCHEMA_KEY)?.map(|version| version.value())),
        Err(redb::TableError::TableDoesNotExist(_)) => Ok(None),
        Err(e) => Err(e.into()),
    }
}

/// Remove every row of `table` for which `keep` is false.
fn retain<K: Key + 'static, V: Value + 'static>(
    tx: &WriteTransaction,
    table: TableDefinition<'_, K, V>,
    keep: impl for<'a> Fn(V::SelfType<'a>) -> bool,
) -> Result<()> {
    tx.open_table(table)?.retain(|_, row| keep(row))?;
    Ok(())
}

impl RedbStore {
    /// Construct or open a new RedbStore at some location on disk.
    /// The provided location must be a directory, or a possible
    /// location for a directory: the directory will be created if
    /// necessary.
    ///
    /// If readonly is true, the result will be a read-only store.
    /// Otherwise, when readonly is false, the result may be
    /// read-only or read-write, depending on whether we can acquire
    /// the lock.
    pub(crate) fn from_path_and_mistrust<P: AsRef<Path>>(
        path: P,
        mistrust: &fs_mistrust::Mistrust,
        readonly: bool,
    ) -> Result<Self> {
        let path = path.as_ref();
        let db_path = path.join("dir.redb");
        let blob_path = path.join("dir_blobs/");
        let lock_path = path.join("dir.lock");

        let verifier = mistrust.verifier().permit_readable().check_content();
        let blob_dir = if readonly {
            verifier.secure_dir(blob_path)?
        } else {
            verifier.make_secure_dir(blob_path)?
        };

        // Check permissions on the database and lock files; don't require them
        // to exist.
        for p in [&lock_path, &db_path] {
            match mistrust
                .verifier()
                .permit_readable()
                .require_file()
                .check(p)
            {
                Ok(()) | Err(fs_mistrust::Error::NotFound(_)) => {}
                Err(e) => return Err(e.into()),
            }
        }

        let lock = if readonly {
            None
        } else {
            LockFileGuard::try_lock(&lock_path).map_err(Error::from_lockfile)?
        };
        let db = if lock.is_some() {
            open_readwrite(&db_path)?
        } else {
            open_readonly(&db_path)?
        };
        Ok(RedbStore {
            db,
            db_path,
            blob_dir,
            lock_path,
            lock,
        })
    }

    /// Start reading, unless another process is writing.
    fn read(&self) -> Result<Option<ReadTransaction>> {
        Ok(match &self.db {
            Db::ReadWrite(db) => Some(db.begin_read()?),
            Db::ReadOnly(db) => Some(db.begin_read()?),
            Db::Busy => None,
        })
    }

    /// Start writing.
    fn write(&self) -> Result<WriteTransaction> {
        match &self.db {
            Db::ReadWrite(db) => Ok(db.begin_write()?),
            Db::ReadOnly(_) | Db::Busy => {
                Err(tor_error::internal!("write to a read-only directory cache").into())
            }
        }
    }

    /// Read a blob from disk, mapping it if possible.
    ///
    /// Return None if there is no such file.
    fn read_blob(&self, name: &str) -> Result<Option<InputString>> {
        let file = match self.blob_dir.open(name, OpenOptions::new().read(true)) {
            Ok(file) => file,
            Err(fs_mistrust::Error::NotFound(_)) => {
                warn!("{name:?} was listed in the database, but its file had been deleted");
                return Ok(None);
            }
            Err(e) => return Err(e.into()),
        };
        InputString::load(file)
            .map(Some)
            .map_err(|err| Error::CacheFile {
                action: "loading",
                fname: PathBuf::from(name),
                error: Arc::new(err),
            })
    }

    /// Every consensus of a given flavor and pending status, with its metadata
    /// and the name of its blob, latest-expiring first.
    fn consensuses(
        &self,
        wanted: impl Fn(&str, bool, &[u8; 32]) -> bool,
    ) -> Result<Vec<(ConsensusMeta, String)>> {
        let Some(tx) = self.read()? else {
            return Ok(Vec::new());
        };
        let mut found = Vec::new();
        for row in tx.open_table(CONSENSUSES)?.iter()? {
            let (digest, row) = row?;
            let digest = digest.value();
            let (va, fu, vu, flavor, pending, signed) = row.value();
            if wanted(flavor, pending, &signed) {
                let lifetime = Lifetime::new(from_nanos(va)?, from_nanos(fu)?, from_nanos(vu)?)
                    .map_err(|_| Error::CacheCorruption("inconsistent lifetime in database"))?;
                let meta = ConsensusMeta::new(lifetime, signed, digest);
                found.push((vu, meta, blob_name(flavor, &digest)));
            }
        }
        found.sort_by_key(|(vu, ..)| std::cmp::Reverse(*vu));
        Ok(found
            .into_iter()
            .map(|(_, meta, name)| (meta, name))
            .collect())
    }

    /// Delete any blob files that are old enough, and not named by a consensus.
    ///
    /// There shouldn't typically be any, but we don't want to let our cache
    /// grow infinitely if we have a bug.
    fn remove_unreferenced_blobs(
        &self,
        now: SystemTime,
        expiration: &ExpirationConfig,
    ) -> Result<()> {
        let named: HashSet<String> = self
            .consensuses(|_, _, _| true)?
            .into_iter()
            .map(|(_, name)| name)
            .collect();
        for ent in self.blob_dir.read_directory(".")?.flatten() {
            let name = ent.file_name();
            if name.to_str().is_some_and(|name| named.contains(name)) {
                continue;
            }
            let modified = ent
                .metadata()
                .and_then(|metadata| metadata.modified())
                .map_err(|e| Error::CacheFile {
                    action: "getting metadata",
                    fname: name.clone().into(),
                    error: Arc::new(e),
                })?;
            if nanos(modified) + expiration.consensuses.whole_nanoseconds() < nanos(now) {
                warn!("Removing unreferenced file {name:?} from blob store");
                self.remove_blob_or_warn(&name);
            }
        }
        Ok(())
    }

    /// Remove a blob, but do not give an error on failure.
    ///
    /// Only call this once no row names the blob.
    fn remove_blob_or_warn<P: AsRef<Path>>(&self, name: P) {
        let name = name.as_ref();
        if let Err(e) = self.blob_dir.remove_file(name) {
            warn_report!(e, "Unable to remove {}", name.display_lossy());
        }
    }
}

impl Store for RedbStore {
    fn is_readonly(&self) -> bool {
        self.lock.is_none()
    }

    fn upgrade_to_readwrite(&mut self) -> Result<bool> {
        if self.lock.is_some() {
            return Ok(true);
        }
        let Some(guard) = LockFileGuard::try_lock(&self.lock_path).map_err(Error::from_lockfile)?
        else {
            // Somebody else has the lock.
            return Ok(false);
        };
        // redb won't open a database for writing while we have it open for
        // reading.
        self.db = Db::Busy;
        match open_readwrite(&self.db_path) {
            Ok(db) => self.db = db,
            Err(Error::RedbError(e)) if matches!(*e, redb::Error::DatabaseAlreadyOpen) => {
                // Another process is still reading; try again later.
                return Ok(false);
            }
            Err(e) => return Err(e),
        }
        self.lock = Some(guard);
        Ok(true)
    }

    fn expire_all(&mut self, expiration: &ExpirationConfig) -> Result<()> {
        let now = SystemTime::get();
        let before = |age: time::Duration| nanos(now) - age.whole_nanoseconds();

        let tx = self.write()?;
        let mut expired_blobs = Vec::new();
        let oldest = before(expiration.consensuses);
        tx.open_table(CONSENSUSES)?
            .retain(|digest, (_, _, valid_until, flavor, _, _)| {
                let keep = valid_until >= oldest;
                if !keep {
                    expired_blobs.push(blob_name(flavor, &digest));
                }
                keep
            })?;
        let oldest = before(expiration.microdescs);
        retain(&tx, MICRODESCS, |(listed, _)| listed >= oldest)?;
        let oldest = before(expiration.authcerts);
        retain(&tx, AUTHCERTS, |(_, expires, _)| expires >= oldest)?;
        let oldest = before(expiration.router_descs);
        retain(&tx, ROUTERDESCS, |(published, _)| published >= oldest)?;
        // Bridge descriptors come from bridges and bridges might send crazy times,
        // so we need to discard any that look like they are from the future,
        // since otherwise wrong far-future timestamps might live in our DB indefinitely.
        #[cfg(feature = "bridge-client")]
        {
            let now = nanos(now);
            retain(&tx, BRIDGEDESCS, |(fetched, until, _)| {
                until >= now && fetched <= now
            })?;
        }
        tx.commit()?;

        for name in expired_blobs {
            self.remove_blob_or_warn(name);
        }
        self.remove_unreferenced_blobs(now, expiration)
    }

    fn latest_consensus(
        &self,
        flavor: ConsensusFlavor,
        pending: Option<bool>,
    ) -> Result<Option<InputString>> {
        trace!(?flavor, ?pending, "Loading latest consensus from cache");
        let found = self.consensuses(|name, is_pending, _| {
            name == flavor.name() && pending.is_none_or(|wanted| wanted == is_pending)
        })?;
        for (_, name) in found {
            if let Some(text) = self.read_blob(&name)? {
                return Ok(Some(text));
            }
        }
        Ok(None)
    }

    fn latest_consensus_meta(&self, flavor: ConsensusFlavor) -> Result<Option<ConsensusMeta>> {
        let found = self.consensuses(|name, pending, _| name == flavor.name() && !pending)?;
        Ok(found.into_iter().next().map(|(meta, _)| meta))
    }

    #[cfg(test)]
    fn consensus_by_meta(&self, cmeta: &ConsensusMeta) -> Result<InputString> {
        self.consensus_by_sha3_digest_of_signed_part(cmeta.sha3_256_of_signed())?
            .map(|(text, _)| text)
            .ok_or(Error::CacheCorruption(
                "couldn't find a consensus we thought we had.",
            ))
    }

    fn consensus_by_sha3_digest_of_signed_part(
        &self,
        d: &[u8; 32],
    ) -> Result<Option<(InputString, ConsensusMeta)>> {
        for (meta, name) in self.consensuses(|_, _, signed| signed == d)? {
            if let Some(text) = self.read_blob(&name)? {
                return Ok(Some((text, meta)));
            }
        }
        Ok(None)
    }

    fn store_consensus(
        &mut self,
        cmeta: &ConsensusMeta,
        flavor: ConsensusFlavor,
        pending: bool,
        contents: &str,
    ) -> Result<()> {
        let tx = self.write()?;
        let name = blob_name(flavor.name(), cmeta.sha3_256_of_whole());
        self.blob_dir
            .write_and_replace(&name, contents)
            .map_err(|e| match e {
                fs_mistrust::Error::Io { err, .. } => Error::CacheFile {
                    action: "saving",
                    fname: PathBuf::from(&name),
                    error: err,
                },
                err => err.into(),
            })?;
        let lifetime = cmeta.lifetime();
        tx.open_table(CONSENSUSES)?.insert(
            *cmeta.sha3_256_of_whole(),
            (
                nanos(lifetime.valid_after()),
                nanos(lifetime.fresh_until()),
                nanos(lifetime.valid_until()),
                flavor.name(),
                pending,
                *cmeta.sha3_256_of_signed(),
            ),
        )?;
        tx.commit()?;
        Ok(())
    }

    fn mark_consensus_usable(&mut self, cmeta: &ConsensusMeta) -> Result<()> {
        let tx = self.write()?;
        {
            let mut table = tx.open_table(CONSENSUSES)?;
            if let Some(mut row) = table.get_mut(*cmeta.sha3_256_of_whole())? {
                let (va, fu, vu, flavor, _, signed) = row.value();
                let flavor = flavor.to_string();
                row.insert((va, fu, vu, flavor.as_str(), false, signed))?;
            }
        }
        tx.commit()?;
        Ok(())
    }

    fn delete_consensus(&mut self, cmeta: &ConsensusMeta) -> Result<()> {
        // The blob goes later, in `remove_unreferenced_blobs`.
        let tx = self.write()?;
        tx.open_table(CONSENSUSES)?
            .remove(*cmeta.sha3_256_of_whole())?;
        tx.commit()?;
        Ok(())
    }

    fn authcerts(&self, certs: &[AuthCertKeyIds]) -> Result<HashMap<AuthCertKeyIds, String>> {
        let mut result = HashMap::new();
        let Some(tx) = self.read()? else {
            return Ok(result);
        };
        let table = tx.open_table(AUTHCERTS)?;
        for ids in certs {
            let key = (ids.id_fingerprint.to_bytes(), ids.sk_fingerprint.to_bytes());
            if let Some(row) = table.get(key)? {
                result.insert(*ids, row.value().2.to_string());
            }
        }
        Ok(result)
    }

    fn store_authcerts(&mut self, certs: &[(AuthCertMeta, &str)]) -> Result<()> {
        let tx = self.write()?;
        {
            let mut table = tx.open_table(AUTHCERTS)?;
            for (meta, content) in certs {
                let ids = meta.key_ids();
                table.insert(
                    (ids.id_fingerprint.to_bytes(), ids.sk_fingerprint.to_bytes()),
                    (nanos(meta.published()), nanos(meta.expires()), *content),
                )?;
            }
        }
        tx.commit()?;
        Ok(())
    }

    fn microdescs(&self, digests: &[MdDigest]) -> Result<HashMap<MdDigest, String>> {
        let mut result = HashMap::new();
        let Some(tx) = self.read()? else {
            return Ok(result);
        };
        let table = tx.open_table(MICRODESCS)?;
        for digest in digests {
            if let Some(row) = table.get(*digest)? {
                result.insert(*digest, row.value().1.to_string());
            }
        }
        Ok(result)
    }

    fn store_microdescs(&mut self, digests: &[(&str, &MdDigest)], when: SystemTime) -> Result<()> {
        let tx = self.write()?;
        {
            let mut table = tx.open_table(MICRODESCS)?;
            for (content, digest) in digests {
                table.insert(**digest, (nanos(when), *content))?;
            }
        }
        tx.commit()?;
        Ok(())
    }

    fn update_microdescs_listed(&mut self, digests: &[MdDigest], when: SystemTime) -> Result<()> {
        let when = nanos(when);
        let tx = self.write()?;
        {
            let mut table = tx.open_table(MICRODESCS)?;
            for digest in digests {
                if let Some(mut row) = table.get_mut(*digest)? {
                    let (listed, content) = row.value();
                    if listed < when {
                        let content = content.to_string();
                        row.insert((when, content.as_str()))?;
                    }
                }
            }
        }
        tx.commit()?;
        Ok(())
    }

    #[cfg(feature = "routerdesc")]
    fn routerdescs(&self, digests: &[RdDigest]) -> Result<HashMap<RdDigest, String>> {
        let mut result = HashMap::new();
        let Some(tx) = self.read()? else {
            return Ok(result);
        };
        let table = tx.open_table(ROUTERDESCS)?;
        for digest in digests {
            if let Some(row) = table.get(*digest)? {
                result.insert(*digest, row.value().1.to_string());
            }
        }
        Ok(result)
    }

    #[cfg(feature = "routerdesc")]
    fn store_routerdescs(&mut self, digests: &[(&str, SystemTime, &RdDigest)]) -> Result<()> {
        let tx = self.write()?;
        {
            let mut table = tx.open_table(ROUTERDESCS)?;
            for (content, when, digest) in digests {
                table.insert(**digest, (nanos(*when), *content))?;
            }
        }
        tx.commit()?;
        Ok(())
    }

    #[cfg(feature = "bridge-client")]
    fn lookup_bridgedesc(&self, bridge: &BridgeConfig) -> Result<Option<CachedBridgeDescriptor>> {
        let Some(tx) = self.read()? else {
            return Ok(None);
        };
        let table = tx.open_table(BRIDGEDESCS)?;
        let Some(row) = table.get(bridge.to_string().as_str())? else {
            return Ok(None);
        };
        let (fetched, _, document) = row.value();
        Ok(Some(CachedBridgeDescriptor {
            fetched: from_nanos(fetched)?,
            document: document.to_string(),
        }))
    }

    #[cfg(feature = "bridge-client")]
    fn store_bridgedesc(
        &mut self,
        bridge: &BridgeConfig,
        entry: CachedBridgeDescriptor,
        until: SystemTime,
    ) -> Result<()> {
        if self.is_readonly() {
            // Hopefully whoever *does* have the lock will update the cache.
            // Otherwise it will contain a stale entry forever
            // (which we'll ignore, but waste effort on).
            return Ok(());
        }
        let tx = self.write()?;
        tx.open_table(BRIDGEDESCS)?.insert(
            bridge.to_string().as_str(),
            (nanos(entry.fetched), nanos(until), entry.document.as_str()),
        )?;
        tx.commit()?;
        Ok(())
    }

    #[cfg(feature = "bridge-client")]
    fn delete_bridgedesc(&mut self, bridge: &BridgeConfig) -> Result<()> {
        if self.is_readonly() {
            // This is called when we find corrupted or stale cache entries,
            // to stop us wasting time on them next time.
            // Hopefully whoever *does* have the lock will do this.
            return Ok(());
        }
        let tx = self.write()?;
        tx.open_table(BRIDGEDESCS)?
            .remove(bridge.to_string().as_str())?;
        tx.commit()?;
        Ok(())
    }

    fn update_protocol_recommendations(
        &mut self,
        valid_after: SystemTime,
        protocols: &ProtoStatuses,
    ) -> Result<()> {
        let json =
            serde_json::to_string(&protocols).map_err(into_internal!("Cannot encode protocols"))?;
        let tx = self.write()?;
        tx.open_table(PROTOCOLS)?
            .insert((), (nanos(valid_after), json.as_str()))?;
        tx.commit()?;
        Ok(())
    }

    fn cached_protocol_recommendations(&self) -> Result<Option<(SystemTime, ProtoStatuses)>> {
        let Some(tx) = self.read()? else {
            return Ok(None);
        };
        let table = tx.open_table(PROTOCOLS)?;
        let Some(row) = table.get(())? else {
            return Ok(None);
        };
        let (date, json) = row.value();
        let statuses =
            serde_json::from_str(json).map_err(|e| Error::BadJsonInCache(Arc::new(e)))?;
        Ok(Some((from_nanos(date)?, statuses)))
    }
}

#[cfg(test)]
pub(crate) mod test {
    #![allow(clippy::unwrap_used)]
    use super::*;
    use crate::storage::EXPIRATION_DEFAULTS;
    use tempfile::{TempDir, tempdir};
    use time::ext::NumericalDuration;
    use tor_netdoc::doc::netstatus;

    impl RedbStore {
        pub(crate) fn database(&self) -> Arc<Database> {
            match &self.db {
                Db::ReadWrite(db) => db.clone(),
                Db::ReadOnly(_) | Db::Busy => panic!("no writable database"),
            }
        }

        fn latest_consensus_time(&self, flavor: ConsensusFlavor) -> Result<Option<OffsetDateTime>> {
            Ok(self
                .latest_consensus_meta(flavor)?
                .map(|m| m.lifetime().valid_after().into()))
        }

        fn blob_count(&self) -> usize {
            self.blob_dir.read_directory(".").unwrap().count()
        }
    }

    fn open(dir: &TempDir, readonly: bool) -> Result<RedbStore> {
        let mistrust = fs_mistrust::Mistrust::new_dangerously_trust_everyone();
        RedbStore::from_path_and_mistrust(dir.path(), &mistrust, readonly)
    }

    pub(crate) fn new_empty() -> Result<(TempDir, RedbStore)> {
        let tmp_dir = tempdir().unwrap();
        let store = open(&tmp_dir, false)?;
        Ok((tmp_dir, store))
    }

    /// Store a usable consensus that expires at `until`, identified by `id`.
    fn store_consensus(
        store: &mut RedbStore,
        id: u8,
        until: OffsetDateTime,
    ) -> Result<(ConsensusMeta, String)> {
        let lifetime = netstatus::Lifetime::new(
            (until - 2.hours()).into(),
            (until - 1.hours()).into(),
            until.into(),
        )
        .unwrap();
        let meta = ConsensusMeta::new(lifetime, [id; 32], [id; 32]);
        let flavor = ConsensusFlavor::Microdesc;
        store.store_consensus(&meta, flavor, false, &format!("Consensus {id}"))?;
        Ok((meta, blob_name(flavor.name(), &[id; 32])))
    }

    fn set_schema(dir: &TempDir, version: u32) {
        let db = Database::create(dir.path().join("dir.redb")).unwrap();
        let tx = db.begin_write().unwrap();
        tx.open_table(SCHEMA)
            .unwrap()
            .insert(SCHEMA_KEY, version)
            .unwrap();
        tx.commit().unwrap();
    }

    #[test]
    fn init() -> Result<()> {
        let (dir, store) = new_empty()?;
        drop(store);
        drop(open(&dir, false)?);

        set_schema(&dir, SCHEMA_VERSION + 1);
        assert!(matches!(
            open(&dir, false),
            Err(Error::UnrecognizedSchema { .. })
        ));
        assert!(matches!(
            open(&dir, true),
            Err(Error::ReadOnlyStorage(
                ReadOnlyStorageError::IncompatibleSchema { .. }
            ))
        ));
        Ok(())
    }

    #[test]
    fn consensus_expiry() -> Result<()> {
        let (_tmp_dir, mut store) = new_empty()?;
        let now = OffsetDateTime::now_utc();
        let (_, kept) = store_consensus(&mut store, 1, now + 7.days())?;
        let (old, dropped) = store_consensus(&mut store, 2, now - 7.days())?;
        assert_eq!(store.read_blob(&dropped)?.unwrap().as_str()?, "Consensus 2");
        assert_eq!(store.blob_count(), 2);

        store.expire_all(&EXPIRATION_DEFAULTS)?;
        assert!(store.blob_dir.join(&kept)?.exists());
        assert!(!store.blob_dir.join(&dropped)?.exists());
        assert!(store.consensus_by_meta(&old).is_err());
        assert_eq!(store.consensuses(|_, _, _| true)?.len(), 1);
        Ok(())
    }

    #[test]
    fn latest_consensus_is_the_last_to_expire() -> Result<()> {
        let (_tmp_dir, mut store) = new_empty()?;
        let now = OffsetDateTime::now_utc();
        for (id, hours) in [(1, 1), (2, 3), (3, 2)] {
            store_consensus(&mut store, id, now + hours.hours())?;
        }
        let latest = store
            .latest_consensus(ConsensusFlavor::Microdesc, None)?
            .unwrap();
        assert_eq!(latest.as_str()?, "Consensus 2");
        assert!(
            store
                .latest_consensus(ConsensusFlavor::Plain, None)?
                .is_none()
        );
        Ok(())
    }

    #[test]
    fn vanished_blob() -> Result<()> {
        let (_tmp_dir, mut store) = new_empty()?;
        let now = OffsetDateTime::now_utc();
        store_consensus(&mut store, 1, now + 1.hours())?;
        let (_, name) = store_consensus(&mut store, 2, now + 2.hours())?;
        store.blob_dir.remove_file(&name)?;

        let latest = store
            .latest_consensus(ConsensusFlavor::Microdesc, None)?
            .unwrap();
        assert_eq!(latest.as_str()?, "Consensus 1");
        assert!(
            store
                .consensus_by_sha3_digest_of_signed_part(&[2; 32])?
                .is_none()
        );
        Ok(())
    }

    #[test]
    fn unreferenced_blobs() -> Result<()> {
        let (_tmp_dir, mut store) = new_empty()?;
        let now = OffsetDateTime::now_utc();
        let (deleted, deleted_name) = store_consensus(&mut store, 1, now + 7.days())?;
        let (_, listed_name) = store_consensus(&mut store, 2, now + 7.days())?;
        store.delete_consensus(&deleted)?;
        store.blob_dir.write_and_replace("fairly_new", b"stays")?;
        store.blob_dir.write_and_replace("fairly_old", b"goes")?;
        for name in ["fairly_old", &deleted_name, &listed_name] {
            filetime::set_file_mtime(
                store.blob_dir.join(name)?,
                SystemTime::from(now - 7.days()).into(),
            )
            .expect("Can't adjust mtime");
        }
        assert_eq!(store.blob_count(), 4);

        store.expire_all(&EXPIRATION_DEFAULTS)?;
        assert_eq!(store.blob_count(), 2);
        assert!(store.blob_dir.join("fairly_new")?.exists());
        assert!(store.blob_dir.join(&listed_name)?.exists());
        Ok(())
    }

    #[test]
    fn from_path_rw() -> Result<()> {
        let tmp = tempdir().unwrap();

        // Nothing there: can't open read-only
        assert!(open(&tmp, true).is_err());
        assert!(!tmp.path().join("dir_blobs").try_exists().unwrap());

        // Opening it read-write will create the files
        {
            let mut store = open(&tmp, false)?;
            assert!(tmp.path().join("dir_blobs").is_dir());
            assert!(!store.is_readonly());
            assert!(store.upgrade_to_readwrite()?); // no-op.
        }

        // At this point, we can successfully make a read-only connection.
        {
            let mut store2 = open(&tmp, true)?;
            assert!(store2.is_readonly());

            // Nobody else is locking this, so we can upgrade.
            assert!(store2.upgrade_to_readwrite()?);
            assert!(!store2.is_readonly());
        }
        Ok(())
    }

    #[test]
    fn contents_survive_reopening() -> Result<()> {
        let (dir, mut store) = new_empty()?;
        store.store_microdescs(&[("Fake micro", &[5; 32])], SystemTime::get())?;
        drop(store);
        for readonly in [true, false] {
            let found = open(&dir, readonly)?.microdescs(&[[5; 32]])?;
            assert_eq!(found.get(&[5; 32]).unwrap(), "Fake micro");
        }
        Ok(())
    }

    #[test]
    fn second_store_waits_for_the_first() -> Result<()> {
        let (dir, mut first) = new_empty()?;
        first.store_microdescs(&[("Fake micro", &[5; 32])], SystemTime::get())?;

        let mut second = open(&dir, false)?;
        assert!(second.is_readonly());
        assert!(second.microdescs(&[[5; 32]])?.is_empty());
        assert!(!second.upgrade_to_readwrite()?);

        drop(first);
        assert!(second.upgrade_to_readwrite()?);
        assert_eq!(second.microdescs(&[[5; 32]])?.len(), 1);
        Ok(())
    }

    #[test]
    fn upgrade_waits_for_other_readers() -> Result<()> {
        let (dir, store) = new_empty()?;
        drop(store);
        let reader = open(&dir, true)?;
        let mut second = open(&dir, true)?;
        assert!(!second.upgrade_to_readwrite()?);
        drop(reader);
        assert!(second.upgrade_to_readwrite()?);
        Ok(())
    }

    #[test]
    fn consensus() -> Result<()> {
        let (_tmp_dir, mut store) = new_empty()?;
        let now = OffsetDateTime::now_utc();
        let one_hour = 1.hours();

        assert_eq!(
            store.latest_consensus_time(ConsensusFlavor::Microdesc)?,
            None
        );

        let cmeta = ConsensusMeta::new(
            netstatus::Lifetime::new(
                now.into(),
                (now + one_hour).into(),
                SystemTime::from(now + one_hour * 2),
            )
            .unwrap(),
            [0xAB; 32],
            [0xBC; 32],
        );

        store.store_consensus(
            &cmeta,
            ConsensusFlavor::Microdesc,
            true,
            "Pretend this is a consensus",
        )?;

        {
            assert_eq!(
                store.latest_consensus_time(ConsensusFlavor::Microdesc)?,
                None
            );
            let consensus = store
                .latest_consensus(ConsensusFlavor::Microdesc, None)?
                .unwrap();
            assert_eq!(consensus.as_str()?, "Pretend this is a consensus");
            let consensus = store.latest_consensus(ConsensusFlavor::Microdesc, Some(false))?;
            assert!(consensus.is_none());
        }

        store.mark_consensus_usable(&cmeta)?;

        {
            assert_eq!(
                store.latest_consensus_time(ConsensusFlavor::Microdesc)?,
                Some(now)
            );
            let consensus = store
                .latest_consensus(ConsensusFlavor::Microdesc, None)?
                .unwrap();
            assert_eq!(consensus.as_str()?, "Pretend this is a consensus");
            let consensus = store
                .latest_consensus(ConsensusFlavor::Microdesc, Some(false))?
                .unwrap();
            assert_eq!(consensus.as_str()?, "Pretend this is a consensus");
        }

        {
            let consensus_text = store.consensus_by_meta(&cmeta)?;
            assert_eq!(consensus_text.as_str()?, "Pretend this is a consensus");

            let (is, _cmeta2) = store
                .consensus_by_sha3_digest_of_signed_part(&[0xAB; 32])?
                .unwrap();
            assert_eq!(is.as_str()?, "Pretend this is a consensus");

            let cmeta3 = ConsensusMeta::new(
                netstatus::Lifetime::new(
                    now.into(),
                    (now + one_hour).into(),
                    SystemTime::from(now + one_hour * 2),
                )
                .unwrap(),
                [0x99; 32],
                [0x99; 32],
            );
            assert!(store.consensus_by_meta(&cmeta3).is_err());

            assert!(
                store
                    .consensus_by_sha3_digest_of_signed_part(&[0x99; 32])?
                    .is_none()
            );
        }

        {
            assert!(
                store
                    .consensus_by_sha3_digest_of_signed_part(&[0xAB; 32])?
                    .is_some()
            );
            store.delete_consensus(&cmeta)?;
            assert!(
                store
                    .consensus_by_sha3_digest_of_signed_part(&[0xAB; 32])?
                    .is_none()
            );
        }

        Ok(())
    }

    #[test]
    fn authcerts() -> Result<()> {
        let (_tmp_dir, mut store) = new_empty()?;
        let now = OffsetDateTime::now_utc();
        let one_hour = 1.hours();

        let keyids = AuthCertKeyIds {
            id_fingerprint: [3; 20].into(),
            sk_fingerprint: [4; 20].into(),
        };
        let keyids2 = AuthCertKeyIds {
            id_fingerprint: [4; 20].into(),
            sk_fingerprint: [3; 20].into(),
        };

        let m1 = AuthCertMeta::new(keyids, now.into(), SystemTime::from(now + one_hour * 24));

        store.store_authcerts(&[(m1, "Pretend this is a cert")])?;

        let certs = store.authcerts(&[keyids, keyids2])?;
        assert_eq!(certs.len(), 1);
        assert_eq!(certs.get(&keyids).unwrap(), "Pretend this is a cert");

        Ok(())
    }

    #[test]
    fn microdescs() -> Result<()> {
        let (_tmp_dir, mut store) = new_empty()?;

        let now = OffsetDateTime::now_utc();
        let one_day = 1.days();

        let d1 = [5_u8; 32];
        let d2 = [7; 32];
        let d3 = [42; 32];
        let d4 = [99; 32];

        let long_ago: OffsetDateTime = now - one_day * 100;
        store.store_microdescs(
            &[
                ("Fake micro 1", &d1),
                ("Fake micro 2", &d2),
                ("Fake micro 3", &d3),
            ],
            long_ago.into(),
        )?;

        store.update_microdescs_listed(&[d2], now.into())?;

        let mds = store.microdescs(&[d2, d3, d4])?;
        assert_eq!(mds.len(), 2);
        assert_eq!(mds.get(&d1), None);
        assert_eq!(mds.get(&d2).unwrap(), "Fake micro 2");
        assert_eq!(mds.get(&d3).unwrap(), "Fake micro 3");
        assert_eq!(mds.get(&d4), None);

        // Now we'll expire.  that should drop everything but d2.
        store.expire_all(&EXPIRATION_DEFAULTS)?;
        let mds = store.microdescs(&[d2, d3, d4])?;
        assert_eq!(mds.len(), 1);
        assert_eq!(mds.get(&d2).unwrap(), "Fake micro 2");

        Ok(())
    }

    #[test]
    #[cfg(feature = "routerdesc")]
    fn routerdescs() -> Result<()> {
        let (_tmp_dir, mut store) = new_empty()?;

        let now = OffsetDateTime::now_utc();
        let one_day = 1.days();
        let long_ago: OffsetDateTime = now - one_day * 100;
        let recently = now - one_day;

        let d1 = [5_u8; 20];
        let d2 = [7; 20];
        let d3 = [42; 20];
        let d4 = [99; 20];

        store.store_routerdescs(&[
            ("Fake routerdesc 1", long_ago.into(), &d1),
            ("Fake routerdesc 2", recently.into(), &d2),
            ("Fake routerdesc 3", long_ago.into(), &d3),
        ])?;

        let rds = store.routerdescs(&[d2, d3, d4])?;
        assert_eq!(rds.len(), 2);
        assert_eq!(rds.get(&d1), None);
        assert_eq!(rds.get(&d2).unwrap(), "Fake routerdesc 2");
        assert_eq!(rds.get(&d3).unwrap(), "Fake routerdesc 3");
        assert_eq!(rds.get(&d4), None);

        // Now we'll expire.  that should drop everything but d2.
        store.expire_all(&EXPIRATION_DEFAULTS)?;
        let rds = store.routerdescs(&[d2, d3, d4])?;
        assert_eq!(rds.len(), 1);
        assert_eq!(rds.get(&d2).unwrap(), "Fake routerdesc 2");

        Ok(())
    }

    #[test]
    fn protocol_statuses() -> Result<()> {
        let (_tmp_dir, mut store) = new_empty()?;

        let now = SystemTime::get();
        let hour = 1.hours();

        let valid_after = now;
        let protocols = serde_json::from_str(
            r#"{
            "client":{
                "required":"Link=5 LinkAuth=3",
                "recommended":"Link=1-5 LinkAuth=2-5"
            },
            "relay":{
                "required":"Wombat=20-22 Knish=25-27",
                "recommended":"Wombat=20-30 Knish=20-30"
            }
            }"#,
        )
        .unwrap();

        let v = store.cached_protocol_recommendations()?;
        assert!(v.is_none());

        store.update_protocol_recommendations(valid_after, &protocols)?;
        let v = store.cached_protocol_recommendations()?.unwrap();
        assert_eq!(v.0, now);
        assert_eq!(
            serde_json::to_string(&protocols).unwrap(),
            serde_json::to_string(&v.1).unwrap()
        );

        let protocols2 = serde_json::from_str(
            r#"{
            "client":{
                "required":"Link=5 ",
                "recommended":"Link=1-5"
            },
            "relay":{
                "required":"Wombat=20",
                "recommended":"Cons=6"
            }
            }"#,
        )
        .unwrap();

        let valid_after_2 = now + hour;
        store.update_protocol_recommendations(valid_after_2, &protocols2)?;

        let v = store.cached_protocol_recommendations()?.unwrap();
        assert_eq!(v.0, now + hour);
        assert_eq!(
            serde_json::to_string(&protocols2).unwrap(),
            serde_json::to_string(&v.1).unwrap()
        );

        Ok(())
    }
}
