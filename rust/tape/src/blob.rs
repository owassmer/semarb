//! Immutable content-addressed blob store (`<root>/<hex[0..2]>/<hex>`) for governing documents.
//!
//! Stores raw immutable PDF/HTML/text artifacts once per SHA-256 content digest outside the
//! `ledger_*.zst` event stream so permanent ledgers carry only compact SHA-256 provenance headers
//! while every blob read cryptographically verifies `sha256(bytes) == digest` before returning.

use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::segment::flush_process;
use crate::sha256::{hash_file, Sha256};

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Persist every directory entry needed to find a blob after a crash. A shard fsync alone
/// cannot establish a newly created shard/root entry in its containing directory. Resolve the
/// actual path so relative roots and externally located archives use the same durability barrier.
fn sync_blob_ancestors(path: &Path) -> io::Result<()> {
    let absolute = fs::canonicalize(path)?;
    for directory in absolute.ancestors().skip(1) {
        flush_process(&File::open(directory)?)?;
    }
    Ok(())
}

/// Default subdirectory inside a tape directory when no external `--blob-dir` is configured.
pub const DEFAULT_BLOBS_SUBDIR: &str = "blobs";

/// Encode a 32-byte SHA-256 digest as lowercase 64-character ASCII hex.
pub fn digest_hex(digest: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in digest {
        out.push(char::from(HEX[usize::from(b >> 4)]));
        out.push(char::from(HEX[usize::from(b & 0x0f)]));
    }
    out
}

/// Compute the FIPS 180-4 SHA-256 digest of an in-memory byte slice.
pub fn sha256_bytes(bytes: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(bytes);
    h.finalize()
}

/// Content-addressed immutable blob store backed by sharded files `<root>/<hex[0..2]>/<hex>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlobStore {
    root: PathBuf,
}

/// A bounded-memory reader whose final check binds exactly the consumed bytes to the reference.
/// Call `finish` after consuming EOF, before relying on any parsed or compared result.
pub struct VerifiedBlobReader {
    file: File,
    expected_digest: [u8; 32],
    expected_len: u64,
    digest: Sha256,
    bytes: u64,
}

impl Read for VerifiedBlobReader {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        let count = self.file.read(buffer)?;
        self.digest.update(&buffer[..count]);
        self.bytes = self
            .bytes
            .checked_add(u64::try_from(count).map_err(|_| {
                io::Error::new(io::ErrorKind::InvalidData, "blob read length exceeds u64")
            })?)
            .ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "blob read length overflow")
            })?;
        Ok(count)
    }
}

impl VerifiedBlobReader {
    pub fn finish(mut self) -> io::Result<()> {
        let mut trailing = [0u8; 1];
        if self.read(&mut trailing)? != 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "blob reader did not reach EOF",
            ));
        }
        if self.bytes != self.expected_len || self.digest.finalize() != self.expected_digest {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "consumed blob digest or length mismatch",
            ));
        }
        Ok(())
    }
}

impl BlobStore {
    /// Open a content-addressed blob store rooted at `root`.
    pub fn new(root: PathBuf) -> Self {
        Self { root }
    }

    /// Default blob store located inside `tape_dir/blobs`.
    pub fn for_tape_dir(tape_dir: &Path) -> Self {
        Self::new(tape_dir.join(DEFAULT_BLOBS_SUBDIR))
    }

    /// Root directory of this blob store.
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// Canonical path `<root>/<hex[0..2]>/<hex>` for a 32-byte SHA-256 digest.
    pub fn path_for(&self, digest: &[u8; 32]) -> PathBuf {
        let hex = digest_hex(digest);
        self.root.join(&hex[..2]).join(&hex)
    }

    /// Open a named body and verify its full digest and length through the returned reader's
    /// `finish` method. Wrap the reader in `BufReader` when a parser requests small reads.
    pub fn reader(&self, digest: [u8; 32], expected_len: u64) -> io::Result<VerifiedBlobReader> {
        let file = File::open(self.path_for(&digest))?;
        if file.metadata()?.len() != expected_len {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "blob declared length mismatch",
            ));
        }
        Ok(VerifiedBlobReader {
            file,
            expected_digest: digest,
            expected_len,
            digest: Sha256::new(),
            bytes: 0,
        })
    }

    /// Atomically persist `bytes` under its SHA-256 digest (`tmp -> fsync -> rename -> sync_dir`).
    ///
    /// An existing verified file is synchronized without rewriting, including its directory
    /// ancestry: another writer may have renamed it before finishing its own directory sync.
    /// If an existing file is corrupt or wrong-sized, atomically heals it with the verified bytes.
    pub fn put(&self, bytes: &[u8]) -> io::Result<[u8; 32]> {
        self.put_inner(bytes, true)
    }

    /// Atomically write, flush, and rename `bytes` under its SHA-256 digest without syncing
    /// ancestor directories on every call. Call [`Self::sync_staged`] on all staged digests
    /// before publishing any durable root referencing them.
    pub fn put_staged(&self, bytes: &[u8]) -> io::Result<[u8; 32]> {
        self.put_inner(bytes, false)
    }

    /// Synchronize the touched shard directories, blob root, and ancestor directories once
    /// after a batch of [`Self::put_staged`] writes, establishing the same crash durability
    /// barrier as per-blob [`Self::put`] before publishing a root reference.
    pub fn sync_staged(&self, digests: &[[u8; 32]]) -> io::Result<()> {
        if digests.is_empty() {
            return Ok(());
        }
        let mut shards = std::collections::BTreeSet::new();
        for digest in digests {
            let hex = digest_hex(digest);
            shards.insert(hex[..2].to_owned());
        }
        for shard in &shards {
            flush_process(&File::open(self.root.join(shard))?)?;
        }
        flush_process(&File::open(&self.root)?)?;
        sync_blob_ancestors(&self.root)?;
        Ok(())
    }

    fn put_inner(&self, bytes: &[u8], sync_ancestors: bool) -> io::Result<[u8; 32]> {
        let digest = sha256_bytes(bytes);
        let expected_len = u64::try_from(bytes.len())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "blob length exceeds u64"))?;
        let final_path = self.path_for(&digest);
        if final_path.is_file() {
            if let Ok((existing_sha, existing_len)) = hash_file(&final_path) {
                if existing_sha == digest && existing_len == expected_len {
                    flush_process(&File::open(&final_path)?)?;
                    if sync_ancestors {
                        sync_blob_ancestors(&final_path)?;
                    }
                    return Ok(digest);
                }
            }
        }
        let parent = final_path.parent().ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidInput, "blob path missing shard dir")
        })?;
        fs::create_dir_all(parent)?;
        let hex = digest_hex(&digest);
        let seq = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let tmp_path = parent.join(format!(".tmp.{hex}.{}.{seq}", std::process::id()));
        let write_res = (|| -> io::Result<()> {
            let mut file = File::create(&tmp_path)?;
            file.write_all(bytes)?;
            flush_process(&file)?;
            Ok(())
        })();
        if let Err(err) = write_res {
            let _ = fs::remove_file(&tmp_path);
            return Err(err);
        }
        if let Err(err) = fs::rename(&tmp_path, &final_path) {
            let _ = fs::remove_file(&tmp_path);
            return Err(err);
        }
        if sync_ancestors {
            sync_blob_ancestors(&final_path)?;
        }
        Ok(digest)
    }

    /// Fast `O(1)` filesystem check that the content-addressed blob file exists as a regular file
    /// with exact `expected_len` (when specified). Returns `false` if missing, non-file, or wrong
    /// length — never silently treating an absent blob as stored.
    pub fn has_blob(&self, digest: &[u8; 32], expected_len: Option<u64>) -> bool {
        let path = self.path_for(digest);
        match fs::metadata(&path) {
            Ok(meta) if meta.is_file() => match expected_len {
                Some(len) => meta.len() == len,
                None => true,
            },
            Ok(_) | Err(_) => false,
        }
    }

    /// Read the immutable blob addressed by `digest` and cryptographically verify that
    /// `sha256(bytes) == digest` before returning. Fails closed on missing or tampered blobs.
    pub fn get_verified(&self, digest: &[u8; 32]) -> io::Result<Vec<u8>> {
        let path = self.path_for(digest);
        let bytes = fs::read(&path)?;
        let actual = sha256_bytes(&bytes);
        if actual != *digest {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "blob SHA-256 mismatch at {}: expected {}, got {}",
                    path.display(),
                    digest_hex(digest),
                    digest_hex(&actual),
                ),
            ));
        }
        Ok(bytes)
    }

    /// Establish content, length and durability before another process records a blob reference.
    /// Hashing is streamed, so a derived outcome need not fit within a tape or IPC frame.
    pub fn sync_verified(&self, digest: &[u8; 32], expected_len: u64) -> io::Result<u64> {
        let len = self.verify_blob(digest, Some(expected_len))?;
        let path = self.path_for(digest);
        flush_process(&File::open(&path)?)?;
        sync_blob_ancestors(&path)?;
        Ok(len)
    }

    /// Cryptographically verify a stored blob on disk against `digest` and optional `expected_len`
    /// without allocating the entire payload in memory.
    pub fn verify_blob(&self, digest: &[u8; 32], expected_len: Option<u64>) -> io::Result<u64> {
        let path = self.path_for(digest);
        let (actual, len) = hash_file(&path)?;
        if actual != *digest {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "blob SHA-256 mismatch at {}: expected {}, got {}",
                    path.display(),
                    digest_hex(digest),
                    digest_hex(&actual),
                ),
            ));
        }
        if let Some(want) = expected_len {
            if len != want {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "blob length mismatch at {}: expected {want} bytes, got {len}",
                        path.display(),
                    ),
                ));
            }
        }
        Ok(len)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clock;

    fn temp_store(label: &str) -> (PathBuf, BlobStore) {
        let dir = std::env::temp_dir().join(format!(
            "semarb-blob-{label}-{}-{}",
            std::process::id(),
            clock::now().monotonic_ns
        ));
        let store = BlobStore::new(dir.clone());
        (dir, store)
    }

    #[test]
    fn blob_put_dedup_verify_and_tamper_rejection() {
        let (dir, store) = temp_store("roundtrip");
        let payload = b"%PDF-1.7 Kalshi Rulebook Canonical Bytes";
        let digest = store.put(payload).expect("put blob");
        assert!(store.has_blob(&digest, Some(u64::try_from(payload.len()).expect("len"))));
        assert!(!store.has_blob(&digest, Some(1)));
        assert_eq!(
            store
                .verify_blob(&digest, Some(u64::try_from(payload.len()).expect("len")))
                .expect("verify"),
            u64::try_from(payload.len()).expect("len"),
        );
        assert_eq!(store.get_verified(&digest).expect("get"), payload);

        // Idempotent deduplication on identical bytes.
        let digest2 = store.put(payload).expect("put duplicate");
        assert_eq!(digest, digest2);

        // Adversarial 1-bit tamper preserving exact byte length: `has_blob` stat sees same length,
        // while `get_verified` and `verify_blob` MUST fail closed with InvalidData.
        let path = store.path_for(&digest);
        let mut tampered = payload.to_vec();
        tampered[0] ^= 0x01;
        fs::write(&path, &tampered).expect("tamper blob");
        let err = store
            .get_verified(&digest)
            .expect_err("tamper must fail closed");
        assert_eq!(err.kind(), io::ErrorKind::InvalidData);
        let err2 = store
            .verify_blob(&digest, None)
            .expect_err("verify must reject tamper");
        assert_eq!(err2.kind(), io::ErrorKind::InvalidData);

        // Re-putting the genuine bytes atomically heals the corrupt blob on disk.
        let healed = store.put(payload).expect("heal corrupt blob");
        assert_eq!(healed, digest);
        assert_eq!(store.get_verified(&digest).expect("get healed"), payload);

        // Removing the blob makes `has_blob` return false immediately.
        fs::remove_file(&path).expect("remove blob");
        assert!(!store.has_blob(&digest, None));
        assert!(store.get_verified(&digest).is_err());

        // Batch staged persistence + single sync_staged barrier matches put bit-for-bit.
        let d1 = store.put_staged(b"staged-page-one").expect("put_staged 1");
        let d2 = store.put_staged(b"staged-page-two").expect("put_staged 2");
        store.sync_staged(&[d1, d2]).expect("sync_staged");
        assert_eq!(store.get_verified(&d1).expect("get d1"), b"staged-page-one");
        assert_eq!(store.get_verified(&d2).expect("get d2"), b"staged-page-two");

        let _ = fs::remove_dir_all(&dir);
    }
}
