//! Lock-free shared-memory semantic generation table (`SMBSGEN1`, `CONSTITUTION.md` §3 & §6.3).
//!
//! One writer (`semarb-catalog`) publishes content-derived 64-bit `(key_hash, state_digest)`
//! entries for every lowered System One claim into a file-backed open-addressed atomic table
//! beside the tape (`<tape>/catalog.semgen`), plus a seqlock-protected metadata header
//! (`epoch`, `origin_cut`, `published_cut`, `revision`, `chain`, `count`).
//!
//! Readers (`capture::orders` / `intake::guards::GuardBook` and `decide`) map the file read-only:
//! - Checking whether the catalog published anything new is one atomic `Acquire` load (`~2 ns`).
//! - Verifying a claim's relational semantic digest (`get` / `verify`) is wait-free linear probing
//!   over insert-once atomic `key_hash` slots paired with atomic `state_digest` words (`~10 ns`,
//!   zero locks, zero syscalls, zero torn reads).
//! - A withdrawn or refuted claim stores `state_digest = 0` (`Release`), which readers see
//!   immediately as `None` (mismatched against any nonzero expected digest).
//! - Growing the table or restarting `semarb-catalog` atomically renames a fresh file over the
//!   path; readers detect the new `(dev, ino)` in [`SemGenReader::refresh`] and remap transparently.

use std::fs::{self, File, OpenOptions};
use std::io;
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{fence, Ordering};

use super::{invalid, to_u64, to_usize, Map};

// classified(wire_fact): magic prefix "SMBSGEN1" as little-endian u64
const MAGIC: u64 = u64::from_le_bytes(*b"SMBSGEN1");

// classified(measured_machine): 1M slots = 16 MiB holds 500k+ claims at <50% load factor with zero resize
pub const DEFAULT_CAPACITY: usize = 1 << 20;

// classified(wire_fact): 128-byte cache-line-aligned header preceding the atomic slot array
const HEADER_BYTES: usize = 128;
// classified(wire_fact): each slot holds two 8-byte atomic words (key_hash, state_digest)
const SLOT_BYTES: usize = std::mem::size_of::<u64>() + std::mem::size_of::<u64>();
// classified(wire_fact): 32-byte digest field length (epoch and chain)
const DIGEST_BYTES: usize = 32;

// Header byte offsets (all 8-aligned inside HEADER_BYTES).
// classified(wire_fact): header offset of magic word
const H_MAGIC: usize = 0;
// classified(wire_fact): header offset of power-of-two slot capacity
const H_CAPACITY: usize = 8;
// classified(wire_fact): header offset of seqlock sequence word
const H_SEQ: usize = 16;
// classified(wire_fact): header offset of published exclusive catalog cut
const H_PUBLISHED_CUT: usize = 24;
// classified(wire_fact): header offset of catalog semantic origin_cut
const H_ORIGIN_CUT: usize = 32;
// classified(wire_fact): header offset of monotone SemGen publication revision
const H_REVISION: usize = 40;
// classified(wire_fact): header offset of 32-byte tape+documents epoch
const H_EPOCH: usize = 48;
// classified(wire_fact): header offset of 32-byte catalog chain digest
const H_CHAIN: usize = 80;
// classified(wire_fact): header offset of occupied slot count
const H_COUNT: usize = 112;

// classified(measured_machine): bounded seqlock spin retries before yielding None under writer contention
const MAX_HEADER_RETRIES: usize = 64;
// classified(wire_fact): standard owner-only Unix file mode matching RingWriter and catalog socket
const MODE_OWNER_RW: u32 = 0o600;

const _: () = assert!(H_COUNT + std::mem::size_of::<u64>() <= HEADER_BYTES);

/// Canonical shared-memory semantic generation table path for `tape`.
pub fn path_for_tape(tape: &Path) -> PathBuf {
    tape.join("catalog.semgen")
}

/// Consistent seqlock-read snapshot of the `SemGen` header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SemGenHeader {
    pub epoch: [u8; 32],
    pub origin_cut: u64,
    pub published_cut: u64,
    pub revision: u64,
    pub chain: [u8; 32],
    pub count: u64,
}

fn slot_key_offset(slot: usize) -> usize {
    HEADER_BYTES + slot * SLOT_BYTES
}

fn slot_digest_offset(slot: usize) -> usize {
    HEADER_BYTES + slot * SLOT_BYTES + std::mem::size_of::<u64>()
}

fn normalized_key(key_hash: u64) -> u64 {
    if key_hash == 0 {
        1
    } else {
        key_hash
    }
}

fn region_len(capacity: usize) -> io::Result<usize> {
    if capacity == 0 || !capacity.is_power_of_two() {
        return Err(invalid("SemGen capacity must be a nonzero power of two"));
    }
    capacity
        .checked_mul(SLOT_BYTES)
        .and_then(|bytes| bytes.checked_add(HEADER_BYTES))
        .ok_or_else(|| invalid("SemGen capacity overflow"))
}

fn create_mapped(
    path: &Path,
    epoch: [u8; 32],
    origin_cut: u64,
    capacity: usize,
) -> io::Result<(Map, File)> {
    let len = region_len(capacity)?;
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)?;
        }
    }
    let file_name = path
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or_else(|| invalid("invalid SemGen path"))?;
    let tmp = path.with_file_name(format!(
        ".{file_name}.{}.{}.tmp",
        std::process::id(),
        crate::clock::now().monotonic_ns
    ));
    let file = OpenOptions::new()
        .read(true)
        .write(true)
        .create_new(true)
        .mode(MODE_OWNER_RW)
        .open(&tmp)?;
    let init = (|| -> io::Result<Map> {
        file.set_len(to_u64(len))?;
        let map = Map::of(&file, len, true)?;
        map.atomic_u64(H_MAGIC).store(MAGIC, Ordering::Relaxed);
        map.atomic_u64(H_CAPACITY).store(to_u64(capacity), Ordering::Relaxed);
        map.atomic_u64(H_SEQ).store(0, Ordering::Relaxed);
        map.atomic_u64(H_PUBLISHED_CUT).store(0, Ordering::Relaxed);
        map.atomic_u64(H_ORIGIN_CUT).store(origin_cut, Ordering::Relaxed);
        map.atomic_u64(H_REVISION).store(0, Ordering::Relaxed);
        map.copy_in(H_EPOCH, &epoch);
        map.copy_in(H_CHAIN, &[0u8; DIGEST_BYTES]);
        map.atomic_u64(H_COUNT).store(0, Ordering::Relaxed);
        fence(Ordering::Release);
        Ok(map)
    })();
    let map = match init {
        Ok(map) => map,
        Err(err) => {
            let _ = fs::remove_file(&tmp);
            return Err(err);
        }
    };
    if let Err(err) = fs::rename(&tmp, path) {
        let _ = fs::remove_file(&tmp);
        return Err(err);
    }
    Ok((map, file))
}

/// Single-writer handle publishing System One claim semantic digests into shared memory.
pub struct SemGenWriter {
    path: PathBuf,
    map: Map,
    _file: File,
    capacity: usize,
    count: usize,
    epoch: [u8; 32],
    origin_cut: u64,
    published_cut: u64,
    chain: [u8; 32],
    revision: u64,
}

impl SemGenWriter {
    /// Atomically create and publish a fresh empty `SemGen` SHM file at `path`.
    pub fn create(
        path: &Path,
        epoch: [u8; 32],
        origin_cut: u64,
        capacity: usize,
    ) -> io::Result<Self> {
        let (map, file) = create_mapped(path, epoch, origin_cut, capacity)?;
        Ok(Self {
            path: path.to_path_buf(),
            map,
            _file: file,
            capacity,
            count: 0,
            epoch,
            origin_cut,
            published_cut: 0,
            chain: [0u8; DIGEST_BYTES],
            revision: 0,
        })
    }

    /// Insert or update `key_hash -> state_digest` (`0` marks withdrawn/refuted).
    /// Automatically doubles table capacity and atomically replaces the file before exceeding 50% load.
    pub fn set(&mut self, key_hash: u64, state_digest: u64) -> io::Result<()> {
        let key = normalized_key(key_hash);
        // Keep load factor strictly <= 50% so linear probing stays O(1) wait-free.
        if self
            .count
            .checked_add(1)
            .and_then(|n| n.checked_mul(2))
            .is_none_or(|double| double >= self.capacity)
        {
            // Check whether `key` is already present (an in-place update needs no resize).
            if !self.update_existing(key, state_digest) {
                self.grow()?;
                self.insert_unchecked(key, state_digest)?;
            }
            return Ok(());
        }
        self.insert_unchecked(key, state_digest)
    }

    fn update_existing(&self, key: u64, state_digest: u64) -> bool {
        let mask = to_u64(self.capacity - 1);
        let mut step = 0usize;
        while step < self.capacity {
            let slot_u64 = key.wrapping_add(to_u64(step)) & mask;
            let Ok(slot) = usize::try_from(slot_u64) else {
                return false;
            };
            let existing = self.map.atomic_u64(slot_key_offset(slot)).load(Ordering::Relaxed);
            if existing == 0 {
                return false;
            }
            if existing == key {
                self.map
                    .atomic_u64(slot_digest_offset(slot))
                    .store(state_digest, Ordering::Release);
                return true;
            }
            step += 1;
        }
        false
    }

    fn insert_unchecked(&mut self, key: u64, state_digest: u64) -> io::Result<()> {
        let mask = to_u64(self.capacity - 1);
        let mut step = 0usize;
        while step < self.capacity {
            let slot_u64 = key.wrapping_add(to_u64(step)) & mask;
            let slot = to_usize(slot_u64)?;
            let key_word = self.map.atomic_u64(slot_key_offset(slot));
            let existing = key_word.load(Ordering::Relaxed);
            if existing == key {
                self.map
                    .atomic_u64(slot_digest_offset(slot))
                    .store(state_digest, Ordering::Release);
                return Ok(());
            }
            if existing == 0 {
                if state_digest == 0 {
                    // Absent key being withdrawn needs no slot allocation.
                    return Ok(());
                }
                // Publish digest BEFORE making the key visible so readers never see a half-written slot.
                self.map
                    .atomic_u64(slot_digest_offset(slot))
                    .store(state_digest, Ordering::Relaxed);
                key_word.store(key, Ordering::Release);
                self.count += 1;
                return Ok(());
            }
            step += 1;
        }
        Err(invalid("SemGen table full"))
    }

    fn grow(&mut self) -> io::Result<()> {
        let next_cap = self
            .capacity
            .checked_mul(2)
            .ok_or_else(|| invalid("SemGen growth capacity overflow"))?;
        let (new_map, new_file) = create_mapped(&self.path, self.epoch, self.origin_cut, next_cap)?;
        let mask = to_u64(next_cap - 1);
        let mut new_count = 0usize;
        for slot in 0..self.capacity {
            let k = self.map.atomic_u64(slot_key_offset(slot)).load(Ordering::Relaxed);
            if k == 0 {
                continue;
            }
            let d = self.map.atomic_u64(slot_digest_offset(slot)).load(Ordering::Relaxed);
            if d == 0 {
                continue;
            }
            let mut step = 0usize;
            while step < next_cap {
                let dst = to_usize(k.wrapping_add(to_u64(step)) & mask)?;
                let dst_key = new_map.atomic_u64(slot_key_offset(dst));
                if dst_key.load(Ordering::Relaxed) == 0 {
                    new_map
                        .atomic_u64(slot_digest_offset(dst))
                        .store(d, Ordering::Relaxed);
                    dst_key.store(k, Ordering::Release);
                    new_count += 1;
                    break;
                }
                step += 1;
            }
        }
        self.map = new_map;
        self._file = new_file;
        self.capacity = next_cap;
        self.count = new_count;
        self.write_header();
        Ok(())
    }

    fn write_header(&self) {
        let seq = self.map.atomic_u64(H_SEQ);
        let cur = seq.load(Ordering::Relaxed);
        seq.store(cur.wrapping_add(1), Ordering::Release);
        fence(Ordering::SeqCst);
        self.map
            .atomic_u64(H_PUBLISHED_CUT)
            .store(self.published_cut, Ordering::Relaxed);
        self.map
            .atomic_u64(H_ORIGIN_CUT)
            .store(self.origin_cut, Ordering::Relaxed);
        self.map
            .atomic_u64(H_REVISION)
            .store(self.revision, Ordering::Relaxed);
        self.map.copy_in(H_EPOCH, &self.epoch);
        self.map.copy_in(H_CHAIN, &self.chain);
        self.map
            .atomic_u64(H_COUNT)
            .store(to_u64(self.count), Ordering::Relaxed);
        seq.store(cur.wrapping_add(2), Ordering::Release);
    }

    /// Atomically publish the new `(published_cut, origin_cut, chain)` header and bump `revision`.
    pub fn commit(&mut self, published_cut: u64, origin_cut: u64, chain: [u8; 32]) {
        self.published_cut = published_cut;
        self.origin_cut = origin_cut;
        self.chain = chain;
        self.revision = self.revision.wrapping_add(1);
        self.write_header();
    }

    pub fn revision(&self) -> u64 {
        self.revision
    }
}

/// Read-only wait-free consumer of a `SemGen` SHM file (`capture::orders` and `decide`).
pub struct SemGenReader {
    path: PathBuf,
    map: Map,
    capacity: usize,
    inode: (u64, u64),
}

impl SemGenReader {
    /// Open and validate an existing `SemGen` SHM file read-only.
    pub fn open(path: &Path) -> io::Result<Self> {
        let file = File::open(path)?;
        let meta = file.metadata()?;
        let inode = (meta.dev(), meta.ino());
        let file_len = to_usize(meta.len())?;
        if file_len < HEADER_BYTES {
            return Err(invalid("SemGen file shorter than header"));
        }
        let map = Map::of(&file, file_len, false)?;
        let magic = map.atomic_u64(H_MAGIC).load(Ordering::Acquire);
        if magic != MAGIC {
            return Err(invalid("invalid SemGen magic"));
        }
        let capacity = to_usize(map.atomic_u64(H_CAPACITY).load(Ordering::Acquire))?;
        let expected_len = region_len(capacity)?;
        if file_len != expected_len {
            return Err(invalid("SemGen file size disagrees with header capacity"));
        }
        Ok(Self {
            path: path.to_path_buf(),
            map,
            capacity,
            inode,
        })
    }

    /// Re-open transparently if `semarb-catalog` replaced the file (restart or table growth).
    /// Returns `Ok(true)` when a new mapping was installed.
    pub fn refresh(&mut self) -> io::Result<bool> {
        let meta = fs::metadata(&self.path)?;
        let current = (meta.dev(), meta.ino());
        if current == self.inode {
            return Ok(false);
        }
        let reopened = Self::open(&self.path)?;
        *self = reopened;
        Ok(true)
    }

    /// Monotone publication revision counter (one atomic `Acquire` load, ~2 ns).
    pub fn revision(&self) -> u64 {
        self.map.atomic_u64(H_REVISION).load(Ordering::Acquire)
    }

    /// Seqlock-consistent read of the header metadata.
    pub fn header(&self) -> Option<SemGenHeader> {
        for _ in 0..MAX_HEADER_RETRIES {
            let s1 = self.map.atomic_u64(H_SEQ).load(Ordering::Acquire);
            if s1 & 1 != 0 {
                std::hint::spin_loop();
                continue;
            }
            let published_cut = self.map.atomic_u64(H_PUBLISHED_CUT).load(Ordering::Relaxed);
            let origin_cut = self.map.atomic_u64(H_ORIGIN_CUT).load(Ordering::Relaxed);
            let revision = self.map.atomic_u64(H_REVISION).load(Ordering::Relaxed);
            let mut epoch = [0u8; DIGEST_BYTES];
            let mut chain = [0u8; DIGEST_BYTES];
            self.map.copy_out(H_EPOCH, &mut epoch);
            self.map.copy_out(H_CHAIN, &mut chain);
            let count = self.map.atomic_u64(H_COUNT).load(Ordering::Relaxed);
            fence(Ordering::Acquire);
            let s2 = self.map.atomic_u64(H_SEQ).load(Ordering::Acquire);
            if s1 == s2 {
                return Some(SemGenHeader {
                    epoch,
                    origin_cut,
                    published_cut,
                    revision,
                    chain,
                    count,
                });
            }
        }
        None
    }

    /// Wait-free lookup of `key_hash`'s current nonzero `state_digest` (`None` if absent/withdrawn).
    pub fn get(&self, key_hash: u64) -> Option<u64> {
        let key = normalized_key(key_hash);
        let mask = to_u64(self.capacity - 1);
        let mut step = 0usize;
        while step < self.capacity {
            let slot_u64 = key.wrapping_add(to_u64(step)) & mask;
            let Ok(slot) = usize::try_from(slot_u64) else {
                return None;
            };
            let existing = self.map.atomic_u64(slot_key_offset(slot)).load(Ordering::Acquire);
            if existing == 0 {
                return None;
            }
            if existing == key {
                let digest = self.map.atomic_u64(slot_digest_offset(slot)).load(Ordering::Acquire);
                return (digest != 0).then_some(digest);
            }
            step += 1;
        }
        None
    }

    /// Return `true` iff every `(key_hash, expected_digest)` matches the live SHM table.
    pub fn verify(&self, expectations: &[(u64, u64)]) -> bool {
        expectations
            .iter()
            .all(|&(key, expected)| self.get(key) == Some(expected))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn semgen_wait_free_insert_update_withdraw_growth_and_restart_refresh() {
        let dir = std::env::temp_dir().join(format!(
            "sa-semgen-test-{}-{}",
            std::process::id(),
            crate::clock::now().monotonic_ns
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("mkdir");
        let path = path_for_tape(&dir);
        let epoch = [0x42; 32];
        let chain1 = [0x11; 32];
        let chain2 = [0x22; 32];

        // Start tiny (8 slots) so inserting 6 keys exercises automatic 2x growth + atomic rename.
        let mut writer = SemGenWriter::create(&path, epoch, 100, 8).expect("create");
        let mut reader = SemGenReader::open(&path).expect("open");
        assert_eq!(reader.revision(), 0);
        assert_eq!(reader.get(1), None);

        writer.set(0, 0xaaaa).expect("zero key normalizes to 1");
        writer.set(10, 0xbbbb).expect("set 10");
        writer.commit(150, 100, chain1);
        assert_eq!(reader.revision(), 1);
        let hdr = reader.header().expect("header 1");
        assert_eq!((hdr.epoch, hdr.origin_cut, hdr.published_cut, hdr.chain, hdr.revision), (epoch, 100, 150, chain1, 1));
        assert_eq!(reader.get(0), Some(0xaaaa));
        assert_eq!(reader.get(10), Some(0xbbbb));
        assert!(reader.verify(&[(0, 0xaaaa), (10, 0xbbbb)]));
        assert!(!reader.verify(&[(0, 0xaaaa), (10, 0xcccc)]));

        // Update + withdraw in place.
        writer.set(10, 0xcccc).expect("update 10");
        writer.set(0, 0).expect("withdraw 0");
        writer.commit(160, 100, chain2);
        assert_eq!(reader.get(0), None);
        assert_eq!(reader.get(10), Some(0xcccc));
        assert!(!reader.verify(&[(0, 0xaaaa)]));
        assert!(reader.verify(&[(10, 0xcccc)]));

        // Insert enough keys to force growth (`8 -> 16 -> 32`); reader detects inode replacement cleanly.
        for k in 100u64..112 {
            writer.set(k, k ^ 0x5555_aaaa).expect("grow insert");
        }
        writer.commit(200, 100, chain2);
        assert!(reader.refresh().expect("refresh after growth"));
        assert!(!reader.refresh().expect("second refresh is no-op"));
        assert_eq!(reader.get(0), None, "withdrawn entry dropped on growth");
        assert_eq!(reader.get(10), Some(0xcccc));
        for k in 100u64..112 {
            assert_eq!(reader.get(k), Some(k ^ 0x5555_aaaa));
        }
        assert_eq!(reader.header().expect("post-grow header").published_cut, 200);

        // Simulate `semarb-catalog` restart replacing file with new epoch/origin.
        let mut restarted = SemGenWriter::create(&path, [0x99; 32], 500, 16).expect("restart");
        restarted.set(10, 0xdddd).expect("restarted set");
        restarted.commit(550, 500, [0x33; 32]);
        assert!(reader.refresh().expect("refresh after restart"));
        assert_eq!(reader.header().expect("restarted header").origin_cut, 500);
        assert_eq!(reader.get(10), Some(0xdddd));

        let _ = fs::remove_dir_all(&dir);
    }
}
