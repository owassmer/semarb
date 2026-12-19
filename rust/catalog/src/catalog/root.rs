//! Content-addressed durable persistence for System One's Meaning root
//! (`reading::semantic::root`, CONSTITUTION §VIII.1).
//!
//! Each root file `<catalog_ops_dir>/meaning/root_<tag>_<cut:020>.zst` (`tag`: [`Identity::tag`]; a
//! legacy `root_<cut:020>.zst` still reads) starts with a fixed 232-byte
//! uncompressed authenticated header followed by a zstd-compressed `reading::semantic::root::write`
//! payload:
//!
//! - `magic` (`16` B): `"SEMARB_MROOT_V01"`
//! - `code_identity` (`32` B): build-time SHA-256 over `reading/src`, `view/src`, `exact/src`
//! - `form` (`32` B): `reading::semantic::root::form()`
//! - `epoch` (`32` B): tape source + documents edition epoch
//! - `cut0_digest` (`32` B): SHA-256 of post-witness cut-0 `root::write(fresh)`
//! - `cut` (`8` B LE): exclusive receipt frontier (`follower.covered()`)
//! - `view_cut` (`8` B LE): last catalog step's exclusive cut (`follower.view().cut_u64()`)
//! - `chain` (`32` B): catalog publisher chain through `view_cut` / `cut`
//! - `payload_sha256` (`32` B): SHA-256 of the uncompressed `root::write` bytes
//! - `raw_len` (`8` B LE): exact uncompressed byte length of the `root::write` payload
//!
//! Keeping the header uncompressed lets `catalog identity` and warm startup validate compatibility
//! in microseconds without decompressing gigabytes. Background persistence offloads SHA-256,
//! zstd compression, `sync_all`, atomic rename, directory sync, and pruning to a dedicated writer
//! thread so serving never stalls on disk I/O.

use intake::{bus::Replica, ops};
use reading::semantic::{live::SystemOne, root as semantic_root};
use sha2::{Digest, Sha256};
use std::{
    fs::{self, File},
    io::{self, Read, Seek, SeekFrom, Write},
    path::{Path, PathBuf},
    sync::{
        atomic::{AtomicBool, AtomicU64, Ordering},
        mpsc, Arc,
    },
    thread::{self, JoinHandle},
    time::Instant,
};
use tape::{blob::BlobStore, segment::sync_parent_dir};

/// Subdirectory under `<catalog_ops_dir>` holding persisted Meaning roots.
pub const DIR: &str = "meaning";

/// Fixed file format magic prefix.
const MAGIC: &[u8; 16] = b"SEMARB_MROOT_V01";
// classified(wire_fact): SHA-256 digest length in bytes
const DIGEST_BYTES: usize = 32;
// classified(wire_fact): little-endian u64 width in bytes
const U64_BYTES: usize = 8;
// classified(wire_fact): 16 magic + 6*32 digests + 3*8 u64 = 232 bytes
const HEADER_BYTES: usize = MAGIC.len() + DIGEST_BYTES * 6 + U64_BYTES * 3;
// classified(estimated_band): cap initial decompression preallocation at 16 MiB; larger validated roots grow up to header.raw_len
const MAX_INITIAL_DECODE_CAP: usize = 16 << 20;

// classified(estimated_band): zstd level 3 balances ~300 MB/s compression speed with ~5-8x ratio on semantic roots
const ZSTD_LEVEL: i32 = 3;

// classified(estimated_band): keep 3 newest roots so crash/unflushed-tail fallback always has a prior compatible root within bounded disk
pub const MAX_KEPT_ROOTS: usize = 3;
// classified(wire_fact): eight bytes of the identity digest, sixteen hex digits, name a root's build
const TAG_BYTES: usize = 8;

/// Compatibility tuple binding a Meaning root to the exact semantic build, schema, tape epoch,
/// and post-witness cut-0 state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Identity {
    pub code_identity: [u8; 32],
    pub form: [u8; 32],
    pub epoch: [u8; 32],
    pub cut0_digest: [u8; 32],
}

impl Identity {
    /// Compute the compatibility identity for this build and `fresh` (opened at cut 0 after
    /// witness folding).
    pub fn of(epoch: [u8; 32], fresh: &SystemOne) -> Self {
        Self {
            code_identity: semantic_root::code_identity(),
            form: semantic_root::form(),
            epoch,
            cut0_digest: semantic_root::cut0_digest(fresh),
        }
    }

    /// What a root's file name says of the build that wrote it: the first [`TAG_BYTES`] bytes of
    /// SHA-256 over the four fields, in hex. A shadow catalog and the serving one write roots of
    /// different identities into one directory during a cutover; each prunes only its own.
    pub fn tag(&self) -> String {
        let mut hasher = Sha256::new();
        for part in [&self.code_identity, &self.form, &self.epoch, &self.cut0_digest] {
            hasher.update(part);
        }
        let digest: [u8; 32] = hasher.finalize().into();
        hex32(&digest).chars().take(TAG_BYTES + TAG_BYTES).collect()
    }
}

/// Authenticated 232-byte uncompressed header stored ahead of the zstd payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    pub identity: Identity,
    pub cut: u64,
    pub view_cut: u64,
    pub chain: [u8; 32],
    pub payload_sha256: [u8; 32],
    pub raw_len: u64,
}

impl Header {
    fn encode(&self) -> [u8; HEADER_BYTES] {
        let mut buf = [0u8; HEADER_BYTES];
        let mut off = 0usize;
        let mut put = |slice: &[u8]| {
            buf[off..off + slice.len()].copy_from_slice(slice);
            off += slice.len();
        };
        put(MAGIC);
        put(&self.identity.code_identity);
        put(&self.identity.form);
        put(&self.identity.epoch);
        put(&self.identity.cut0_digest);
        put(&self.cut.to_le_bytes());
        put(&self.view_cut.to_le_bytes());
        put(&self.chain);
        put(&self.payload_sha256);
        put(&self.raw_len.to_le_bytes());
        debug_assert_eq!(off, HEADER_BYTES);
        buf
    }

    fn decode(buf: &[u8; HEADER_BYTES]) -> Result<Self, String> {
        if &buf[..MAGIC.len()] != MAGIC {
            return Err("invalid Meaning root magic".into());
        }
        let mut off = MAGIC.len();
        let take_32 = |off: &mut usize| -> [u8; DIGEST_BYTES] {
            let mut out = [0u8; DIGEST_BYTES];
            out.copy_from_slice(&buf[*off..*off + DIGEST_BYTES]);
            *off += DIGEST_BYTES;
            out
        };
        let take_u64 = |off: &mut usize| -> u64 {
            let mut out = [0u8; U64_BYTES];
            out.copy_from_slice(&buf[*off..*off + U64_BYTES]);
            *off += U64_BYTES;
            u64::from_le_bytes(out)
        };
        let identity = Identity {
            code_identity: take_32(&mut off),
            form: take_32(&mut off),
            epoch: take_32(&mut off),
            cut0_digest: take_32(&mut off),
        };
        let cut = take_u64(&mut off);
        let view_cut = take_u64(&mut off);
        let chain = take_32(&mut off);
        let payload_sha256 = take_32(&mut off);
        let raw_len = take_u64(&mut off);
        debug_assert_eq!(off, HEADER_BYTES);
        Ok(Self {
            identity,
            cut,
            view_cut,
            chain,
            payload_sha256,
            raw_len,
        })
    }
}

/// Directory storing persisted Meaning roots beside a catalog `ops` store.
pub fn meaning_dir(ops_dir: &Path) -> PathBuf {
    ops_dir.join(DIR)
}

/// Lowercase hex encoding for 32-byte digests in JSON and logs.
pub fn hex32(bytes: &[u8; 32]) -> String {
    // classified(wire_fact): lowercase hexadecimal alphabet
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() + bytes.len());
    for &b in bytes {
        // classified(wire_fact): high 4-bit nibble
        out.push(char::from(HEX[usize::from(b >> 4)]));
        // classified(wire_fact): low 4-bit nibble
        out.push(char::from(HEX[usize::from(b & 0x0f)]));
    }
    out
}

fn parse_root_filename(name: &str) -> Option<u64> {
    // classified(wire_fact): zero-padded u64 decimal width in root filename
    const DIGITS_LEN: usize = 20;
    // classified(wire_fact): base-10 positional radix
    const DECIMAL_RADIX: u64 = 10;
    // The grammar is `root_<tag>_<cut>.zst`, or `root_<cut>.zst` for a root written before
    // identities named their files: cut at each separator and compare whole tokens.
    let (stem, extension) = name.split_once('.')?;
    if extension != "zst" {
        return None;
    }
    let mut tokens = stem.split('_');
    if tokens.next()? != "root" {
        return None;
    }
    let first = tokens.next()?;
    let digits = match tokens.next() {
        None => first,
        Some(digits)
            if first.len() == TAG_BYTES + TAG_BYTES
                && first.bytes().all(|b| b.is_ascii_hexdigit()) =>
        {
            digits
        }
        Some(_) => return None,
    };
    if tokens.next().is_some() {
        return None;
    }
    if digits.len() != DIGITS_LEN {
        return None;
    }
    let mut cut = 0u64;
    for b in digits.bytes() {
        if !b.is_ascii_digit() {
            return None;
        }
        cut = cut.checked_mul(DECIMAL_RADIX)?.checked_add(u64::from(b - b'0'))?;
    }
    Some(cut)
}

/// List every persisted root file in `dir`, of any identity, newest cut first.
pub fn list_roots(ops_dir: &Path) -> io::Result<Vec<(u64, PathBuf)>> {
    let dir = meaning_dir(ops_dir);
    if !dir.is_dir() {
        return Ok(Vec::new());
    }
    let mut found = Vec::new();
    for entry in fs::read_dir(&dir)? {
        let path = entry?.path();
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if let Some(cut) = parse_root_filename(name) {
            found.push((cut, path));
        }
    }
    found.sort_by_key(|a| std::cmp::Reverse(a.0));
    Ok(found)
}

/// Read and parse only the 232-byte uncompressed header of a root file.
pub fn read_header(path: &Path) -> Result<Header, String> {
    let mut file = File::open(path).map_err(|e| format!("open {}: {e}", path.display()))?;
    let mut buf = [0u8; HEADER_BYTES];
    file.read_exact(&mut buf)
        .map_err(|e| format!("read header {}: {e}", path.display()))?;
    Header::decode(&buf)
}

/// Metadata summary of a compatible persisted root for `catalog identity`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompatibleRoot {
    pub path: PathBuf,
    pub header: Header,
}

fn identity_mismatch(expected: &Identity, found: &Identity) -> &'static str {
    if found.code_identity != expected.code_identity {
        "code_identity"
    } else if found.form != expected.form {
        "form"
    } else if found.epoch != expected.epoch {
        "epoch"
    } else {
        "cut0_digest"
    }
}

/// Check whether `ops_dir` has the checkpoints or unpruned steps needed to reach `cut`.
pub fn ops_can_open(ops_dir: &Path, cut: u64) -> bool {
    if matches!(ops::opens_through(ops_dir, cut), Ok(true)) {
        return true;
    }
    !ops_dir.join("pruned").exists() && ops::Steps::open_store(ops_dir).is_ok()
}

/// Fast metadata-only scan for the newest Meaning root matching `identity` whose `ops` store can
/// reconstruct its paired `View` replica. Used by `catalog identity`.
pub fn find_compatible(ops_dir: &Path, identity: Identity) -> Result<Option<CompatibleRoot>, String> {
    let roots = list_roots(ops_dir).map_err(|e| format!("list meaning roots: {e}"))?;
    for (file_cut, path) in roots {
        let Ok(header) = read_header(&path) else {
            continue;
        };
        if header.cut != file_cut || header.cut == 0 || header.view_cut == 0 || header.view_cut > header.cut {
            continue;
        }
        if header.identity != identity {
            continue;
        }
        if !ops_can_open(ops_dir, header.cut) {
            continue;
        }
        return Ok(Some(CompatibleRoot { path, header }));
    }
    Ok(None)
}

struct HashingZstdWriter<'a, W: Write> {
    encoder: zstd::stream::Encoder<'a, W>,
    hasher: Sha256,
    raw_len: u64,
}

impl<'a, W: Write> HashingZstdWriter<'a, W> {
    fn new(inner: W, level: i32) -> io::Result<Self> {
        let mut encoder = zstd::stream::Encoder::new(inner, level)?;
        encoder.include_checksum(true)?;
        Ok(Self {
            encoder,
            hasher: Sha256::new(),
            raw_len: 0,
        })
    }

    fn finish(self) -> io::Result<(W, [u8; 32], u64)> {
        let inner = self.encoder.finish()?;
        let sha: [u8; 32] = self.hasher.finalize().into();
        Ok((inner, sha, self.raw_len))
    }
}

impl<W: Write> Write for HashingZstdWriter<'_, W> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let n = self.encoder.write(buf)?;
        self.hasher.update(&buf[..n]);
        let added = u64::try_from(n).map_err(|_| io::Error::other("chunk length fits u64"))?;
        self.raw_len = self
            .raw_len
            .checked_add(added)
            .ok_or_else(|| io::Error::other("Meaning root exceeds u64 bytes"))?;
        Ok(n)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.encoder.flush()
    }
}

/// Monotonic per-process nonce ensuring concurrent `try_submit` and `flush_and_join` staging
/// writes at the same `(identity, cut)` never share or unlink each other's `.tmp` path.
static TMP_NONCE: AtomicU64 = AtomicU64::new(0);

struct StagedRoot {
    tmp_path: PathBuf,
    final_path: PathBuf,
    cut: u64,
    view_cut: u64,
    raw_len: u64,
    compressed_bytes: u64,
}

/// Stream `one` directly through a 64 KiB zstd encoder + SHA-256 hasher into a staged `.tmp`
/// file (zero multi-GB in-memory `Vec<u8>` buffer), rewind to write the authenticated 232-byte
/// header, and return the staged file ready for background `sync_all` + atomic rename + pruning.
fn stage_root_file_streaming(
    ops_dir: &Path,
    identity: Identity,
    cut: u64,
    view_cut: u64,
    chain: [u8; 32],
    one: &SystemOne,
) -> Result<StagedRoot, String> {
    if cut == 0 || view_cut == 0 || view_cut > cut {
        return Err(format!("invalid Meaning root cut={cut} view_cut={view_cut}"));
    }
    let dir = meaning_dir(ops_dir);
    fs::create_dir_all(&dir).map_err(|e| format!("create {}: {e}", dir.display()))?;
    let tag = identity.tag();
    let final_path = dir.join(format!("root_{tag}_{cut:020}.zst"));
    let nonce = TMP_NONCE.fetch_add(1, Ordering::Relaxed);
    let tmp_path = dir.join(format!(
        ".root_{tag}_{cut:020}.{}.{nonce}.zst.tmp",
        std::process::id()
    ));
    let write_res = (|| -> io::Result<(u64, u64)> {
        let mut file = File::create(&tmp_path)?;
        file.write_all(&[0u8; HEADER_BYTES])?;
        let (mut file, payload_sha256, raw_len) = {
            let mut writer = HashingZstdWriter::new(file, ZSTD_LEVEL)?;
            semantic_root::write_to(one, &mut writer)?;
            writer.finish()?
        };
        let compressed_bytes = file.stream_position()?;
        let header = Header {
            identity,
            cut,
            view_cut,
            chain,
            payload_sha256,
            raw_len,
        };
        file.seek(SeekFrom::Start(0))?;
        file.write_all(&header.encode())?;
        file.flush()?;
        Ok((raw_len, compressed_bytes))
    })();
    match write_res {
        Ok((raw_len, compressed_bytes)) => Ok(StagedRoot {
            tmp_path,
            final_path,
            cut,
            view_cut,
            raw_len,
            compressed_bytes,
        }),
        Err(err) => {
            let _ = fs::remove_file(&tmp_path);
            Err(format!("stream Meaning root {}: {err}", tmp_path.display()))
        }
    }
}

fn commit_staged_root(
    ops_dir: &Path,
    identity: Identity,
    staged: &StagedRoot,
    keep: usize,
) -> Result<(PathBuf, u64), String> {
    let sync_res = (|| -> io::Result<()> {
        let file = fs::OpenOptions::new().write(true).open(&staged.tmp_path)?;
        file.sync_all()
    })();
    if let Err(err) = sync_res {
        let _ = fs::remove_file(&staged.tmp_path);
        return Err(format!("sync {}: {err}", staged.tmp_path.display()));
    }
    if let Err(err) = fs::rename(&staged.tmp_path, &staged.final_path) {
        let _ = fs::remove_file(&staged.tmp_path);
        return Err(format!(
            "rename {} -> {}: {err}",
            staged.tmp_path.display(),
            staged.final_path.display()
        ));
    }
    sync_parent_dir(&staged.final_path).map_err(|e| format!("sync {}: {e}", staged.final_path.display()))?;
    prune_roots(ops_dir, identity, staged.cut, &staged.final_path, keep)?;
    Ok((staged.final_path.clone(), staged.compressed_bytes))
}

fn prune_roots(
    ops_dir: &Path,
    identity: Identity,
    cut: u64,
    final_path: &Path,
    keep: usize,
) -> Result<(), String> {
    let keep_count = keep.max(1);
    let existing = list_roots(ops_dir).map_err(|e| format!("list roots after write: {e}"))?;
    let mut removed = false;
    let mut kept_own = 0usize;
    for (old_cut, old_path) in existing {
        match read_header(&old_path) {
            Ok(header) if header.identity == identity => {
                kept_own += 1;
                if kept_own > keep_count && old_cut < cut {
                    if let Err(e) = fs::remove_file(&old_path) {
                        eprintln!("catalog: prune old Meaning root {}: {e}", old_path.display());
                    } else {
                        removed = true;
                    }
                }
            }
            Ok(_) | Err(_) => {
                // Once the active identity has durably persisted a root, prune superseded
                // foreign-identity and unreadable roots so retired builds never leak disk.
                if old_path != final_path {
                    if let Err(e) = fs::remove_file(&old_path) {
                        eprintln!("catalog: prune retired Meaning root {}: {e}", old_path.display());
                    } else {
                        removed = true;
                    }
                }
            }
        }
    }
    if removed {
        let _ = sync_parent_dir(final_path);
    }
    Ok(())
}

/// Write a single Meaning root atomically (`tmp` -> zstd stream -> `sync_all` -> `rename` ->
/// `sync_parent_dir`) and prune older roots beyond `keep`.
pub fn write_root_file(
    ops_dir: &Path,
    identity: Identity,
    cut: u64,
    view_cut: u64,
    chain: [u8; 32],
    raw: &[u8],
    keep: usize,
) -> Result<(PathBuf, u64), String> {
    if cut == 0 || view_cut == 0 || view_cut > cut {
        return Err(format!("invalid Meaning root cut={cut} view_cut={view_cut}"));
    }
    let dir = meaning_dir(ops_dir);
    fs::create_dir_all(&dir).map_err(|e| format!("create {}: {e}", dir.display()))?;
    let payload_sha256: [u8; 32] = Sha256::digest(raw).into();
    let raw_len = u64::try_from(raw.len()).map_err(|_| "Meaning root exceeds u64 bytes".to_owned())?;
    let header = Header {
        identity,
        cut,
        view_cut,
        chain,
        payload_sha256,
        raw_len,
    };
    let tag = identity.tag();
    let final_path = dir.join(format!("root_{tag}_{cut:020}.zst"));
    let nonce = TMP_NONCE.fetch_add(1, Ordering::Relaxed);
    let tmp_path = dir.join(format!(
        ".root_{tag}_{cut:020}.{}.{nonce}.zst.tmp",
        std::process::id()
    ));
    let write_res = (|| -> io::Result<u64> {
        let mut file = File::create(&tmp_path)?;
        file.write_all(&header.encode())?;
        {
            let mut encoder = zstd::stream::Encoder::new(&mut file, ZSTD_LEVEL)?;
            encoder.include_checksum(true)?;
            encoder.write_all(raw)?;
            encoder.finish()?;
        }
        file.sync_all()?;
        let compressed_bytes = file.metadata()?.len();
        Ok(compressed_bytes)
    })();
    let compressed_bytes = match write_res {
        Ok(bytes) => bytes,
        Err(err) => {
            let _ = fs::remove_file(&tmp_path);
            return Err(format!("write {}: {err}", tmp_path.display()));
        }
    };
    if let Err(err) = fs::rename(&tmp_path, &final_path) {
        let _ = fs::remove_file(&tmp_path);
        return Err(format!("rename {} -> {}: {err}", tmp_path.display(), final_path.display()));
    }
    sync_parent_dir(&final_path).map_err(|e| format!("sync {}: {e}", dir.display()))?;
    prune_roots(ops_dir, identity, cut, &final_path, keep)?;
    Ok((final_path, compressed_bytes))
}

/// Reconstruct the paired catalog-plane `Replica` at `(cut, view_cut, chain)` from `ops_dir`
/// without decoding raw tape receipts. Fails closed on any chain or `view_cut` mismatch.
fn reconstruct_replica(
    ops_dir: &Path,
    blobs: &BlobStore,
    cut: u64,
    view_cut: u64,
    chain: [u8; 32],
) -> Result<Replica, String> {
    let (replica, actual_chain) =
        match ops::open_through(ops_dir, Some(blobs.clone()), cut, |_, _| Ok(())) {
            Ok(Some(opened)) => {
                let c = opened.replica.chain();
                (opened.replica, c)
            }
            Ok(None) => {
                let mut steps = ops::Steps::open_store(ops_dir).map_err(|e| {
                    format!("no ops checkpoint before {cut} and store cannot open from 0: {e}")
                })?;
                let mut replica =
                    Replica::new_for(Some(intake::Plane::Catalog), Some(blobs.clone()));
                let mut last_chain = None;
                while let Some(published) = steps
                    .next_step()
                    .map_err(|e| format!("read ops step before {cut}: {e}"))?
                {
                    if published.step.cut() >= cut {
                        break;
                    }
                    replica
                        .advance(&published.step)
                        .map_err(|e| format!("apply ops step {}: {e:?}", published.step.cut()))?;
                    last_chain = Some(published.chain);
                }
                (replica, last_chain)
            }
            Err(e) => return Err(format!("open ops through {cut}: {e}")),
        };
    if replica.view().cut_u64() != view_cut {
        return Err(format!(
            "ops view_cut {} differs from Meaning root view_cut {view_cut} at cut {cut}",
            replica.view().cut_u64()
        ));
    }
    if actual_chain != Some(chain) {
        return Err(format!(
            "ops chain differs from Meaning root chain {} at cut {cut}",
            hex32(&chain)
        ));
    }
    Ok(Replica::at(
        replica.into_folded(),
        Some(blobs.clone()),
        cut,
        chain,
    ))
}

fn read_and_verify_payload(path: &Path, header: &Header) -> Result<Vec<u8>, String> {
    let mut file = File::open(path).map_err(|e| format!("open {}: {e}", path.display()))?;
    let mut skip = [0u8; HEADER_BYTES];
    file.read_exact(&mut skip)
        .map_err(|e| format!("read header {}: {e}", path.display()))?;
    let expected_len = usize::try_from(header.raw_len)
        .map_err(|_| "Meaning root raw_len does not fit usize".to_owned())?;
    let limit = header
        .raw_len
        .checked_add(1)
        .ok_or_else(|| "Meaning root raw_len overflow".to_owned())?;
    let mut decoder = zstd::stream::Decoder::new(file)
        .map_err(|e| format!("zstd decoder {}: {e}", path.display()))?;
    let mut raw = Vec::with_capacity(expected_len.min(MAX_INITIAL_DECODE_CAP));
    decoder
        .by_ref()
        .take(limit)
        .read_to_end(&mut raw)
        .map_err(|e| format!("decompress {}: {e}", path.display()))?;
    if raw.len() != expected_len {
        return Err(format!(
            "decompressed length {} differs from header raw_len {}",
            raw.len(),
            header.raw_len
        ));
    }
    let actual_sha: [u8; 32] = Sha256::digest(&raw).into();
    if actual_sha != header.payload_sha256 {
        return Err(format!(
            "payload sha256 mismatch: expected {}, got {}",
            hex32(&header.payload_sha256),
            hex32(&actual_sha)
        ));
    }
    Ok(raw)
}

/// Outcome of booting a cold `SystemOne` directly from the newest catalog-plane `ops` checkpoint.
pub struct CheckpointBoot {
    pub replica: Box<Replica>,
    pub origin_cut: u64,
    pub chain: [u8; 32],
}

/// When no compatible Meaning root exists, boot `one` directly from the newest catalog-plane
/// `ops` checkpoint in `ops_dir` instead of replaying the tape from receipt 0. Returns `Ok(None)`
/// when `ops_dir` holds no checkpoint yet (fresh or small tapes fall back to cut 0).
pub fn boot_from_checkpoint(
    ops_dir: &Path,
    blobs: &BlobStore,
    one: &mut SystemOne,
) -> Result<Option<CheckpointBoot>, String> {
    if !ops_dir.is_dir() {
        return Ok(None);
    }
    match ops::stored_forms(ops_dir) {
        Ok(Some(_)) => {}
        Ok(None) => return Ok(None),
        Err(e) => {
            eprintln!("catalog: cannot inspect ops forms in {}: {e}", ops_dir.display());
            return Ok(None);
        }
    }
    match ops::opens_through(ops_dir, u64::MAX) {
        Ok(true) => {}
        Ok(false) => return Ok(None),
        Err(e) => {
            eprintln!("catalog: cannot inspect ops checkpoints in {}: {e}", ops_dir.display());
            return Ok(None);
        }
    }
    let started = Instant::now();
    let Some(resumed) = ops::resume_at(ops_dir, Some(blobs.clone()), u64::MAX)
        .map_err(|e| format!("resume catalog ops checkpoint: {e}"))?
    else {
        return Ok(None);
    };
    if resumed.publisher.fold().plane() != Some(intake::Plane::Catalog) {
        return Err("catalog ops checkpoint holds a different plane".into());
    }
    let origin_cut = resumed
        .cut
        .checked_add(1)
        .ok_or_else(|| "catalog ops checkpoint cut overflow".to_owned())?;
    let view_cut = resumed.publisher.view().cut_u64();
    if view_cut != origin_cut {
        return Err(format!(
            "catalog ops checkpoint view_cut {view_cut} differs from origin_cut {origin_cut}"
        ));
    }
    let chain = resumed.steps.chain();
    if resumed.publisher.chain() != chain {
        return Err(format!(
            "catalog ops checkpoint chain differs from steps chain at {origin_cut}"
        ));
    }
    one.boot_from_view(resumed.publisher.view(), origin_cut)?;
    let replica = Replica::at(
        resumed.publisher.into_folded(),
        Some(blobs.clone()),
        origin_cut,
        chain,
    );
    println!(
        "catalog: booted System One from ops checkpoint at origin_cut {} ({} listings, {} ms)",
        origin_cut,
        one.decision_census().listings,
        started.elapsed().as_millis()
    );
    Ok(Some(CheckpointBoot {
        replica: Box::new(replica),
        origin_cut,
        chain,
    }))
}

/// Outcome of attempting warm Meaning-root restoration on startup.
pub enum Restored {
    /// Restored both `View` replica (from `ops`) and `SystemOne` (from the Meaning root) at one
    /// verified `(cut, view_cut, chain)`.
    Warm {
        replica: Box<Replica>,
        one: Box<SystemOne>,
        cut: u64,
        view_cut: u64,
        chain: [u8; 32],
        path: PathBuf,
    },
    /// No compatible & pairable Meaning root existed; proceed cold with `one`.
    Cold {
        one: Box<SystemOne>,
        reason: String,
    },
}

/// Scan `<ops_dir>/meaning/root_*.zst` newest-first, restoring the newest compatible root whose
/// header, payload digest, `SystemOne` state, and paired catalog `ops` replica all verify cleanly.
/// Never fails startup on corrupt/stale roots; logs each rejected candidate and falls back to the
/// next older root or cold recovery.
pub fn restore_latest(
    ops_dir: &Path,
    blobs: &BlobStore,
    identity: Identity,
    fresh: SystemOne,
    make_fresh: &mut dyn FnMut() -> Result<SystemOne, String>,
) -> Result<Restored, String> {
    let roots = match list_roots(ops_dir) {
        Ok(roots) => roots,
        Err(e) => {
            return Ok(Restored::Cold {
                one: Box::new(fresh),
                reason: format!("cannot scan meaning dir: {e}"),
            });
        }
    };
    if roots.is_empty() {
        return Ok(Restored::Cold {
            one: Box::new(fresh),
            reason: "no persisted Meaning root found".into(),
        });
    }

    let mut fresh_slot = Some(fresh);
    let mut last_reason = String::from("no compatible Meaning root");
    for (file_cut, path) in roots {
        let header = match read_header(&path) {
            Ok(h) => h,
            Err(why) => {
                eprintln!("catalog: skipping Meaning root {}: {why}", path.display());
                last_reason = why;
                continue;
            }
        };
        if header.cut != file_cut || header.cut == 0 || header.view_cut == 0 || header.view_cut > header.cut {
            let why = format!(
                "inconsistent header cut={} view_cut={} for filename cut={file_cut}",
                header.cut, header.view_cut
            );
            eprintln!("catalog: skipping Meaning root {}: {why}", path.display());
            last_reason = why;
            continue;
        }
        if header.identity != identity {
            let field = identity_mismatch(&identity, &header.identity);
            let why = format!("{field} mismatch");
            eprintln!("catalog: skipping Meaning root {}: {why}", path.display());
            last_reason = why;
            continue;
        }
        let started = Instant::now();
        let replica = match reconstruct_replica(ops_dir, blobs, header.cut, header.view_cut, header.chain) {
            Ok(r) => r,
            Err(why) => {
                eprintln!("catalog: skipping Meaning root {}: {why}", path.display());
                last_reason = why;
                continue;
            }
        };
        let raw = match read_and_verify_payload(&path, &header) {
            Ok(bytes) => bytes,
            Err(why) => {
                eprintln!("catalog: skipping Meaning root {}: {why}", path.display());
                last_reason = why;
                continue;
            }
        };
        let candidate_fresh = match fresh_slot.take() {
            Some(one) => one,
            None => make_fresh()?,
        };
        match semantic_root::read(candidate_fresh, &raw) {
            Ok(one) => {
                println!(
                    "catalog: restored Meaning root {} at cut {} (view_cut {}, {} raw bytes, {} ms)",
                    path.display(),
                    header.cut,
                    header.view_cut,
                    raw.len(),
                    started.elapsed().as_millis()
                );
                return Ok(Restored::Warm {
                    replica: Box::new(replica),
                    one: Box::new(one),
                    cut: header.cut,
                    view_cut: header.view_cut,
                    chain: header.chain,
                    path,
                });
            }
            Err(why) => {
                eprintln!("catalog: skipping Meaning root {}: {why}", path.display());
                last_reason = why;
            }
        }
    }

    let one = match fresh_slot.take() {
        Some(one) => one,
        None => make_fresh()?,
    };
    Ok(Restored::Cold {
        one: Box::new(one),
        reason: last_reason,
    })
}

struct ClearOnDrop(Arc<AtomicBool>);

impl Drop for ClearOnDrop {
    fn drop(&mut self) {
        self.0.store(false, Ordering::Release);
    }
}

/// Background writer thread that syncs, atomically renames, and prunes streamed Meaning roots
/// off the catalog serving thread with zero multi-GB in-memory payload buffers.
pub struct RootWriter {
    ops_dir: PathBuf,
    identity: Identity,
    tx: Option<mpsc::SyncSender<StagedRoot>>,
    busy: Arc<AtomicBool>,
    handle: Option<JoinHandle<Result<(), String>>>,
}

/// Borrowed snapshot arguments for a synchronous shutdown Meaning root flush.
pub struct RootSnapshot<'a> {
    pub cut: u64,
    pub view_cut: u64,
    pub chain: [u8; 32],
    pub one: &'a SystemOne,
}

impl RootWriter {
    pub fn spawn(ops_dir: PathBuf, identity: Identity, keep: usize) -> Result<Self, String> {
        let (tx, rx) = mpsc::sync_channel::<StagedRoot>(1);
        let busy = Arc::new(AtomicBool::new(false));
        let worker_busy = Arc::clone(&busy);
        let worker_ops_dir = ops_dir.clone();
        let handle = thread::Builder::new()
            .name("catalog-meaning-root".to_owned())
            .spawn(move || -> Result<(), String> {
                let mut last_err: Result<(), String> = Ok(());
                for job in rx {
                    let _guard = ClearOnDrop(Arc::clone(&worker_busy));
                    let started = Instant::now();
                    match commit_staged_root(&worker_ops_dir, identity, &job, keep) {
                        Ok((path, compressed)) => {
                            println!(
                                "catalog: wrote Meaning root {} at cut {} (view_cut {}, {} -> {} bytes, {} ms sync)",
                                path.display(),
                                job.cut,
                                job.view_cut,
                                job.raw_len,
                                compressed,
                                started.elapsed().as_millis()
                            );
                            last_err = Ok(());
                        }
                        Err(why) => {
                            eprintln!("catalog: failed to write Meaning root at cut {}: {why}", job.cut);
                            last_err = Err(why);
                        }
                    }
                }
                last_err
            })
            .map_err(|e| format!("spawn Meaning root writer thread: {e}"))?;
        Ok(Self {
            ops_dir,
            identity,
            tx: Some(tx),
            busy,
            handle: Some(handle),
        })
    }

    /// Submit a non-blocking periodic snapshot if the writer thread is idle. Streams `one`
    /// directly through a 64 KiB zstd encoder to a staged `.tmp` file (zero multi-GB RAM spike)
    /// and hands `fsync`/rename/pruning to the background worker.
    pub fn try_submit(
        &self,
        cut: u64,
        view_cut: u64,
        chain: [u8; 32],
        one: &SystemOne,
    ) -> bool {
        if cut == 0 || view_cut == 0 || view_cut > cut {
            return false;
        }
        let Some(tx) = &self.tx else {
            return false;
        };
        if self.busy.swap(true, Ordering::AcqRel) {
            return false;
        }
        let started = Instant::now();
        let staged = match stage_root_file_streaming(
            &self.ops_dir,
            self.identity,
            cut,
            view_cut,
            chain,
            one,
        ) {
            Ok(staged) => staged,
            Err(why) => {
                eprintln!("catalog: failed to stream Meaning root at cut {cut}: {why}");
                self.busy.store(false, Ordering::Release);
                return false;
            }
        };
        let stream_ms = started.elapsed().as_millis();
        let raw_len = staged.raw_len;
        let compressed_bytes = staged.compressed_bytes;
        match tx.try_send(staged) {
            Ok(()) => {
                println!(
                    "catalog: queued streamed Meaning root at cut {} ({} -> {} bytes, {} ms)",
                    cut, raw_len, compressed_bytes, stream_ms
                );
                true
            }
            Err(mpsc::TrySendError::Full(staged) | mpsc::TrySendError::Disconnected(staged)) => {
                let _ = fs::remove_file(&staged.tmp_path);
                self.busy.store(false, Ordering::Release);
                false
            }
        }
    }

    /// Synchronously flush a final Meaning root at `(cut, view_cut, chain)` (waiting for any
    /// in-flight background write first) and join the writer thread before shutdown.
    pub fn flush_and_join(mut self, final_cut: Option<RootSnapshot<'_>>) -> Result<(), String> {
        if let Some(snap) = final_cut {
            if snap.cut > 0 && snap.view_cut > 0 && snap.view_cut <= snap.cut {
                if let Some(tx) = &self.tx {
                    let staged = stage_root_file_streaming(
                        &self.ops_dir,
                        self.identity,
                        snap.cut,
                        snap.view_cut,
                        snap.chain,
                        snap.one,
                    )?;
                    tx.send(staged)
                        .map_err(|_| "Meaning root writer thread exited unexpectedly".to_owned())?;
                }
            }
        }
        self.tx = None;
        match self.handle.take() {
            Some(handle) => match handle.join() {
                Ok(res) => res,
                Err(_) => Err("Meaning root writer thread panicked".to_owned()),
            },
            None => Ok(()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn identity(seed: u8) -> Identity {
        Identity { code_identity: [seed; 32], form: [1; 32], epoch: [2; 32], cut0_digest: [3; 32] }
    }

    #[test]
    fn active_build_prunes_superseded_foreign_and_legacy_roots_after_durable_write() {
        let ops = std::env::temp_dir().join(format!("sa-roots-{}", std::process::id()));
        let _ = fs::remove_dir_all(&ops);
        let (retired, active) = (identity(7), identity(9));
        assert_ne!(retired.tag(), active.tag());
        for cut in [100u64, 200, 300, 400, 500] {
            write_root_file(&ops, retired, cut, cut, [0; 32], b"retired", MAX_KEPT_ROOTS).expect("retired root");
        }
        // Simulate a pre-tag legacy root and a corrupt root left behind by a prior build.
        let legacy = meaning_dir(&ops).join("root_00000000000000000250.zst");
        fs::write(&legacy, b"corrupt-legacy").expect("write legacy");
        let by = |who: Identity| -> Vec<u64> {
            list_roots(&ops).expect("list").into_iter()
                .filter(|(_, path)| matches!(read_header(path), Ok(header) if header.identity == who))
                .map(|(cut, _)| cut).collect()
        };
        assert_eq!(by(retired), vec![500, 400, 300]);

        // Once the active build durably writes its own root, every retired foreign and corrupt root
        // is pruned so dead builds never accumulate on disk.
        write_root_file(&ops, active, 600, 600, [1; 32], b"active", MAX_KEPT_ROOTS).expect("active root 600");
        assert!(by(retired).is_empty(), "retired roots must be pruned after active write");
        assert!(!legacy.exists(), "unreadable legacy root must be pruned after active write");
        assert_eq!(by(active), vec![600]);
        assert_eq!(list_roots(&ops).expect("list").len(), 1);

        // Own identity continues keeping up to MAX_KEPT_ROOTS newest cuts.
        for cut in [700u64, 800, 900] {
            write_root_file(&ops, active, cut, cut, [1; 32], b"active", MAX_KEPT_ROOTS).expect("active root");
        }
        assert_eq!(by(active), vec![900, 800, 700]);
        assert_eq!(list_roots(&ops).expect("list").len(), MAX_KEPT_ROOTS);
        fs::remove_dir_all(&ops).expect("cleanup");
    }

    #[test]
    fn a_root_named_before_identities_named_files_still_reads() {
        assert_eq!(parse_root_filename("root_00000000000000000042.zst"), Some(42));
        assert_eq!(parse_root_filename("root_0123456789abcdef_00000000000000000042.zst"), Some(42));
        assert_eq!(parse_root_filename("root_0123456789abcdeg_00000000000000000042.zst"), None);
        assert_eq!(parse_root_filename("root_0123_00000000000000000042.zst"), None);
        assert_eq!(parse_root_filename(".root_0123456789abcdef_00000000000000000042.1.zst.tmp"), None);
    }

    #[test]
    fn streaming_root_writer_matches_in_memory_write_and_rejects_tamper() {
        let ops = std::env::temp_dir().join(format!("sa-stream-root-{}", std::process::id()));
        let _ = fs::remove_dir_all(&ops);
        let mut one = SystemOne::new("stream-test").expect("fresh system one");
        one.set_evict_ended(true).expect("enable evict_ended");
        let id = Identity::of([42; 32], &one);
        let chain = [7; 32];
        let writer = RootWriter::spawn(ops.clone(), id, MAX_KEPT_ROOTS).expect("spawn writer");
        writer
            .flush_and_join(Some(RootSnapshot {
                cut: 123,
                view_cut: 123,
                chain,
                one: &one,
            }))
            .expect("streamed root write");

        let roots = list_roots(&ops).expect("list roots");
        assert_eq!(roots.len(), 1);
        let (cut, path) = &roots[0];
        assert_eq!(*cut, 123);
        let header = read_header(path).expect("read header");
        assert_eq!(header.identity, id);
        assert_eq!(header.cut, 123);
        assert_eq!(header.chain, chain);
        let payload = read_and_verify_payload(path, &header).expect("verify streamed payload");
        assert_eq!(
            payload,
            semantic_root::write(&one),
            "streamed Meaning root payload must match semantic_root::write byte-for-byte"
        );
        let mut fresh = SystemOne::new("stream-test").expect("fresh");
        fresh.set_evict_ended(true).expect("evict_ended");
        let restored = semantic_root::read(fresh, &payload).expect("restore streamed root");
        assert_eq!(semantic_root::write(&restored), payload);

        // Adversarial control: 1-byte tamper in compressed payload fails closed.
        let mut bytes = fs::read(path).expect("read root file");
        let last = bytes.len() - 1;
        bytes[last] ^= 0xff;
        fs::write(path, &bytes).expect("tamper root file");
        assert!(
            read_and_verify_payload(path, &header).is_err(),
            "tampered streamed Meaning root must fail closed"
        );
        // Same-cut try_submit + flush_and_join must use distinct .tmp nonces with zero ENOENT race.
        let writer2 = RootWriter::spawn(ops.clone(), id, MAX_KEPT_ROOTS).expect("spawn writer 2");
        assert!(writer2.try_submit(124, 124, chain, &one));
        writer2
            .flush_and_join(Some(RootSnapshot {
                cut: 124,
                view_cut: 124,
                chain,
                one: &one,
            }))
            .expect("same-cut try_submit + flush_and_join must never collide on .tmp");
        fs::remove_dir_all(&ops).expect("cleanup");
    }
}
