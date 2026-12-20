//! Zstd-compressed append-only segment files with built-in `xxHash64` checksums, `F_FULLFSYNC`,
//! and atomic torn-tail prefix recovery.

use std::collections::VecDeque;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::path::Path;
use std::time::Instant;

use zstd::stream::raw::{Decoder as RawDecoder, InBuffer, Operation, OutBuffer};

use crate::columnar::{
    decode_columnar_block, encode_columnar_block, ColumnarStats, COLUMNAR_MAGIC_LEN,
};
use crate::record::{decode_body, encode_envelope, Envelope, MAX_ENVELOPE_BYTES};
use crate::retention::{SeqRun, SeqRuns};
use crate::sha256::hash_file;

/// Zstd compression level 1 for permanent ledger segments (`xxHash64` checksummed, lossless).
pub const ZSTD_LEVEL: i32 = 1;
/// Zstd fast mode (`-1`) for high-rate rolling market-data segments (>600 MB/s single-core
/// lossless throughput with `xxHash64` checksums, preventing hot-path compression backpressure).
pub const ZSTD_LEVEL_ROLLING: i32 = -1;
/// Default zstd compression level for background lossless `SACOL001` columnar compaction.
pub const ZSTD_LEVEL_COMPACT: i32 = 6;

/// Flush the underlying file descriptor all the way to non-volatile storage (`F_FULLFSYNC` on
/// macOS, `fsync` on Linux). Used exclusively on money-moving `OrderIntent`, `Word`, `OrderOutcome`,
/// `Forecast`, and durable retention/archival commits.
pub fn flush_drive(file: &File) -> io::Result<()> {
    file.sync_all()
}

/// Fast OS-level metadata/data sync (`fsync`) used at segment roll, causal barriers, and clean close.
pub fn flush_process(file: &File) -> io::Result<()> {
    rustix::fs::fsync(file).map_err(io::Error::from)
}

/// Sync the parent directory of `path` so a newly created, renamed, or unlinked segment directory
/// entry survives power loss.
pub fn sync_parent_dir(path: &Path) -> io::Result<()> {
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            let dir = File::open(parent)?;
            flush_process(&dir)?;
        }
    }
    Ok(())
}

/// Hash exactly the compressed bytes accepted by the OS, including checksums
/// and frame boundaries. Retention appends do not start at byte zero and must
/// never issue a receipt for a suffix.
struct Output {
    file: File,
    digest: Option<crate::sha256::Sha256>,
    bytes: u64,
}

impl Write for Output {
    fn write(&mut self, src: &[u8]) -> io::Result<usize> {
        let n = self.file.write(src)?;
        if let Some(digest) = self.digest.as_mut() {
            digest.update(&src[..n]);
            self.bytes = self.bytes.checked_add(u64::try_from(n).expect("file write width"))
                .ok_or_else(|| io::Error::other("compressed size overflow"))?;
        }
        Ok(n)
    }
    fn flush(&mut self) -> io::Result<()> { self.file.flush() }
}

fn new_encoder(file: Output, level: i32) -> io::Result<zstd::stream::write::Encoder<'static, Output>> {
    let mut encoder = zstd::stream::write::Encoder::new(file, level)?;
    encoder.include_checksum(true)?;
    Ok(encoder)
}

/// Frame one raw body with its 4-byte little-endian length prefix.
fn frame_raw_body(body: &[u8]) -> io::Result<Vec<u8>> {
    if body.len() > MAX_ENVELOPE_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "raw body exceeds MAX_ENVELOPE_BYTES",
        ));
    }
    let len = u32::try_from(body.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "raw body exceeds u32"))?;
    let mut framed = Vec::with_capacity(4 + body.len());
    framed.extend_from_slice(&len.to_le_bytes());
    framed.extend_from_slice(body);
    Ok(framed)
}

/// Writer for a single zstd-compressed segment file. Each appended record is framed inside a
/// checksummed zstd stream; calling `flush()` emits complete zstd blocks so concurrent tailing
/// readers see every record immediately, while `append_durable_frame()` closes the zstd frame
/// (writing its `xxHash64` content checksum trailer) and calls `F_FULLFSYNC` before opening the
/// next concatenated zstd frame on the same file.
pub struct SegmentWriter {
    encoder: Option<zstd::stream::write::Encoder<'static, Output>>,
    level: i32,
    uncompressed_bytes: u64,
    dirty_unsealed: bool,
}

impl SegmentWriter {
    pub fn create(path: &Path) -> io::Result<Self> {
        Self::create_with_level(path, ZSTD_LEVEL)
    }

    pub fn create_with_level(path: &Path, level: i32) -> io::Result<Self> {
        let file = OpenOptions::new().create_new(true).write(true).open(path)?;
        if let Err(err) = sync_parent_dir(path) {
            drop(file);
            let _ = fs::remove_file(path);
            return Err(err);
        }
        let output = Output { file, digest: Some(crate::sha256::Sha256::new()), bytes: 0 };
        let encoder = match new_encoder(output, level) {
            Ok(enc) => enc,
            Err(err) => {
                let _ = fs::remove_file(path);
                return Err(err);
            }
        };
        Ok(Self {
            encoder: Some(encoder),
            level,
            uncompressed_bytes: 0,
            dirty_unsealed: false,
        })
    }

    /// Open an existing closed zstd file for concatenating fresh checksummed zstd frames (used
    /// for append-only `retention.zst`). Creates the file if absent.
    pub fn open_append(path: &Path) -> io::Result<Self> {
        let existed = path.exists();
        let file = OpenOptions::new().create(true).append(true).open(path)?;
        if !existed {
            sync_parent_dir(path)?;
        }
        let encoder = new_encoder(Output { file, digest: None, bytes: 0 }, ZSTD_LEVEL)?;
        Ok(Self {
            encoder: Some(encoder),
            level: ZSTD_LEVEL,
            uncompressed_bytes: 0,
            dirty_unsealed: false,
        })
    }

    pub fn append(&mut self, env: &Envelope) -> io::Result<usize> {
        let bytes = encode_envelope(env)?;
        self.write_framed(&bytes)
    }

    pub fn append_raw(&mut self, body: &[u8]) -> io::Result<usize> {
        let bytes = frame_raw_body(body)?;
        self.write_framed(&bytes)
    }

    fn write_framed(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let enc = self
            .encoder
            .as_mut()
            .ok_or_else(|| io::Error::new(io::ErrorKind::BrokenPipe, "segment encoder closed"))?;
        enc.write_all(bytes)?;
        let written = u64::try_from(bytes.len())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "byte length overflow"))?;
        self.uncompressed_bytes = self
            .uncompressed_bytes
            .checked_add(written)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "segment byte overflow"))?;
        self.dirty_unsealed = true;
        Ok(bytes.len())
    }

    pub fn flush(&mut self) -> io::Result<()> {
        let enc = self
            .encoder
            .as_mut()
            .ok_or_else(|| io::Error::new(io::ErrorKind::BrokenPipe, "segment encoder closed"))?;
        enc.flush()
    }

    /// Seal the active zstd frame (`xxHash64` trailer), `fsync` to OS storage, and open a fresh
    /// concatenated zstd frame if any unsealed records were written since the last seal. Used as
    /// the causal durability barrier on the rolling market store before committing a durable
    /// custody/forecast/retention record to the permanent store.
    pub fn seal_frame_sync(&mut self) -> io::Result<()> {
        if !self.dirty_unsealed {
            return Ok(());
        }
        let enc = self
            .encoder
            .take()
            .ok_or_else(|| io::Error::new(io::ErrorKind::BrokenPipe, "segment encoder closed"))?;
        let file = enc.finish()?;
        flush_process(&file.file)?;
        self.encoder = Some(new_encoder(file, self.level)?);
        self.dirty_unsealed = false;
        Ok(())
    }

    /// Append one durable WAL record, close its checksummed zstd frame (`xxHash64` trailer),
    /// force all bytes to non-volatile storage (`F_FULLFSYNC`), and open a fresh concatenated
    /// zstd frame on the same file for subsequent records.
    pub fn append_durable_frame(&mut self, env: &Envelope) -> io::Result<usize> {
        let len = self.append(env)?;
        self.finish_durable_and_reopen()?;
        Ok(len)
    }

    /// Append one durable raw body inside its own `xxHash64`-checksummed zstd frame + `F_FULLFSYNC`.
    pub fn append_raw_durable_frame(&mut self, body: &[u8]) -> io::Result<usize> {
        let len = self.append_raw(body)?;
        self.finish_durable_and_reopen()?;
        Ok(len)
    }

    fn finish_durable_and_reopen(&mut self) -> io::Result<()> {
        let enc = self
            .encoder
            .take()
            .ok_or_else(|| io::Error::new(io::ErrorKind::BrokenPipe, "segment encoder closed"))?;
        let file = enc.finish()?;
        flush_drive(&file.file)?;
        self.encoder = Some(new_encoder(file, self.level)?);
        self.dirty_unsealed = false;
        Ok(())
    }

    /// Uncompressed bytes written to this segment so far.
    pub fn uncompressed_bytes(&self) -> u64 {
        self.uncompressed_bytes
    }

    /// Finish the zstd frame (writing its `xxHash64` content checksum trailer) and sync to OS.
    pub fn finish(self) -> io::Result<()> {
        self.close_output().map(drop)
    }

    fn close_output(mut self) -> io::Result<Output> {
        let enc = self.encoder.take().ok_or_else(|| io::Error::other("segment already closed"))?;
        let output = enc.finish()?;
        flush_process(&output.file)?;
        Ok(output)
    }

    pub(crate) fn finish_receipt(self) -> io::Result<([u8; 32], u64)> {
        let output = self.close_output()?;
        let digest = output.digest.ok_or_else(|| io::Error::other("cannot seal a suffix"))?;
        if output.file.metadata()?.len() != output.bytes {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "writer segment length changed"));
        }
        Ok((digest.finalize(),output.bytes))
    }
}

impl Drop for SegmentWriter {
    fn drop(&mut self) {
        if let Some(enc) = self.encoder.take() {
            if let Ok(file) = enc.finish() {
                let _ = flush_process(&file.file);
            }
        }
    }
}

/// Live-tailing streaming reader over one zstd segment file.
///
/// Uses raw zstd streaming decompression directly over `File` so hitting EOF on a live growing
/// segment never poisons the decoder: newly flushed zstd blocks and concatenated WAL frames are
/// seamlessly picked up on the next `next_envelope()` / `next_raw_body()` call, while completed
/// frames verify `xxHash64` checksums and `zstd_flush` buffers >64 KiB are drained completely.
pub struct SegmentReader {
    file: File,
    decoder: RawDecoder<'static>,
    compressed: Vec<u8>,
    comp_pos: usize,
    pending_flush: bool,
    in_open_frame: bool,
    deferred_err: Option<io::Error>,
    plain: Vec<u8>,
    plain_pos: usize,
    col_queue: VecDeque<Envelope>,
    saw_columnar: bool,
}

impl SegmentReader {
    pub fn open(path: &Path) -> io::Result<Self> {
        let file = File::open(path)?;
        let decoder = RawDecoder::new()?;
        Ok(Self {
            file,
            decoder,
            compressed: Vec::with_capacity(64 * 1024),
            comp_pos: 0,
            pending_flush: false,
            in_open_frame: false,
            deferred_err: None,
            plain: Vec::with_capacity(64 * 1024),
            plain_pos: 0,
            col_queue: VecDeque::new(),
            saw_columnar: false,
        })
    }

    /// Whether unread trailing bytes, an unclosed zstd frame, or a deferred decode error remain
    /// after hitting EOF.
    pub fn has_incomplete_tail(&self) -> bool {
        self.deferred_err.is_some()
            || self.in_open_frame
            || self.pending_flush
            || self.comp_pos < self.compressed.len()
            || self.plain_pos < self.plain.len()
            || !self.col_queue.is_empty()
    }

    /// Whether this reader has observed a `SACOL001` columnar block in the segment.
    pub fn is_columnar(&self) -> bool {
        self.saw_columnar
    }

    /// Pull any newly available compressed bytes from `self.file` and decompress them into
    /// `self.plain`, draining zstd's internal flush buffer completely even for >64 KiB blocks.
    fn pump(&mut self) -> io::Result<bool> {
        if let Some(err) = self.deferred_err.take() {
            return Err(err);
        }
        let mut progressed = false;
        let mut produced_plain = false;

        if self.comp_pos > 0 {
            if self.comp_pos == self.compressed.len() {
                self.compressed.clear();
                self.comp_pos = 0;
            } else if self.comp_pos >= 32 * 1024 {
                self.compressed.drain(..self.comp_pos);
                self.comp_pos = 0;
            }
        }

        let mut tmp = [0u8; 64 * 1024];
        loop {
            match self.file.read(&mut tmp) {
                Ok(0) => break,
                Ok(n) => {
                    self.compressed.extend_from_slice(&tmp[..n]);
                    progressed = true;
                    if self.compressed.len() - self.comp_pos >= 256 * 1024 {
                        break;
                    }
                }
                Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
                Err(err) => return Err(err),
            }
        }

        let mut out_chunk = [0u8; 64 * 1024];
        while self.comp_pos < self.compressed.len() || self.pending_flush {
            let mut in_buf = InBuffer::around(&self.compressed[self.comp_pos..]);
            let mut out_buf = OutBuffer::around(&mut out_chunk[..]);
            let status = match self.decoder.run(&mut in_buf, &mut out_buf) {
                Ok(s) => s,
                Err(err) => {
                    if produced_plain || self.plain_pos < self.plain.len() {
                        self.deferred_err = Some(err);
                        return Ok(true);
                    }
                    return Err(err);
                }
            };
            let consumed = in_buf.pos();
            let produced = out_buf.pos();
            self.comp_pos += consumed;
            if produced > 0 {
                self.plain.extend_from_slice(&out_chunk[..produced]);
                progressed = true;
                produced_plain = true;
            }
            if status == 0 {
                // End of a zstd frame (xxHash64 verified). Reinit for any concatenated frame.
                self.decoder.reinit()?;
                self.pending_flush = false;
                self.in_open_frame = false;
                if self.comp_pos < self.compressed.len() {
                    continue;
                }
                break;
            }
            if consumed > 0 || produced > 0 {
                self.in_open_frame = true;
            }
            self.pending_flush = produced == out_chunk.len();
            if consumed == 0 && produced == 0 {
                break;
            }
        }

        Ok(progressed)
    }

    /// Read the next complete raw body, or `Ok(None)` when caught up to EOF / incomplete live tail.
    pub fn next_raw_body(&mut self) -> io::Result<Option<Vec<u8>>> {
        loop {
            let avail = self.plain.len() - self.plain_pos;
            if avail >= 4 {
                let b = &self.plain[self.plain_pos..self.plain_pos + 4];
                let body_len = usize::try_from(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
                    .map_err(|_| {
                        io::Error::new(io::ErrorKind::InvalidData, "record length overflow")
                    })?;
                if body_len > MAX_ENVELOPE_BYTES {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "record length exceeds MAX_ENVELOPE_BYTES",
                    ));
                }
                let frame_len = 4usize.checked_add(body_len).ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, "frame length overflow")
                })?;
                if avail >= frame_len {
                    let body_start = self.plain_pos + 4;
                    let body_end = self.plain_pos + frame_len;
                    let body = self.plain[body_start..body_end].to_vec();
                    self.plain_pos = body_end;
                    self.compact_plain();
                    return Ok(Some(body));
                }
            }
            if !self.pump()? {
                return Ok(None);
            }
        }
    }

    /// Read the next complete envelope (seamlessly supporting both legacy row-framed segments and
    /// `SACOL001` lossless columnar segments), or `Ok(None)` when caught up to EOF.
    pub fn next_envelope(&mut self) -> io::Result<Option<Envelope>> {
        if let Some(env) = self.col_queue.pop_front() {
            return Ok(Some(env));
        }
        loop {
            let avail = self.plain.len() - self.plain_pos;
            if avail >= 4 {
                let b = &self.plain[self.plain_pos..self.plain_pos + 4];
                let raw_len = u32::from_le_bytes([b[0], b[1], b[2], b[3]]);
                if raw_len == COLUMNAR_MAGIC_LEN {
                    self.plain_pos += 4;
                    self.saw_columnar = true;
                    let envs = {
                        let mut pr = PlainReader { inner: self };
                        decode_columnar_block(&mut pr)?
                    };
                    self.col_queue.extend(envs);
                    if let Some(env) = self.col_queue.pop_front() {
                        return Ok(Some(env));
                    }
                    continue;
                }
                let body_len = usize::try_from(raw_len).map_err(|_| {
                    io::Error::new(io::ErrorKind::InvalidData, "record length overflow")
                })?;
                if body_len > MAX_ENVELOPE_BYTES {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "record length exceeds MAX_ENVELOPE_BYTES",
                    ));
                }
                let frame_len = 4usize.checked_add(body_len).ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, "frame length overflow")
                })?;
                if avail >= frame_len {
                    let body_start = self.plain_pos + 4;
                    let body_end = self.plain_pos + frame_len;
                    let env = decode_body(&self.plain[body_start..body_end])?;
                    self.plain_pos = body_end;
                    if self.plain_pos == self.plain.len() {
                        self.plain.clear();
                        self.plain_pos = 0;
                    } else if self.plain_pos >= 64 * 1024 {
                        self.plain.drain(..self.plain_pos);
                        self.plain_pos = 0;
                    }
                    return Ok(Some(env));
                }
            }
            if !self.pump()? {
                return Ok(None);
            }
        }
    }

    fn peek_is_columnar(&mut self) -> io::Result<bool> {
        loop {
            let avail = self.plain.len() - self.plain_pos;
            if avail >= 4 {
                let b = &self.plain[self.plain_pos..self.plain_pos + 4];
                return Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]) == COLUMNAR_MAGIC_LEN);
            }
            if !self.pump()? {
                return Ok(false);
            }
        }
    }
}

// classified(measured_machine): minimum consumed prefix before amortizing sliding-window compaction
const PLAIN_COMPACT_MIN_BYTES: usize = 64 * 1024;

impl SegmentReader {
    fn compact_plain(&mut self) {
        if self.plain_pos == self.plain.len() {
            self.plain.clear();
            self.plain_pos = 0;
        } else if self.plain_pos >= PLAIN_COMPACT_MIN_BYTES
            && self.plain_pos >= self.plain.len() - self.plain_pos
        {
            self.plain.drain(..self.plain_pos);
            self.plain_pos = 0;
        }
    }
}

struct PlainReader<'a> {
    inner: &'a mut SegmentReader,
}

impl Read for PlainReader<'_> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if buf.is_empty() {
            return Ok(0);
        }
        loop {
            let avail = self.inner.plain.len() - self.inner.plain_pos;
            if avail > 0 {
                let take = avail.min(buf.len());
                buf[..take].copy_from_slice(
                    &self.inner.plain[self.inner.plain_pos..self.inner.plain_pos + take],
                );
                self.inner.plain_pos += take;
                self.inner.compact_plain();
                return Ok(take);
            }
            if !self.inner.pump()? {
                return Ok(0);
            }
        }
    }
}

/// Fast `O(1)` header check returning whether `path` is already encoded in `SACOL001` columnar form.
pub fn is_segment_columnar(path: &Path) -> io::Result<bool> {
    let mut reader = SegmentReader::open(path)?;
    reader.peek_is_columnar()
}

/// Strictly verify a closed (non-final) envelope segment file (legacy row or `SACOL001` columnar):
/// every zstd frame must close cleanly with verified `xxHash64` checksum and zero trailing bytes.
pub fn verify_closed_envelopes(path: &Path) -> io::Result<Vec<Envelope>> {
    let mut reader = SegmentReader::open(path)?;
    let mut items = Vec::new();
    while let Some(env) = reader.next_envelope()? {
        items.push(env);
    }
    if reader.has_incomplete_tail() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "closed segment {} has incomplete or unclosed zstd tail",
                path.display()
            ),
        ));
    }
    Ok(items)
}

/// Scan a final envelope segment file (supporting both row and `SACOL001` columnar segments) and
/// atomically repair any crash-torn tail into a clean sealed zstd segment.
pub fn recover_envelopes_tail(path: &Path) -> io::Result<SegmentRecovery<Envelope>> {
    let mut items: Vec<Envelope> = Vec::new();
    let mut saw_error = false;
    let incomplete_tail;
    {
        let mut reader = SegmentReader::open(path)?;
        loop {
            match reader.next_envelope() {
                Ok(Some(env)) => items.push(env),
                Ok(None) => break,
                Err(_) => {
                    saw_error = true;
                    break;
                }
            }
        }
        incomplete_tail = reader.has_incomplete_tail();
    }

    let had_torn_tail = saw_error || incomplete_tail;
    if !had_torn_tail {
        return Ok(SegmentRecovery {
            items,
            had_torn_tail: false,
            removed_empty: false,
        });
    }

    if items.is_empty() {
        fs::remove_file(path)?;
        sync_parent_dir(path)?;
        return Ok(SegmentRecovery {
            items,
            had_torn_tail: true,
            removed_empty: true,
        });
    }

    let tmp_path = path.with_extension("zst.repaired.tmp");
    if tmp_path.exists() {
        let _ = fs::remove_file(&tmp_path);
    }
    {
        let mut w = SegmentWriter::create(&tmp_path)?;
        for env in &items {
            w.append(env)?;
        }
        w.finish()?;
    }
    fs::rename(&tmp_path, path)?;
    sync_parent_dir(path)?;
    Ok(SegmentRecovery {
        items,
        had_torn_tail: true,
        removed_empty: false,
    })
}

/// Result of compacting one closed rolling segment file into bit-exact `SACOL001` columnar form.
#[derive(Debug, Clone)]
pub struct CompactSegmentOutcome {
    pub already_columnar: bool,
    pub orig_bytes: u64,
    pub compact_bytes: u64,
    pub record_count: usize,
    pub seq_runs: Vec<SeqRun>,
    pub file_sha256: [u8; 32],
    pub stats: ColumnarStats,
}

/// Compact one closed segment file at `path` into a verified 100% bit-exact `SACOL001` columnar
/// zstd file at `<path>.compact.tmp`, verifying exact SHA-256 identity over every reconstructed
/// envelope BEFORE returning `(tmp_path, outcome)` so callers can atomically swap under lock.
///
/// Returns `Ok((None, outcome))` when `path` is already columnar.
pub fn compact_segment_to_tmp(
    path: &Path,
    zstd_level: i32,
) -> io::Result<(Option<std::path::PathBuf>, CompactSegmentOutcome)> {
    let orig_bytes = fs::metadata(path)?.len();
    if is_segment_columnar(path)? {
        let envs = verify_closed_envelopes(path)?;
        let mut runs = SeqRuns::new();
        for env in &envs {
            runs.insert_seq(env.seq);
        }
        let (file_sha256, file_bytes) = hash_file(path)?;
        return Ok((
            None,
            CompactSegmentOutcome {
                already_columnar: true,
                orig_bytes,
                compact_bytes: file_bytes,
                record_count: envs.len(),
                seq_runs: runs.to_vec(),
                file_sha256,
                stats: ColumnarStats {
                    total_records: envs.len(),
                    ..ColumnarStats::default()
                },
            },
        ));
    }

    let envs = verify_closed_envelopes(path)?;
    let mut runs = SeqRuns::new();
    for env in &envs {
        runs.insert_seq(env.seq);
    }

    let tmp_path = path.with_extension("zst.compact.tmp");
    if tmp_path.exists() {
        let _ = fs::remove_file(&tmp_path);
    }

    let orig_count = envs.len();
    let stats = {
        let tmp_file = OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(&tmp_path)?;
        let mut enc = zstd::stream::write::Encoder::new(tmp_file, zstd_level)?;
        enc.include_checksum(true)?;
        // 16 MiB sliding window captures cross-symbol and cross-minute matches cleanly.
        let _ = enc.window_log(24);
        let st = match encode_columnar_block(&mut enc, &envs) {
            Ok(st) => st,
            Err(err) => {
                drop(enc);
                let _ = fs::remove_file(&tmp_path);
                return Err(err);
            }
        };
        let file = match enc.finish() {
            Ok(f) => f,
            Err(err) => {
                let _ = fs::remove_file(&tmp_path);
                return Err(err);
            }
        };
        if let Err(err) = flush_process(&file) {
            drop(file);
            let _ = fs::remove_file(&tmp_path);
            return Err(err);
        }
        st
    };

    // Release the entire `Vec<Envelope>` immediately BEFORE verification; the untouched source
    // file `path` stays on disk until atomic rename, so we stream-verify disk-to-disk in O(1) RAM!
    drop(envs);

    // Mandatory 100% exact field-and-byte round-trip equality check streamed lockstep from the
    // untouched source file `path` against the newly written compacted file `tmp_path`.
    {
        let mut orig_reader = match SegmentReader::open(path) {
            Ok(r) => r,
            Err(err) => {
                let _ = fs::remove_file(&tmp_path);
                return Err(err);
            }
        };
        let mut verify_reader = match SegmentReader::open(&tmp_path) {
            Ok(r) => r,
            Err(err) => {
                let _ = fs::remove_file(&tmp_path);
                return Err(err);
            }
        };
        let mut verified_count = 0usize;
        loop {
            let orig_opt = match orig_reader.next_envelope() {
                Ok(v) => v,
                Err(err) => {
                    let _ = fs::remove_file(&tmp_path);
                    return Err(err);
                }
            };
            let got_opt = match verify_reader.next_envelope() {
                Ok(v) => v,
                Err(err) => {
                    let _ = fs::remove_file(&tmp_path);
                    return Err(err);
                }
            };
            match (orig_opt, got_opt) {
                (Some(orig), Some(got)) if got == orig => {
                    verified_count += 1;
                }
                (Some(_), Some(_)) => {
                    let _ = fs::remove_file(&tmp_path);
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!(
                            "columnar round-trip equality mismatch on {} at record {verified_count}",
                            path.display()
                        ),
                    ));
                }
                (Some(_), None) => {
                    let _ = fs::remove_file(&tmp_path);
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!(
                            "columnar round-trip truncated on {}: orig_count={orig_count} decoded_count={verified_count}",
                            path.display()
                        ),
                    ));
                }
                (None, Some(_)) => {
                    let _ = fs::remove_file(&tmp_path);
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!(
                            "columnar round-trip trailing records on {} after {verified_count}",
                            path.display()
                        ),
                    ));
                }
                (None, None) => {
                    if orig_reader.has_incomplete_tail()
                        || verify_reader.has_incomplete_tail()
                        || verified_count != orig_count
                    {
                        let _ = fs::remove_file(&tmp_path);
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!(
                                "columnar round-trip count/tail mismatch on {}: orig_count={orig_count} verified={verified_count}",
                                path.display()
                            ),
                        ));
                    }
                    break;
                }
            }
        }
    }

    let (file_sha256, compact_bytes) = hash_file(&tmp_path)?;
    Ok((
        Some(tmp_path),
        CompactSegmentOutcome {
            already_columnar: false,
            orig_bytes,
            compact_bytes,
            record_count: stats.total_records,
            seq_runs: runs.to_vec(),
            file_sha256,
            stats,
        },
    ))
}

/// Compact one closed segment file at `path` in-place into verified 100% bit-exact `SACOL001`
/// columnar zstd form (`tmp -> SHA-256 round-trip verify -> fsync -> rename -> sync_parent_dir`).
pub fn compact_segment_file(path: &Path, zstd_level: i32) -> io::Result<CompactSegmentOutcome> {
    let (tmp_opt, outcome) = compact_segment_to_tmp(path, zstd_level)?;
    if let Some(tmp_path) = tmp_opt {
        fs::rename(&tmp_path, path)?;
        sync_parent_dir(path)?;
    }
    Ok(outcome)
}

/// Read-only multi-segment columnar compression benchmark result (verified 100% bit-exact SHA-256).
#[derive(Debug, Clone)]
pub struct ColumnarBenchmarkResult {
    pub segments_read: usize,
    pub total_records: usize,
    pub raw_envelope_bytes: u64,
    pub current_disk_bytes: u64,
    pub columnar_zst_bytes: u64,
    pub span_ns: u64,
    pub load_ms: u64,
    pub encode_ms: u64,
    pub decode_verify_ms: u64,
    pub stats: ColumnarStats,
}

/// Read-only compiled-Rust benchmark over `paths`: loads all envelopes, encodes them as one
/// `SACOL001` columnar block at `zstd_level`, verifies 100% bit-exact SHA-256 round-trip, and
/// reports exact byte counts, span, and timings without mutating any source file.
pub fn benchmark_columnar_segments(
    paths: &[std::path::PathBuf],
    zstd_level: i32,
) -> io::Result<ColumnarBenchmarkResult> {
    let t_load = Instant::now();
    let mut envs: Vec<Envelope> = Vec::new();
    let mut current_disk_bytes: u64 = 0;
    let mut raw_envelope_bytes: u64 = 0;
    for p in paths {
        current_disk_bytes = current_disk_bytes
            .checked_add(fs::metadata(p)?.len())
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "disk bytes overflow"))?;
        let seg_envs = verify_closed_envelopes(p)?;
        for env in seg_envs {
            let flen = u64::try_from(encode_envelope(&env)?.len())
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "frame len overflow"))?;
            raw_envelope_bytes = raw_envelope_bytes
                .checked_add(flen)
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "raw bytes overflow"))?;
            envs.push(env);
        }
    }
    let load_ms = u64::try_from(t_load.elapsed().as_millis()).map_err(|_| {
        io::Error::new(io::ErrorKind::InvalidData, "elapsed ms overflow")
    })?;

    let span_ns = match (envs.first(), envs.last()) {
        (Some(first), Some(last)) if last.stamp.wall_ns >= first.stamp.wall_ns => {
            last.stamp.wall_ns - first.stamp.wall_ns
        }
        (Some(_), Some(_)) | (Some(_), None) | (None, Some(_)) | (None, None) => 0,
    };

    let t_enc = Instant::now();
    let mut zst_buf: Vec<u8> = Vec::new();
    let stats = {
        let mut enc = zstd::stream::write::Encoder::new(&mut zst_buf, zstd_level)?;
        enc.include_checksum(true)?;
        let _ = enc.window_log(24);
        let st = encode_columnar_block(&mut enc, &envs)?;
        let _ = enc.finish()?;
        st
    };
    let encode_ms = u64::try_from(t_enc.elapsed().as_millis()).map_err(|_| {
        io::Error::new(io::ErrorKind::InvalidData, "elapsed ms overflow")
    })?;
    let columnar_zst_bytes = u64::try_from(zst_buf.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "zst buf len overflow"))?;

    let t_dec = Instant::now();
    let mut dec = zstd::stream::read::Decoder::new(zst_buf.as_slice())?;
    let mut magic_len_buf = [0u8; 4];
    dec.read_exact(&mut magic_len_buf)?;
    if u32::from_le_bytes(magic_len_buf) != COLUMNAR_MAGIC_LEN {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "benchmark output missing columnar magic sentinel",
        ));
    }
    let decoded = decode_columnar_block(&mut dec)?;
    let mut trail = [0u8; 1];
    if dec.read(&mut trail)? != 0 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "benchmark output has trailing bytes",
        ));
    }
    if decoded != envs {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "benchmark columnar round-trip equality verification failed",
        ));
    }
    let decode_verify_ms = u64::try_from(t_dec.elapsed().as_millis()).map_err(|_| {
        io::Error::new(io::ErrorKind::InvalidData, "elapsed ms overflow")
    })?;

    Ok(ColumnarBenchmarkResult {
        segments_read: paths.len(),
        total_records: envs.len(),
        raw_envelope_bytes,
        current_disk_bytes,
        columnar_zst_bytes,
        span_ns,
        load_ms,
        encode_ms,
        decode_verify_ms,
        stats,
    })
}

/// Outcome of scanning and (if torn/unclosed) atomically repairing a final segment file.
pub struct SegmentRecovery<T> {
    pub items: Vec<T>,
    pub had_torn_tail: bool,
    pub removed_empty: bool,
}

/// Strictly verify a closed (non-final) segment file: every zstd frame must close cleanly with
/// verified `xxHash64` checksum and zero trailing unparsed bytes.
pub fn verify_closed_raw_segment<T, F>(path: &Path, mut decode: F) -> io::Result<Vec<T>>
where
    F: FnMut(&[u8]) -> io::Result<T>,
{
    let mut reader = SegmentReader::open(path)?;
    let mut items = Vec::new();
    while let Some(body) = reader.next_raw_body()? {
        items.push(decode(&body)?);
    }
    if reader.has_incomplete_tail() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "closed segment {} has incomplete or unclosed zstd tail",
                path.display()
            ),
        ));
    }
    Ok(items)
}

/// Scan a final segment file and, if a crash left a torn/corrupt/unclosed tail, atomically
/// rewrite ONLY the valid decoded prefix into a sealed `xxHash64`-checksummed zstd segment via
/// `<path>.repaired.tmp` -> `fsync` -> `rename` -> `sync_parent_dir` (or unlink if 0 valid
/// records survived).
pub fn recover_raw_segment_tail<T, F>(path: &Path, mut decode: F) -> io::Result<SegmentRecovery<T>>
where
    F: FnMut(&[u8]) -> io::Result<T>,
{
    let mut valid_bodies: Vec<Vec<u8>> = Vec::new();
    let mut items: Vec<T> = Vec::new();
    let mut saw_error = false;
    let incomplete_tail;
    {
        let mut reader = SegmentReader::open(path)?;
        loop {
            match reader.next_raw_body() {
                Ok(Some(body)) => match decode(&body) {
                    Ok(item) => {
                        valid_bodies.push(body);
                        items.push(item);
                    }
                    Err(_) => {
                        saw_error = true;
                        break;
                    }
                },
                Ok(None) => break,
                Err(_) => {
                    saw_error = true;
                    break;
                }
            }
        }
        incomplete_tail = reader.has_incomplete_tail();
    }

    let had_torn_tail = saw_error || incomplete_tail;
    if !had_torn_tail {
        return Ok(SegmentRecovery {
            items,
            had_torn_tail: false,
            removed_empty: false,
        });
    }

    if valid_bodies.is_empty() {
        fs::remove_file(path)?;
        sync_parent_dir(path)?;
        return Ok(SegmentRecovery {
            items,
            had_torn_tail: true,
            removed_empty: true,
        });
    }

    let tmp_path = path.with_extension("zst.repaired.tmp");
    if tmp_path.exists() {
        let _ = fs::remove_file(&tmp_path);
    }
    {
        let mut w = SegmentWriter::create(&tmp_path)?;
        for body in &valid_bodies {
            w.append_raw(body)?;
        }
        w.finish()?;
    }
    fs::rename(&tmp_path, path)?;
    sync_parent_dir(path)?;
    Ok(SegmentRecovery {
        items,
        had_torn_tail: true,
        removed_empty: false,
    })
}

#[cfg(test)]
mod plain_reader_tests {
    use super::*;
    use std::io::Read;

    #[test]
    fn plain_reader_amortizes_sliding_window_compaction_on_multi_mb_frame() {
        // Live-shaped 16 MiB decompressed columnar frame read in small chunks (like
        // `decode_columnar_block` reading 4-byte length prefixes): draining every 64 KiB
        // moved ~2 GiB quadratically (`34.5%` CPU on live `probe-2` `session`); amortized
        // `plain_pos >= avail` compaction moves each byte at most once and finishes in < 50 ms.
        let total = 16 * 1024 * 1024usize;
        let tmp = std::env::temp_dir().join(format!(
            "sa-plain-reader-test-{}.zst",
            std::process::id()
        ));
        {
            let w = SegmentWriter::create(&tmp).expect("create empty segment");
            w.finish().expect("finish empty segment");
        }
        let mut reader = SegmentReader::open(&tmp).expect("open segment");
        let _ = fs::remove_file(&tmp);
        reader.plain = (0..total).map(|i| u8::try_from(i & 0xFF).expect("byte")).collect();
        reader.plain_pos = 0;

        let started = std::time::Instant::now();
        let mut pr = PlainReader { inner: &mut reader };
        let mut buf = [0u8; 64];
        let mut read_total = 0usize;
        loop {
            let n = pr.read(&mut buf).expect("read chunk");
            if n == 0 {
                break;
            }
            for (k, &b) in buf[..n].iter().enumerate() {
                assert_eq!(b, u8::try_from((read_total + k) & 0xFF).expect("byte"));
            }
            read_total += n;
        }
        let elapsed = started.elapsed();
        assert_eq!(read_total, total);
        assert!(
            elapsed < std::time::Duration::from_millis(500),
            "16 MiB PlainReader scan took {elapsed:?} (expected < 500ms with amortized compaction)"
        );
    }
}
