//! Zstd-compressed append-only segment files with built-in `xxHash64` checksums, `F_FULLFSYNC`,
//! and atomic torn-tail prefix recovery.

use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::path::Path;

use zstd::stream::raw::{Decoder as RawDecoder, InBuffer, Operation, OutBuffer};

use crate::record::{decode_body, encode_envelope, Envelope, MAX_ENVELOPE_BYTES};

/// Zstd compression level 1 for permanent ledger segments (`xxHash64` checksummed, lossless).
pub const ZSTD_LEVEL: i32 = 1;
/// Zstd fast mode (`-1`) for high-rate rolling market-data segments (>600 MB/s single-core
/// lossless throughput with `xxHash64` checksums, preventing hot-path compression backpressure).
pub const ZSTD_LEVEL_ROLLING: i32 = -1;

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

fn new_encoder(file: File, level: i32) -> io::Result<zstd::stream::write::Encoder<'static, File>> {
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
    encoder: Option<zstd::stream::write::Encoder<'static, File>>,
    level: i32,
    uncompressed_bytes: u64,
    dirty_unsealed: bool,
}

impl SegmentWriter {
    pub fn create(path: &Path) -> io::Result<Self> {
        Self::create_with_level(path, ZSTD_LEVEL)
    }

    pub fn create_with_level(path: &Path, level: i32) -> io::Result<Self> {
        let file = OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(path)?;
        if let Err(err) = sync_parent_dir(path) {
            drop(file);
            let _ = fs::remove_file(path);
            return Err(err);
        }
        let encoder = match new_encoder(file, level) {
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
        let file = OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)?;
        if !existed {
            sync_parent_dir(path)?;
        }
        let encoder = new_encoder(file, ZSTD_LEVEL)?;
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
        flush_process(&file)?;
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
        flush_drive(&file)?;
        self.encoder = Some(new_encoder(file, self.level)?);
        self.dirty_unsealed = false;
        Ok(())
    }

    /// Uncompressed bytes written to this segment so far.
    pub fn uncompressed_bytes(&self) -> u64 {
        self.uncompressed_bytes
    }

    /// Finish the zstd frame (writing its `xxHash64` content checksum trailer) and sync to OS.
    pub fn finish(mut self) -> io::Result<()> {
        if let Some(enc) = self.encoder.take() {
            let file = enc.finish()?;
            flush_process(&file)?;
            self.dirty_unsealed = false;
        }
        Ok(())
    }
}

impl Drop for SegmentWriter {
    fn drop(&mut self) {
        if let Some(enc) = self.encoder.take() {
            if let Ok(file) = enc.finish() {
                let _ = flush_process(&file);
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
                    if self.plain_pos == self.plain.len() {
                        self.plain.clear();
                        self.plain_pos = 0;
                    } else if self.plain_pos >= 64 * 1024 {
                        self.plain.drain(..self.plain_pos);
                        self.plain_pos = 0;
                    }
                    return Ok(Some(body));
                }
            }
            if !self.pump()? {
                return Ok(None);
            }
        }
    }

    /// Read the next complete envelope, or `Ok(None)` when caught up to EOF / incomplete live tail.
    pub fn next_envelope(&mut self) -> io::Result<Option<Envelope>> {
        match self.next_raw_body()? {
            Some(body) => Ok(Some(decode_body(&body)?)),
            None => Ok(None),
        }
    }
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
pub fn recover_raw_segment_tail<T, F>(
    path: &Path,
    mut decode: F,
) -> io::Result<SegmentRecovery<T>>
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
