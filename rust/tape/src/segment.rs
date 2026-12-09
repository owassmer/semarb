//! Zstd-compressed append-only segment files with built-in `xxHash64` checksums and `F_FULLFSYNC`.

use std::fs::{File, OpenOptions};
use std::io::{self, Read, Write};
use std::path::Path;

use zstd::stream::raw::{Decoder as RawDecoder, InBuffer, Operation, OutBuffer};

use crate::record::{decode_body, encode_envelope, Envelope};

/// Zstd compression level 3: >900 MB/s throughput, strong ratio on market JSON/protobuf streams.
const ZSTD_LEVEL: i32 = 3;

/// Flush the underlying file descriptor all the way to non-volatile storage (`F_FULLFSYNC` on
/// macOS, `fsync` on Linux). Used exclusively on money-moving `OrderIntent` and `Word` commits.
pub fn flush_drive(file: &File) -> io::Result<()> {
    file.sync_all()
}

/// Fast OS-level metadata/data sync (`fdatasync` / `fsync`) used at segment roll and clean close.
pub fn flush_process(file: &File) -> io::Result<()> {
    rustix::fs::fsync(file).map_err(io::Error::from)
}

/// Writer for a single zstd-compressed segment file. Each appended record is framed inside a
/// checksummed zstd stream; calling `flush()` emits complete zstd blocks so concurrent tailing
/// readers see every record immediately.
pub struct SegmentWriter {
    encoder: zstd::stream::write::Encoder<'static, File>,
    uncompressed_bytes: u64,
}

impl SegmentWriter {
    pub fn create(path: &Path) -> io::Result<Self> {
        let file = OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(path)?;
        let mut encoder = zstd::stream::write::Encoder::new(file, ZSTD_LEVEL)?;
        encoder.include_checksum(true)?;
        Ok(Self {
            encoder,
            uncompressed_bytes: 0,
        })
    }

    pub fn append(&mut self, env: &Envelope) -> io::Result<usize> {
        let bytes = encode_envelope(env)?;
        self.encoder.write_all(&bytes)?;
        let written = u64::try_from(bytes.len())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "byte length overflow"))?;
        self.uncompressed_bytes = self
            .uncompressed_bytes
            .checked_add(written)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "segment byte overflow"))?;
        Ok(bytes.len())
    }

    pub fn flush(&mut self) -> io::Result<()> {
        self.encoder.flush()
    }

    /// Flush zstd block buffers and force bytes to non-volatile media (`F_FULLFSYNC`).
    pub fn flush_drive(&mut self) -> io::Result<()> {
        self.encoder.flush()?;
        flush_drive(self.encoder.get_ref())
    }

    /// Uncompressed bytes written to this segment so far.
    pub fn uncompressed_bytes(&self) -> u64 {
        self.uncompressed_bytes
    }

    /// Finish the zstd frame (writing its `xxHash64` content checksum trailer) and sync to OS.
    pub fn finish(self) -> io::Result<()> {
        let file = self.encoder.finish()?;
        flush_process(&file)
    }
}

/// Live-tailing streaming reader over one zstd segment file.
///
/// Uses raw zstd streaming decompression directly over `File` so hitting EOF on a live growing
/// segment never poisons the decoder: newly flushed zstd blocks are seamlessly picked up on the
/// next `next_envelope()` call, while completed frames still verify `xxHash64` checksums.
pub struct SegmentReader {
    file: File,
    decoder: RawDecoder<'static>,
    compressed: Vec<u8>,
    comp_pos: usize,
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
            plain: Vec::with_capacity(64 * 1024),
            plain_pos: 0,
        })
    }

    /// Pull any newly available compressed bytes from `self.file` and decompress them into
    /// `self.plain`.
    fn pump(&mut self) -> io::Result<bool> {
        let mut progressed = false;

        // Compact consumed prefix of compressed buffer if needed.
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

        // Decompress all available complete zstd blocks.
        let mut out_chunk = [0u8; 64 * 1024];
        while self.comp_pos < self.compressed.len() {
            let mut in_buf = InBuffer::around(&self.compressed[self.comp_pos..]);
            let mut out_buf = OutBuffer::around(&mut out_chunk[..]);
            let status = self.decoder.run(&mut in_buf, &mut out_buf)?;
            let consumed = in_buf.pos();
            let produced = out_buf.pos();
            self.comp_pos += consumed;
            if produced > 0 {
                self.plain.extend_from_slice(&out_chunk[..produced]);
                progressed = true;
            }
            if status == 0 && self.comp_pos < self.compressed.len() {
                // End of one zstd frame with more concatenated frames following.
                self.decoder.reinit()?;
                continue;
            }
            if consumed == 0 && produced == 0 {
                break;
            }
        }

        Ok(progressed)
    }

    /// Read the next complete envelope, or `Ok(None)` when caught up to EOF / incomplete live tail.
    pub fn next_envelope(&mut self) -> io::Result<Option<Envelope>> {
        loop {
            let avail = self.plain.len() - self.plain_pos;
            if avail >= 4 {
                let b = &self.plain[self.plain_pos..self.plain_pos + 4];
                let body_len = usize::try_from(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
                    .map_err(|_| {
                        io::Error::new(io::ErrorKind::InvalidData, "record length overflow")
                    })?;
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
}
