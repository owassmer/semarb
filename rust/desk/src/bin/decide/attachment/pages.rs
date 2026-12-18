//! Immutable payload pages in the tape's own private attachment namespace.
//! Prediction can exceed addressable scratch space, so a writer or reader
//! holds only one page in addition to the state it is saving or restoring.
use std::{
    io::{self, Cursor, Read, Write},
    sync::mpsc::SyncSender,
};
use tape::blob::BlobStore;

pub(super) type Digest = [u8; 32];

// classified(measured_machine): serialization buffer, independent of the size of the economic population
const PAGE: usize = 64 * 1024 * 1024;
// classified(measured_machine): fast zstd level-1 page compression (~500 MB/s, 4-8x reduction on prediction checkpoints)
const ZSTD_LEVEL: i32 = 1;

pub(super) fn compress_page(raw: &[u8]) -> io::Result<Vec<u8>> {
    zstd::bulk::compress(raw, ZSTD_LEVEL).map_err(io::Error::other)
}

fn decompress_page(compressed: &[u8]) -> io::Result<Vec<u8>> {
    let raw = zstd::stream::decode_all(compressed).map_err(io::Error::other)?;
    if raw.is_empty() || raw.len() > PAGE {
        return Err(io::Error::other("invalid decompressed attachment page length"));
    }
    Ok(raw)
}

#[cfg(test)]
pub(super) struct Writer<'a> {
    store: &'a BlobStore,
    pages: Vec<Digest>,
    bytes: Vec<u8>,
}

#[cfg(test)]
impl<'a> Writer<'a> {
    pub(super) fn new(store: &'a BlobStore) -> Self {
        Self { store, pages: Vec::new(), bytes: Vec::with_capacity(PAGE) }
    }

    pub(super) fn finish(mut self) -> io::Result<Vec<Digest>> {
        self.flush()?;
        Ok(self.pages)
    }
}

#[cfg(test)]
impl Write for Writer<'_> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if self.bytes.len() == PAGE {
            self.flush()?;
        }
        let n = bytes.len().min(PAGE - self.bytes.len());
        self.bytes.extend_from_slice(&bytes[..n]);
        Ok(n)
    }

    fn flush(&mut self) -> io::Result<()> {
        if !self.bytes.is_empty() {
            let compressed = compress_page(&self.bytes)?;
            self.pages.push(self.store.put(&compressed)?);
            self.bytes.clear();
        }
        Ok(())
    }
}

/// Streams exact `PAGE`-sized raw buffers to an off-thread blob persister so
/// the fold loop never blocks on SHA-256 hashing or `fsync` while keeping peak
/// extra memory strictly bounded to a handful of pages (never deep-cloning).
pub(super) struct ChannelWriter<'a, T, F>
where
    F: Fn(Vec<u8>) -> T,
{
    tx: &'a SyncSender<T>,
    wrap: F,
    bytes: Vec<u8>,
}

impl<'a, T, F> ChannelWriter<'a, T, F>
where
    F: Fn(Vec<u8>) -> T,
{
    pub(super) fn new(tx: &'a SyncSender<T>, wrap: F) -> Self {
        Self { tx, wrap, bytes: Vec::with_capacity(PAGE) }
    }

    fn send_full(&mut self) -> io::Result<()> {
        if self.bytes.is_empty() {
            return Ok(());
        }
        let page = std::mem::replace(&mut self.bytes, Vec::with_capacity(PAGE));
        self.tx
            .send((self.wrap)(page))
            .map_err(|_| io::Error::new(io::ErrorKind::BrokenPipe, "checkpoint writer stopped"))
    }

    pub(super) fn finish(mut self) -> io::Result<()> {
        if !self.bytes.is_empty() {
            let page = std::mem::take(&mut self.bytes);
            self.tx
                .send((self.wrap)(page))
                .map_err(|_| io::Error::new(io::ErrorKind::BrokenPipe, "checkpoint writer stopped"))?;
        }
        Ok(())
    }
}

impl<T, F> Write for ChannelWriter<'_, T, F>
where
    F: Fn(Vec<u8>) -> T,
{
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if self.bytes.len() == PAGE {
            self.send_full()?;
        }
        let n = bytes.len().min(PAGE - self.bytes.len());
        self.bytes.extend_from_slice(&bytes[..n]);
        Ok(n)
    }

    fn flush(&mut self) -> io::Result<()> {
        // Only emit on exact `PAGE` boundaries (and `finish`) so chunk boundaries
        // remain byte-identical to `Writer` regardless of inner `Write::flush` calls.
        Ok(())
    }
}

pub(super) struct Reader<'a> {
    store: &'a BlobStore,
    pages: std::slice::Iter<'a, Digest>,
    page: Cursor<Vec<u8>>,
}

impl<'a> Reader<'a> {
    pub(super) fn new(store: &'a BlobStore, pages: &'a [Digest]) -> Self {
        Self { store, pages: pages.iter(), page: Cursor::default() }
    }
}

impl Read for Reader<'_> {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        if out.is_empty() {
            return Ok(0);
        }
        let n = self.page.read(out)?;
        if n != 0 {
            return Ok(n);
        }
        let Some(digest) = self.pages.next() else { return Ok(0) };
        let len = self.store.path_for(digest).metadata()?.len();
        let count = usize::try_from(len).map_err(io::Error::other)?;
        if count == 0 {
            return Err(io::Error::other("empty attachment page"));
        }
        let mut blob = self.store.reader(*digest, len)?;
        let mut compressed = vec![0u8; count];
        blob.read_exact(&mut compressed)?;
        blob.finish()?;
        let raw = decompress_page(&compressed)?;
        *self.page.get_mut() = raw;
        self.page.set_position(0);
        self.page.read(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zstd_compressed_attachment_pages_roundtrip_and_reject_tampering() {
        let dir = std::env::temp_dir().join(format!(
            "semarb-attach-zstd-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let store = BlobStore::new(dir.clone());
        let mut payload = Vec::new();
        for i in 0..4_000u32 {
            payload.extend_from_slice(&i.to_le_bytes());
            payload.extend_from_slice(b"semarb/decision-attachment/zstd-control-payload");
        }
        let mut writer = Writer::new(&store);
        writer.write_all(&payload).unwrap();
        let pages = writer.finish().unwrap();
        assert_eq!(pages.len(), 1);
        let on_disk = std::fs::metadata(store.path_for(&pages[0])).unwrap().len();
        assert!(
            on_disk * 4 < u64::try_from(payload.len()).unwrap(),
            "zstd level-1 page must compress repetitive checkpoint bytes >4x (disk={on_disk}, raw={})",
            payload.len()
        );
        let mut restored = Vec::new();
        Reader::new(&store, &pages).read_to_end(&mut restored).unwrap();
        assert_eq!(restored, payload);

        // Adversarial control: corrupting a stored compressed page must fail closed.
        let mut raw_blob = std::fs::read(store.path_for(&pages[0])).unwrap();
        raw_blob[0] ^= 0xff;
        std::fs::write(store.path_for(&pages[0]), raw_blob).unwrap();
        let mut broken = Vec::new();
        assert!(Reader::new(&store, &pages).read_to_end(&mut broken).is_err());
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
