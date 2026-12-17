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
            self.pages.push(self.store.put(&self.bytes)?);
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
        if count == 0 || count > PAGE {
            return Err(io::Error::other("invalid attachment page length"));
        }
        let mut blob = self.store.reader(*digest, len)?;
        let bytes = self.page.get_mut();
        bytes.resize(count, 0);
        blob.read_exact(bytes)?;
        blob.finish()?;
        self.page.set_position(0);
        self.page.read(out)
    }
}
