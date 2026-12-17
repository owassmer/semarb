//! Immutable payload pages in the tape's own private attachment namespace.
//! Prediction can exceed addressable scratch space, so a writer or reader
//! holds only one page in addition to the state it is saving or restoring.
use std::io::{self, Cursor, Read, Write};
use tape::blob::BlobStore;

pub(super) type Digest = [u8; 32];

// classified(measured_machine): serialization buffer, independent of the size of the economic population
const PAGE: usize = 64 * 1024 * 1024;

pub(super) struct Writer<'a> {
    store: &'a BlobStore,
    pages: Vec<Digest>,
    bytes: Vec<u8>,
}

impl<'a> Writer<'a> {
    pub(super) fn new(store: &'a BlobStore) -> Self {
        Self { store, pages: Vec::new(), bytes: Vec::with_capacity(PAGE) }
    }

    pub(super) fn finish(mut self) -> io::Result<Vec<Digest>> {
        self.flush()?;
        Ok(self.pages)
    }
}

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
