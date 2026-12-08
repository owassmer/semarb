//! Bytes a transport read from its socket and has not yet taken.

use std::io::{self, Read};

use codec::transport::PART_BYTES;

/// Bytes read from a socket and not yet taken, in the order they arrived. One read takes at most
/// a part's worth, so nothing a transport hands over at once is larger than a part.
#[derive(Debug, Default)]
pub(crate) struct Buffer {
    bytes: Vec<u8>,
    taken: usize,
}

impl Buffer {
    /// The bytes read and not yet taken.
    pub(crate) fn available(&self) -> &[u8] {
        &self.bytes[self.taken..]
    }

    /// Whether every byte read has been taken.
    pub(crate) fn is_empty(&self) -> bool {
        self.taken == self.bytes.len()
    }

    /// Take the first `count` bytes not yet taken.
    pub(crate) fn take(&mut self, count: usize) -> Vec<u8> {
        let taken = self.available()[..count].to_vec();
        self.taken += count;
        if self.taken == self.bytes.len() {
            self.bytes.clear();
            self.taken = 0;
        }
        taken
    }

    /// Take every byte not yet taken.
    pub(crate) fn take_all(&mut self) -> Vec<u8> {
        let count = self.available().len();
        self.take(count)
    }

    /// The last `count` bytes read: what the latest read brought.
    pub(crate) fn newest(&self, count: usize) -> &[u8] {
        &self.bytes[self.bytes.len() - count..]
    }

    /// Read once from `source`, at most a part's worth: how many bytes arrived, and 0 at the
    /// source's end.
    pub(crate) fn fill(&mut self, source: &mut impl Read) -> io::Result<usize> {
        if self.taken > 0 {
            self.bytes.drain(..self.taken);
            self.taken = 0;
        }
        let held = self.bytes.len();
        self.bytes.resize(held + PART_BYTES, 0);
        loop {
            match source.read(&mut self.bytes[held..]) {
                Ok(count) => {
                    self.bytes.truncate(held + count);
                    return Ok(count);
                }
                Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
                Err(error) => {
                    self.bytes.truncate(held);
                    return Err(error);
                }
            }
        }
    }
}
