//! Bytes a writer wrote.
//!
//! A key, a code, a token's text, a number as it was written. The kernel holds them whole and
//! compares them whole: no prefix, no case, no encoding. What they mean is said by what holds
//! them: a number token's bytes are read by `decimal`, a name's are only ever compared.

use alloc::vec::Vec;

/// A run of bytes, held.
#[derive(Clone, PartialEq, Eq)]
pub struct Text {
    bytes: Vec<u8>,
}

impl Text {
    /// These bytes, held.
    pub fn of(bytes: Vec<u8>) -> Text {
        Text { bytes }
    }

    /// A copy of these bytes, held.
    pub fn from_bytes(bytes: &[u8]) -> Text {
        let mut held: Vec<u8> = Vec::new();
        let mut i: usize = 0;
        while i < bytes.len() {
            held.push(bytes[i]);
            i += 1;
        }
        Text { bytes: held }
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// These are those bytes.
    pub fn is(&self, bytes: &[u8]) -> bool {
        same_bytes(&self.bytes, bytes)
    }
}

/// Two runs are the same bytes.
pub fn same_bytes(left: &[u8], right: &[u8]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < left.len() {
        if left[i] != right[i] {
            return false;
        }
        i += 1;
    }
    true
}
