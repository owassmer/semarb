//! Frames of the binary (SBE) schemas the declarations state, read by the decoders `build.rs`
//! writes from the archived schemas themselves (`build_sbe.rs`): one module per schema, named by
//! its package, with a view of each message. What reads a frame here is its layout alone; what a
//! frame states is the reader's that uses the view (`crate::kalshi_sbe`, `crate::kalshi_margin_sbe`).

use std::fmt;

/// Why a frame is no frame of its schema.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The header names another schema, or another version of it.
    Schema { schema: u16, version: u16 },
    /// The header names a template the schema states no message for.
    Template(u16),
    /// The frame is not laid out as the schema lays out its message.
    Layout(String),
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Schema { schema, version } => write!(f, "sbe header schemaId={schema} version={version}"),
            Self::Template(template) => write!(f, "sbe templateId {template}"),
            Self::Layout(why) => write!(f, "sbe {why}"),
        }
    }
}

/// `N` bytes of `b` from `at`, which the frame's reading has already found in it.
pub fn le<const N: usize>(b: &[u8], at: usize) -> [u8; N] {
    let mut out = [0; N];
    out.copy_from_slice(&b[at..at + N]);
    out
}

/// A frame, read from its first byte to its last in the order its schema lays it out.
pub struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, at: 0 }
    }

    fn take(&mut self, n: usize, what: &str) -> Result<&'a [u8], Refusal> {
        let end = self.at.checked_add(n).ok_or_else(|| Refusal::Layout(format!("{what}: offset overflow")))?;
        let taken = self
            .bytes
            .get(self.at..end)
            .ok_or_else(|| Refusal::Layout(format!("{what}: truncated at {} (need {n} bytes)", self.at)))?;
        self.at = end;
        Ok(taken)
    }

    fn u16(&mut self, what: &str) -> Result<u16, Refusal> {
        Ok(u16::from_le_bytes(le(self.take(size_of::<u16>(), what)?, 0)))
    }

    fn u32(&mut self, what: &str) -> Result<u32, Refusal> {
        Ok(u32::from_le_bytes(le(self.take(size_of::<u32>(), what)?, 0)))
    }

    /// The message header: the root block's length, the template, the schema and its version.
    pub fn header(&mut self) -> Result<(usize, u16, u16, u16), Refusal> {
        let block_length = usize::from(self.u16("header")?);
        Ok((block_length, self.u16("header")?, self.u16("header")?, self.u16("header")?))
    }

    /// A block written `stated` bytes long, where the schema lays out at least `minimum`: a later
    /// version of the schema may write more, which no field of this one reads.
    pub fn block(&mut self, stated: usize, minimum: usize, what: &str) -> Result<&'a [u8], Refusal> {
        if stated < minimum {
            return Err(Refusal::Layout(format!("{what}: blockLength {stated} < minimum {minimum}")));
        }
        self.take(stated, what)
    }

    /// A group's header: each entry's block length and how many entries follow. A group of
    /// entries writes blocks of at least the length the schema lays out.
    fn group_header(&mut self, minimum: usize, what: &str) -> Result<(usize, usize), Refusal> {
        let block_length = usize::from(self.u16(what)?);
        let count = usize::try_from(self.u32(what)?).map_err(|_| Refusal::Layout(format!("{what}: group count overflow")))?;
        if count > 0 && block_length < minimum {
            return Err(Refusal::Layout(format!("{what}: blockLength {block_length} < minimum {minimum}")));
        }
        Ok((block_length, count))
    }

    /// A group whose entries are each one block alone.
    pub fn flat(&mut self, minimum: usize, what: &str) -> Result<Flat<'a>, Refusal> {
        let (block_length, count) = self.group_header(minimum, what)?;
        let size = block_length.checked_mul(count).ok_or_else(|| Refusal::Layout(format!("{what}: group size overflow")))?;
        Ok(Flat { entries: self.take(size, what)?, block_length, count })
    }

    /// A group whose entries hold groups or data of their own, each read whole by `read`.
    pub fn deep(
        &mut self,
        minimum: usize,
        what: &str,
        mut read: impl FnMut(&mut Reader<'a>, &'a [u8]) -> Result<(), Refusal>,
    ) -> Result<Deep<'a>, Refusal> {
        let (block_length, count) = self.group_header(minimum, what)?;
        let from = self.at;
        for _ in 0..count {
            let block = self.take(block_length, what)?;
            read(self, block)?;
        }
        Ok(Deep { bytes: &self.bytes[from..self.at], block_length, count })
    }

    /// A piece of variable-length data: its length, then that many bytes of UTF-8.
    pub fn data(&mut self, what: &str) -> Result<&'a str, Refusal> {
        let length = usize::try_from(self.u32(what)?).map_err(|_| Refusal::Layout(format!("{what}: length overflow")))?;
        let raw = self.take(length, what)?;
        std::str::from_utf8(raw).map_err(|e| Refusal::Layout(format!("{what}: invalid utf8: {e}")))
    }

    /// The frame ends where its message does.
    pub fn end(&self) -> Result<(), Refusal> {
        if self.at != self.bytes.len() {
            return Err(Refusal::Layout(format!("trailing unconsumed bytes: consumed {} of {}", self.at, self.bytes.len())));
        }
        Ok(())
    }
}

/// A group whose entries are each one block, a stride apart.
#[derive(Clone, Copy, Debug)]
pub struct Flat<'a> {
    entries: &'a [u8],
    block_length: usize,
    count: usize,
}

impl<'a> Flat<'a> {
    pub fn count(&self) -> usize {
        self.count
    }

    /// Each entry's block, in order.
    pub fn entries(self) -> impl Iterator<Item = &'a [u8]> {
        let Self { entries, block_length, count } = self;
        (0..count).map(move |at| &entries[at * block_length..(at + 1) * block_length])
    }
}

/// A group whose entries hold groups or data of their own: the bytes of all of them, read again
/// entry by entry as the frame's reading read them.
#[derive(Clone, Copy, Debug)]
pub struct Deep<'a> {
    bytes: &'a [u8],
    block_length: usize,
    count: usize,
}

impl<'a> Deep<'a> {
    pub fn count(&self) -> usize {
        self.count
    }

    /// Each entry, read by `read` from its block on.
    pub fn entries<T>(self, read: fn(&mut Reader<'a>, &'a [u8]) -> Result<T, Refusal>) -> DeepEntries<'a, T> {
        DeepEntries { reader: Reader::new(self.bytes), block_length: self.block_length, left: self.count, read }
    }
}

/// The entries of a [`Deep`] group, in order. The frame's reading read each of them already, so
/// none is refused here unless the two readings differ, which ends the entries with the refusal.
pub struct DeepEntries<'a, T> {
    reader: Reader<'a>,
    block_length: usize,
    left: usize,
    read: fn(&mut Reader<'a>, &'a [u8]) -> Result<T, Refusal>,
}

impl<'a, T> Iterator for DeepEntries<'a, T> {
    type Item = Result<T, Refusal>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.left == 0 {
            return None;
        }
        self.left -= 1;
        let entry = self.reader.take(self.block_length, "group entry").and_then(|block| (self.read)(&mut self.reader, block));
        if entry.is_err() {
            self.left = 0;
        }
        Some(entry)
    }
}

include!(concat!(env!("OUT_DIR"), "/sbe.rs"));
