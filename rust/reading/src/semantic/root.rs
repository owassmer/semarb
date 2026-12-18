//! System One's root: the whole of what its fold has made of a recording, as bytes a restarted
//! fold carries on from without reading the recording again (CONSTITUTION §VIII.1, Meaning).
//!
//! A root is the digest of its form ([`form`]), then every program its state names, once each,
//! as its digest and its graph in the order of their digests, then the state, each use of a
//! program written as its digest. What the state holds is stated beside each type
//! (`root/*.rs`), so a field added and not stated stops the build. What a root leaves out is
//! what a fold is opened with (its reader, the tape's bodies, the documents edition's shards)
//! and memos that revalidate on every hit; [`read`] takes those from a fold freshly opened on the
//! same edition, and refuses a root whose version or edition pin differs from that fold's.
//!
//! The control is exact equality: a fold restored from the root of another at one receipt, and
//! carried through the same transitions as it, writes the same root bytes as it at every later
//! receipt.

use super::live::SystemOne;
use super::wire::{collecting_programs, holding_programs};
use crate::formula::{Graph, Program};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::io::{self, Write};
use view::encoding::{Encoded, Forms, Input};

// classified(measured_machine): flush streaming Meaning root chunks every 64 KiB for bounded scratch memory
const STREAM_FLUSH_BYTES: usize = 64 * 1024;

/// Streaming encoder sink writing `view::encoding` bytes in bounded 64 KiB chunks straight to `W`.
pub(super) struct RootSink<'a> {
    buf: Vec<u8>,
    sink: &'a mut dyn Write,
}

impl<'a> RootSink<'a> {
    pub(super) fn new(sink: &'a mut dyn Write) -> Self {
        Self {
            buf: Vec::with_capacity(STREAM_FLUSH_BYTES),
            sink,
        }
    }

    fn maybe_flush(&mut self) -> io::Result<()> {
        if self.buf.len() >= STREAM_FLUSH_BYTES {
            self.sink.write_all(&self.buf)?;
            self.buf.clear();
        }
        Ok(())
    }

    pub(super) fn put<T: Encoded>(&mut self, value: &T) -> io::Result<()> {
        value.encode(&mut self.buf);
        self.maybe_flush()
    }

    pub(super) fn put_slice<T: Encoded>(&mut self, items: &[T]) -> io::Result<()> {
        items.len().encode(&mut self.buf);
        for item in items {
            item.encode(&mut self.buf);
            self.maybe_flush()?;
        }
        Ok(())
    }

    pub(super) fn put_btree_map<K: Encoded, V: Encoded>(&mut self, map: &BTreeMap<K, V>) -> io::Result<()> {
        map.len().encode(&mut self.buf);
        for (key, value) in map {
            key.encode(&mut self.buf);
            value.encode(&mut self.buf);
            self.maybe_flush()?;
        }
        Ok(())
    }

    pub(super) fn put_btree_set<T: Encoded>(&mut self, set: &BTreeSet<T>) -> io::Result<()> {
        set.len().encode(&mut self.buf);
        for item in set {
            item.encode(&mut self.buf);
            self.maybe_flush()?;
        }
        Ok(())
    }

    pub(super) fn put_hash_map<K: Encoded + Ord, V: Encoded>(&mut self, map: &HashMap<K, V>) -> io::Result<()> {
        let mut entries: Vec<(&K, &V)> = map.iter().collect();
        entries.sort_unstable_by_key(|(a, _)| *a);
        entries.len().encode(&mut self.buf);
        for (key, value) in entries {
            key.encode(&mut self.buf);
            value.encode(&mut self.buf);
            self.maybe_flush()?;
        }
        Ok(())
    }

    pub(super) fn put_hash_set<T: Encoded + Ord>(&mut self, set: &HashSet<T>) -> io::Result<()> {
        let mut items: Vec<&T> = set.iter().collect();
        items.sort_unstable();
        items.len().encode(&mut self.buf);
        for item in items {
            item.encode(&mut self.buf);
            self.maybe_flush()?;
        }
        Ok(())
    }

    pub(super) fn finish(mut self) -> io::Result<()> {
        if !self.buf.is_empty() {
            self.sink.write_all(&self.buf)?;
            self.buf.clear();
        }
        Ok(())
    }
}

struct HashSink(Sha256);

impl Write for HashSink {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.0.update(buf);
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Build-time SHA-256 over the semantic source closure (`reading/src`, `view/src`, `exact/src`).
/// Capture-, codec-, and decide-only releases keep the same identity and warm-restore across
/// upgrades; any change to semantic, view, or exact-core code rotates it automatically.
pub fn code_identity() -> [u8; 32] {
    const HEX: &[u8] = env!("SEMARB_SEMANTIC_CODE_IDENTITY").as_bytes();
    fn nibble(b: u8) -> u8 {
        match b {
            b'0'..=b'9' => b - b'0',
            // classified(wire_fact): hexadecimal digit offset for 'a'..'f'
            b'a'..=b'f' => b - b'a' + 10,
            _ => unreachable!("build.rs emits lowercase hex"),
        }
    }
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().enumerate() {
        // classified(wire_fact): high 4-bit nibble shift
        *slot = (nibble(HEX[i + i]) << 4) | nibble(HEX[i + i + 1]);
    }
    out
}

/// The digest of the form a root's state is written in: equal exactly when the types it states
/// are written alike.
pub fn form() -> [u8; 32] {
    Forms::of(&[<SystemOne as Encoded>::form]).identity()
}

/// SHA-256 of the post-witness cut-0 root bytes for `fresh`. Binds `version`, `manifest` pin,
/// `partitions`, raw-reply witness, and `rows/sources` witness decoding without falsely
/// invalidating warm restarts on unrelated capture or codec edits.
pub fn cut0_digest(fresh: &SystemOne) -> [u8; 32] {
    let mut hasher = HashSink(Sha256::new());
    write_to(fresh, &mut hasher).expect("hashing Meaning root into Sha256 cannot fail");
    hasher.0.finalize().into()
}

/// Stream `one`'s root directly into `sink` in bounded 64 KiB chunks (zero multi-GB in-memory
/// intermediate `Vec<u8>` buffers; byte-for-byte identical to [`write`]).
pub fn write_to<W: Write>(one: &SystemOne, sink: &mut W) -> io::Result<()> {
    let (pass1, programs) = collecting_programs(|| -> io::Result<()> {
        let mut discard = io::sink();
        let mut out = RootSink::new(&mut discard);
        one.encode_stream(&mut out)?;
        out.finish()
    });
    pass1?;
    let mut out = RootSink::new(sink);
    out.put(&form())?;
    out.put(&programs.len())?;
    for (id, program) in &programs {
        out.put(id)?;
        out.put(program.graph())?;
    }
    one.encode_stream(&mut out)?;
    out.finish()
}

/// `one`'s root.
pub fn write(one: &SystemOne) -> Vec<u8> {
    let mut out = Vec::new();
    write_to(one, &mut out).expect("writing Meaning root into memory cannot fail");
    out
}

/// The fold `root` states, carried on from `fresh`: a fold opened as the one that wrote it was,
/// on the same documents edition, which gives it its reader, bodies and edition, and no
/// transition since. A root of another form, version or edition is refused, saying which.
pub fn read(fresh: SystemOne, root: &[u8]) -> Result<SystemOne, String> {
    let mut input = Input::new(root);
    let stated = <[u8; 32]>::decode(&mut input).map_err(|e| format!("a root's form: {e:?}"))?;
    if stated != form() {
        return Err("the root is written in another form than this build's".into());
    }
    let count = usize::decode(&mut input).map_err(|e| format!("a root's program count: {e:?}"))?;
    let mut table = BTreeMap::new();
    for _ in 0..count {
        let id = <[u8; 32]>::decode(&mut input).map_err(|e| format!("a root's program: {e:?}"))?;
        let program = Program::new(Graph::decode(&mut input).map_err(|e| format!("a root's program: {e:?}"))?);
        if *program.id() != id || table.insert(id, program).is_some() {
            return Err("a root's program table names a program twice or under another digest".into());
        }
    }
    let state = holding_programs(table.clone(), || SystemOne::decode(&mut input))
        .map_err(|e| format!("a root's state: {e:?}"))?;
    if !input.is_empty() {
        return Err("bytes after a root's state".into());
    }
    state.opened_as(fresh, table.into_values())
}
