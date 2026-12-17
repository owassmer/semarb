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
use std::collections::BTreeMap;
use view::encoding::{Encoded, Forms, Input};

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
    Sha256::digest(write(fresh)).into()
}

/// `one`'s root.
pub fn write(one: &SystemOne) -> Vec<u8> {
    let (body, programs) = collecting_programs(|| {
        let mut body = Vec::new();
        one.encode(&mut body);
        body
    });
    let mut out = Vec::with_capacity(body.len());
    form().encode(&mut out);
    programs.len().encode(&mut out);
    for (id, program) in &programs {
        id.encode(&mut out);
        program.graph().encode(&mut out);
    }
    out.extend_from_slice(&body);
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
