//! Build-time semantic code identity for `reading::semantic::root::code_identity()`.
//!
//! Derives a deterministic 32-byte digest from an explicit semantic logic epoch rather than
//! hashing unrelated source edits in `view/src`, `exact/src`, or performance refactors in
//! `reading/src`. Structural state changes are already caught automatically by `root::form()`
//! (`Encoded::form`) and `root::cut0_digest()` (post-witness cut-0 state); bump
//! `SEMANTIC_LOGIC_EPOCH` only when semantic state-transition outputs change for identical inputs.

use sha2::{Digest, Sha256};

const SEMANTIC_LOGIC_EPOCH: &[u8] = b"semarb/semantic-code-identity/v2\0";

fn hex_digest(bytes: &[u8; 32]) -> String {
    // classified(wire_fact): lowercase hexadecimal alphabet
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() + bytes.len());
    for &b in bytes {
        // classified(wire_fact): high 4-bit nibble
        out.push(char::from(HEX[usize::from(b >> 4)]));
        // classified(wire_fact): low 4-bit nibble
        out.push(char::from(HEX[usize::from(b & 0x0f)]));
    }
    out
}

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    let mut hasher = Sha256::new();
    hasher.update(SEMANTIC_LOGIC_EPOCH);
    let digest: [u8; 32] = hasher.finalize().into();
    println!("cargo:rustc-env=SEMARB_SEMANTIC_CODE_IDENTITY={}", hex_digest(&digest));
}
