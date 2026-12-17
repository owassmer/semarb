//! Build-time semantic code identity for `reading::semantic::root::code_identity()`.
//!
//! Hashes every library `.rs` file in `reading/src` (excluding `src/bin`), `../view/src`
//! (excluding `src/bin`), and `../exact/src` in deterministic sorted path order so warm catalog
//! restarts reuse a saved Meaning root across capture-, codec-, and decide-only releases while
//! invalidating automatically whenever semantic, view, or exact-core code changes.

use sha2::{Digest, Sha256};
use std::fs;
use std::path::{Path, PathBuf};

fn collect_rs_files(
    root: &Path,
    prefix: &str,
    skip_bin: bool,
    out: &mut Vec<(String, PathBuf)>,
) {
    println!("cargo:rerun-if-changed={}", root.display());
    let entries_iter = match fs::read_dir(root) {
        Ok(it) => it,
        Err(e) => panic!("failed to read {}: {e}", root.display()),
    };
    let mut entries: Vec<PathBuf> = entries_iter
        .map(|entry| entry.expect("dir entry").path())
        .collect();
    entries.sort();
    for path in entries {
        let name = path
            .file_name()
            .and_then(|n| n.to_str())
            .expect("UTF-8 source file name");
        if path.is_dir() {
            if skip_bin && name == "bin" {
                continue;
            }
            let child_prefix = format!("{prefix}/{name}");
            collect_rs_files(&path, &child_prefix, false, out);
        } else if path.extension().and_then(|ext| ext.to_str()) == Some("rs") {
            out.push((format!("{prefix}/{name}"), path));
        }
    }
}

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
    let manifest_dir =
        PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    println!(
        "cargo:rerun-if-changed={}",
        manifest_dir.join("build.rs").display()
    );

    let roots = [
        (manifest_dir.join("src"), "reading/src", true),
        (manifest_dir.join("../view/src"), "view/src", true),
        (manifest_dir.join("../exact/src"), "exact/src", false),
    ];

    let mut files = Vec::new();
    for (dir, prefix, skip_bin) in &roots {
        collect_rs_files(dir, prefix, *skip_bin, &mut files);
    }
    files.sort_by(|a, b| a.0.cmp(&b.0));

    let mut hasher = Sha256::new();
    hasher.update(b"semarb/semantic-code-identity/v1\0");
    for (rel, path) in &files {
        println!("cargo:rerun-if-changed={}", path.display());
        let bytes = match fs::read(path) {
            Ok(b) => b,
            Err(e) => panic!("failed to read {}: {e}", path.display()),
        };
        hasher.update(
            u64::try_from(rel.len())
                .expect("relative path length fits u64")
                .to_le_bytes(),
        );
        hasher.update(rel.as_bytes());
        hasher.update(
            u64::try_from(bytes.len())
                .expect("file length fits u64")
                .to_le_bytes(),
        );
        hasher.update(&bytes);
    }
    let digest: [u8; 32] = hasher.finalize().into();
    println!("cargo:rustc-env=SEMARB_SEMANTIC_CODE_IDENTITY={}", hex_digest(&digest));
}
