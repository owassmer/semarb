// The source a binary of this workspace is built from, for the statement it makes of itself
// (`tape::source`). Each binary's build script includes this file and names any file its crate
// takes in by `include_bytes!` from outside `rust/`, so the statement covers exactly what the build
// takes in. It runs in the build script, so it is run again whenever any of those files changes,
// whichever crate it belongs to, and the binary cannot carry a stale statement.
//
// It sets, for the crate's compilation:
// - SEMARB_COMMIT: the commit git's HEAD names;
// - SEMARB_CLEAN: `true` where git finds no change under the build's paths, and `false` where it
//   finds one (a file changed, added, deleted or untracked);
// - SEMARB_SOURCES: the SHA-256 of every file git lists under those paths (tracked, or untracked
//   and not ignored, so the build's own output is left out), as 64 lowercase hexadecimal digits,
//   over each file in the order of its path: the path, a NUL, the length of the file's bytes as 8
//   little-endian bytes, and the bytes.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

use sha2::{Digest as _, Sha256};

/// What git prints for these arguments, run at the repository's root, taking no lock it does not
/// need (a status would otherwise refresh the index, and the build would run again for it).
fn git(root: &Path, args: &[&str]) -> String {
    let output = Command::new("git")
        .current_dir(root)
        .arg("--no-optional-locks")
        .args(args)
        .output()
        .expect("git runs where a binary of this workspace is built");
    assert!(
        output.status.success(),
        "git {args:?} failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("git prints this repository's paths as UTF-8")
}

/// Ask for the build script to run again when this path changes.
fn watch(path: &Path) {
    println!("cargo:rerun-if-changed={}", path.display());
}

/// State the source of a build whose paths are `rust/` and `taken_in`, each relative to the
/// repository's root.
fn source(taken_in: &[&str]) {
    let manifest = PathBuf::from(
        std::env::var("CARGO_MANIFEST_DIR").expect("cargo sets a build script's manifest directory"),
    );
    let root = manifest.join("..").join("..");
    let mut paths = vec!["rust"];
    paths.extend_from_slice(taken_in);
    let mut listing = vec![
        "ls-files",
        "-z",
        "--cached",
        "--others",
        "--exclude-standard",
        "--",
    ];
    listing.extend_from_slice(&paths);
    let listed = git(&root, &listing);
    let files: BTreeSet<&str> = listed.split('\0').filter(|file| !file.is_empty()).collect();
    let mut hasher = Sha256::new();
    // Each directory a file is in is watched too, so a file added to it runs the build again; the
    // root of `rust/` is not, since cargo would scan the build's own output under it.
    let mut directories = BTreeSet::new();
    for file in &files {
        let path = root.join(file);
        watch(&path);
        if let Some(directory) = Path::new(file).parent() {
            if directory != Path::new("rust") && directory != Path::new("") {
                directories.insert(root.join(directory));
            }
        }
        // A file the index lists that the tree no longer holds is no input of the build; git's
        // status says the tree is not its commit's.
        let Ok(bytes) = std::fs::read(&path) else {
            continue;
        };
        hasher.update(file.as_bytes());
        hasher.update([0]);
        let length = u64::try_from(bytes.len()).expect("a length in memory fits 64 bits");
        hasher.update(length.to_le_bytes());
        hasher.update(&bytes);
    }
    for directory in &directories {
        watch(directory);
    }
    let mut status = vec!["status", "--porcelain=v1", "-z", "--"];
    status.extend_from_slice(&paths);
    let clean = git(&root, &status).is_empty();
    let commit = git(&root, &["rev-parse", "HEAD"]).trim().to_owned();
    // HEAD, the ref it names, and the index: a commit, a checkout or a change staged runs the
    // build again.
    let branch = git(&root, &["rev-parse", "--symbolic-full-name", "HEAD"]);
    for watched in ["HEAD", branch.trim(), "index"] {
        if !watched.is_empty() {
            let path = git(&root, &["rev-parse", "--git-path", watched]);
            watch(&root.join(path.trim()));
        }
    }
    let mut sources = String::with_capacity(64);
    for byte in hasher.finalize() {
        match write!(sources, "{byte:02x}") {
            Ok(()) => {}
            Err(_) => unreachable!("writing to a string does not fail"),
        }
    }
    println!("cargo:rustc-env=SEMARB_COMMIT={commit}");
    println!("cargo:rustc-env=SEMARB_CLEAN={clean}");
    println!("cargo:rustc-env=SEMARB_SOURCES={sources}");
}
