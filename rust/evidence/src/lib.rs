//! Private evidence: the account captures the replay tests read.
//!
//! Account history (orders, fills, settlements, balances, deposits, activities, sandbox drills) is
//! kept out of the repository, which is public. The repository pins every file of it by length
//! and SHA-256 in `rows/evidence/private_captures.json`; the bytes live in a store outside git,
//! the directory named by the `SEMARB_PRIVATE_EVIDENCE` environment variable. A read names a
//! pinned path and returns the bytes only when they are the pinned bytes, so a test's verdict is
//! a function of the commit and nothing else. An unset store, an unpinned path, a missing file
//! and a changed file each stop the test, saying which and what to do.
//!
//! `.agents/tools/pin_private_captures.py` rewrites the pins from the store.

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::sync::OnceLock;

use serde_json::Value;
use sha2::{Digest, Sha256};

/// The environment variable naming the store's root directory.
pub const STORE: &str = "SEMARB_PRIVATE_EVIDENCE";

/// The pins, as committed.
const PINS: &str = include_str!("../../../rows/evidence/private_captures.json");

/// What the repository pins of one file: its length and its SHA-256, in lowercase hex.
struct Pin {
    bytes: u64,
    sha256: String,
}

fn pins() -> &'static BTreeMap<String, Pin> {
    static PINNED: OnceLock<BTreeMap<String, Pin>> = OnceLock::new();
    PINNED.get_or_init(|| parse_pins(PINS))
}

fn parse_pins(text: &str) -> BTreeMap<String, Pin> {
    let doc: Value = match serde_json::from_str(text) {
        Ok(doc) => doc,
        Err(err) => panic!("rows/evidence/private_captures.json is not JSON: {err}"),
    };
    let Some(files) = doc.get("files").and_then(Value::as_object) else {
        panic!("rows/evidence/private_captures.json has no `files` object");
    };
    let mut pinned = BTreeMap::new();
    for (path, pin) in files {
        let Some(bytes) = pin.get("bytes").and_then(Value::as_u64) else {
            panic!("the pin of {path} has no `bytes`");
        };
        let Some(sha256) = pin.get("sha256").and_then(Value::as_str) else {
            panic!("the pin of {path} has no `sha256`");
        };
        pinned.insert(
            path.clone(),
            Pin {
                bytes,
                sha256: sha256.to_owned(),
            },
        );
    }
    pinned
}

/// The store's root directory, as `SEMARB_PRIVATE_EVIDENCE` names it.
pub fn root() -> PathBuf {
    match std::env::var_os(STORE) {
        Some(dir) => PathBuf::from(dir),
        None => panic!(
            "{STORE} is not set. The replay reads private account captures that are kept outside \
             the repository; set {STORE} to the directory holding the files pinned in \
             rows/evidence/private_captures.json"
        ),
    }
}

fn hex(digest: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(digest.len() * 2);
    for byte in digest {
        out.push(char::from(DIGITS[usize::from(byte >> 4)]));
        out.push(char::from(DIGITS[usize::from(byte & 0x0f)]));
    }
    out
}

/// The bytes of one pinned private capture, by its path in the store
/// (for example `20261205T0700Z/kalshi/portfolio_fills_p1.json`).
pub fn read(path: &str) -> Vec<u8> {
    let Some(pin) = pins().get(path) else {
        panic!(
            "{path} is not pinned in rows/evidence/private_captures.json; put the file in the \
             store and run .agents/tools/pin_private_captures.py"
        );
    };
    let file = root().join(path);
    let bytes = match fs::read(&file) {
        Ok(bytes) => bytes,
        Err(err) => panic!("the pinned private capture {} is not readable: {err}", file.display()),
    };
    let length = match u64::try_from(bytes.len()) {
        Ok(length) => length,
        Err(err) => panic!("the length of {} does not fit in u64: {err}", file.display()),
    };
    let digest = hex(&Sha256::digest(&bytes));
    if length != pin.bytes || digest != pin.sha256 {
        panic!(
            "{} is not the pinned file: it is {length} bytes with SHA-256 {digest}; the pin is \
             {} bytes with SHA-256 {}",
            file.display(),
            pin.bytes,
            pin.sha256
        );
    }
    bytes
}

/// The directory part of a store path: everything before its last `/`.
fn parent(path: &str) -> &str {
    match path.rsplit_once('/') {
        Some((dir, _)) => dir,
        None => "",
    }
}

/// The pinned paths directly in one store directory (for example `20261205T073848Z/pmus`), in
/// order. A directory that holds no pinned file stops the test.
pub fn list(dir: &str) -> Vec<String> {
    let listed: Vec<String> = pins()
        .keys()
        .filter(|path| parent(path) == dir)
        .cloned()
        .collect();
    if listed.is_empty() {
        panic!("no private capture is pinned directly in {dir}");
    }
    listed
}

/// The file name of a store path: everything after its last `/`.
pub fn file_name(path: &str) -> &str {
    match path.rsplit_once('/') {
        Some((_, name)) => name,
        None => path,
    }
}

#[cfg(test)]
mod tests {
    use super::{file_name, hex, parent, parse_pins, pins};

    #[test]
    fn a_path_parts_at_its_last_separator() {
        assert_eq!(parent("20261205T073848Z/pmus/account_balances.json"), "20261205T073848Z/pmus");
        assert_eq!(file_name("20261205T073848Z/pmus/account_balances.json"), "account_balances.json");
        assert_eq!(parent("manifest.json"), "");
        assert_eq!(file_name("manifest.json"), "manifest.json");
    }

    #[test]
    fn hex_is_lowercase_two_digits_a_byte() {
        assert_eq!(hex(&[0x00, 0x0f, 0xa5, 0xff]), "000fa5ff");
    }

    #[test]
    fn every_committed_pin_is_a_length_and_a_sha256() {
        let pinned = pins();
        assert!(!pinned.is_empty(), "the committed pins name no file");
        for (path, pin) in pinned {
            assert_eq!(pin.sha256.len(), 64, "{path}: a SHA-256 is 64 hex digits");
            assert!(
                pin.sha256.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()),
                "{path}: lowercase hex"
            );
            assert!(pin.bytes > 0, "{path}: an empty file is no capture");
        }
    }

    #[test]
    #[should_panic(expected = "has no `files` object")]
    fn pins_without_files_are_refused() {
        let _ = parse_pins("{}");
    }
}
