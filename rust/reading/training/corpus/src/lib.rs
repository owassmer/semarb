//! The System One corpus: what the world publishes about the meaning of governing text and what
//! it pays, harvested from tapes as statements, sibling templates and the sites that fill them,
//! narrowed choices, worked examples and amendments. Every record states what its evidence
//! establishes and from which receipt it is usable; the manifest states which generator made it.
//! What no evidence speaks to has no record. `SCHEMA.md` states a shard whole.
//!
//! A tape is decoded once into a spool of its public evidence (`spool`, `harvest`); a shard is
//! built from the spools of every tape it reads (`build`), the subjects partitioned by the
//! issuer's own listing–parent graph so that each part is read whole, in receipt order across every
//! tape, in memory bounded by the part. Channels, each a natural experiment the world runs:
//! - outcomes (`ledger`): every public determination is a worked example, joined to the
//!   statements of its listing in force when the issuer determined it;
//! - amendments (`ledger`): every change between two versions of one source's statements;
//! - governing documents (`documents`): every served source version, read into the text layers
//!   System One cites, with the lineage its issuer stated;
//! - issuer alignment (`family`): what sibling texts share and where they differ, and which
//!   declared field each difference writes, by co-variation.

pub mod build;
pub mod check;
pub mod documents;
pub mod family;
pub mod harvest;
pub mod ledger;
pub mod record;
pub mod spool;

use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::Path;

use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::record::{Name, StatedBy, TapeSpan};

/// A SHA-256: every id, digest and key the corpus computes.
// classified(wire_fact): a SHA-256 digest is 32 bytes (FIPS 180-4)
pub type Sha = [u8; 32];

/// The schema a shard follows, written into every shard beside its manifest.
pub const SCHEMA_DOC: &str = include_str!("../SCHEMA.md");

/// A shard's files, each `<kind>.jsonl`.
pub const KINDS: &[&str] = &["bodies", "statements", "documents", "templates", "sites", "choices", "cases", "revisions"];

pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn nibble(digit: u8) -> Option<u8> {
    match digit {
        b'0'..=b'9' => digit.checked_sub(b'0'),
        // classified(wire_fact): lower-case hexadecimal digits a-f are 10-15
        b'a'..=b'f' => digit.checked_sub(b'a').and_then(|d| d.checked_add(10)),
        _ => None,
    }
}

/// A SHA-256 written as 64 lower-case hexadecimal digits, as `hex` writes one.
pub fn unhex(digits: &str) -> Result<Sha, String> {
    // classified(wire_fact): a SHA-256 digest is 32 bytes (FIPS 180-4)
    let mut out: Sha = [0; 32];
    let bytes = digits.as_bytes();
    // classified(wire_fact): two hexadecimal digits per byte
    if bytes.len() != out.len() * 2 {
        return Err(format!("{digits} is not a SHA-256"));
    }
    for (i, byte) in out.iter_mut().enumerate() {
        // classified(wire_fact): two hexadecimal digits per byte, the high one first
        let (high, low) = (bytes.get(2 * i).copied().and_then(nibble), bytes.get(2 * i + 1).copied().and_then(nibble));
        match (high, low) {
            // classified(wire_fact): a hexadecimal digit is four bits
            (Some(h), Some(l)) => *byte = (h << 4) | l,
            (None, _) | (_, None) => return Err(format!("{digits} is not a SHA-256")),
        }
    }
    Ok(out)
}

/// SHA-256 of the parts, each prefixed by its length.
pub fn digest(parts: &[&str]) -> Sha {
    let mut h = Sha256::new();
    for p in parts {
        h.update(p.len().to_le_bytes());
        h.update(p.as_bytes());
    }
    h.finalize().into()
}

pub fn id(parts: &[&str]) -> String {
    hex(&digest(parts))
}

/// The key of a subject (a listing or an agreement), which scopes every record about it.
pub fn subject_key(subject: &Name) -> Sha {
    digest(&["subject", &subject.registry, &subject.code])
}

/// The key of one source's statements of one subject.
pub fn statement_key(subject: &Name, by: &StatedBy) -> Sha {
    digest(&["statement", &subject.registry, &subject.code, &by.origin, &by.grammar])
}

pub fn count(n: usize) -> u64 {
    u64::try_from(n).expect("a count fits 64 bits")
}

/// The running generator's identity: the SHA-256 of its own binary, read as a stream.
pub fn generator(name: &str) -> Result<record::Generator, String> {
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let mut file = File::open(&exe).map_err(|e| format!("{}: {e}", exe.display()))?;
    let mut hash = Sha256::new();
    std::io::copy(&mut file, &mut hash).map_err(|e| format!("{}: {e}", exe.display()))?;
    Ok(record::Generator { name: name.to_owned(), binary_sha256: hex(&hash.finalize()) })
}

/// A record written as one line, tagged by its kind under `record`.
#[derive(Serialize)]
pub(crate) struct Tagged<'a, T: Serialize> {
    pub(crate) record: &'a str,
    #[serde(flatten)]
    pub(crate) body: &'a T,
}

/// One file, hashed and counted as it is written.
pub struct Out {
    kind: &'static str,
    writer: BufWriter<File>,
    hash: Sha256,
    lines: u64,
    bytes: u64,
}

impl Out {
    pub fn create(dir: &Path, kind: &'static str) -> Result<Out, String> {
        let path = dir.join(format!("{kind}.jsonl"));
        let file = File::create_new(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(Out { kind, writer: BufWriter::new(file), hash: Sha256::new(), lines: 0, bytes: 0 })
    }

    /// Write one value as one line.
    pub fn put_line<T: Serialize>(&mut self, value: &T) -> Result<(), String> {
        let mut line = serde_json::to_vec(value).map_err(|e| e.to_string())?;
        line.push(b'\n');
        self.put_raw(&line)
    }

    /// Write one line already serialized, its newline included.
    pub fn put_raw(&mut self, line: &[u8]) -> Result<(), String> {
        self.hash.update(line);
        self.writer.write_all(line).map_err(|e| format!("{}: {e}", self.kind))?;
        self.lines += 1;
        self.bytes += count(line.len());
        Ok(())
    }

    /// Write one record as one line, tagged by `record`.
    pub fn put<T: Serialize>(&mut self, tag: &str, record: &T) -> Result<(), String> {
        self.put_line(&Tagged { record: tag, body: record })
    }

    pub fn close(self) -> Result<serde_json::Value, String> {
        let Out { kind, mut writer, hash, lines, bytes } = self;
        writer.flush().map_err(|e| format!("{kind}: {e}"))?;
        Ok(serde_json::json!({
            "path": format!("{kind}.jsonl"),
            "lines": lines,
            "bytes": bytes,
            "sha256": hex(&hash.finalize()),
        }))
    }
}

/// Write `SCHEMA.md` and `manifest.json` beside a closed shard's files: the head's fields, the
/// schema, every file's digest, and the schema document's digest.
pub fn seal(out: &Path, files: serde_json::Value, head: serde_json::Value) -> Result<serde_json::Value, String> {
    let doc = out.join("SCHEMA.md");
    File::create_new(&doc)
        .and_then(|mut f| f.write_all(SCHEMA_DOC.as_bytes()))
        .map_err(|e| format!("{}: {e}", doc.display()))?;
    let mut manifest = head;
    let table = manifest.as_object_mut().ok_or("a manifest's head is a table")?;
    table.insert("schema".to_owned(), serde_json::json!(record::SCHEMA));
    table.insert("files".to_owned(), files);
    table.insert(
        "schema_doc".to_owned(),
        serde_json::json!({"path": "SCHEMA.md", "sha256": hex(&Sha256::digest(SCHEMA_DOC.as_bytes()))}),
    );
    let path = out.join("manifest.json");
    let bytes = serde_json::to_vec_pretty(&manifest).map_err(|e| e.to_string())?;
    File::create_new(&path)
        .and_then(|mut f| f.write_all(&bytes))
        .map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(manifest)
}

/// A spool's tape, from the first receipt read on it to the last.
pub(crate) fn span(manifest: &serde_json::Value) -> Result<TapeSpan, String> {
    let part = |key: &str| -> Result<serde_json::Value, String> {
        manifest.get(key).cloned().ok_or_else(|| format!("a spool's manifest without {key}"))
    };
    Ok(TapeSpan {
        tape: serde_json::from_value(part("tape")?).map_err(|e| format!("a spool's tape: {e}"))?,
        from: serde_json::from_value(part("from")?).map_err(|e| format!("a spool's first receipt: {e}"))?,
        through: serde_json::from_value(part("through")?).map_err(|e| format!("a spool's last receipt: {e}"))?,
    })
}

