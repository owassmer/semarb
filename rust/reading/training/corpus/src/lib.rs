//! The System One corpus: what the world publishes about the meaning of governing text and what
//! it pays, harvested from tapes as addressed texts, observed propositions, narrowed choices,
//! worked examples and amendments. Every record states what its evidence establishes, from which
//! receipt it is usable, which generator produced it, and which families its evidence belongs to.
//! What no evidence speaks to has no record. `SCHEMA.md` states a shard whole.
//!
//! A tape is decoded once into a spool of its public evidence (`spool`, `harvest`); a shard is
//! built from the spools of every tape it reads, as one stream in receipt order. Channels, each a
//! natural experiment the world runs:
//! - outcomes (`cases`): every public determination is a worked example, joined to the declaration
//!   in force when the issuer determined it;
//! - amendments (`cases`): every change between two versions of a declaration;
//! - governing documents (`documents`): every served source version, read into the text layers
//!   System One cites, with the lineage its issuer stated;
//! - issuer alignment (`align`): each declared text's typed values against the structured fields
//!   of the same declaration, and across the observations of the text's template.

pub mod align;
pub mod cases;
pub mod check;
pub mod civil;
pub mod documents;
pub mod harvest;
pub mod record;
pub mod spool;
pub mod tokens;
pub mod values;

use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};

use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::harvest::{Declared, Item};
use crate::record::{Name, Page, SourceVersion, StatedBy, Subject, TapeSpan, Text};

/// A SHA-256: every id, digest and key the corpus computes.
// classified(wire_fact): a SHA-256 digest is 32 bytes (FIPS 180-4)
pub type Sha = [u8; 32];

/// The schema a shard follows, written into every shard beside its manifest.
pub const SCHEMA_DOC: &str = include_str!("../SCHEMA.md");

/// A shard's files, each `<kind>.jsonl`.
pub const KINDS: &[&str] = &["bodies", "texts", "documents", "occurrences", "propositions", "templates", "choices", "cases", "revisions"];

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

#[derive(Serialize)]
struct Tagged<'a, T: Serialize> {
    record: &'a str,
    #[serde(flatten)]
    body: &'a T,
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
    fn create(dir: &Path, kind: &'static str) -> Result<Out, String> {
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

    fn close(self) -> Result<serde_json::Value, String> {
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

/// The files of one shard. A body, a text, an occurrence and a proposition are each written once
/// under their id, however many declarations carry them. Bodies and documents are shared by every
/// subject; a subject's texts, occurrences and propositions are remembered only while the subject
/// can still be stated (`retire`), so what a build holds is bounded by the subjects live at once.
pub struct Shard {
    pub bodies: Out,
    pub texts: Out,
    pub documents: Out,
    pub occurrences: Out,
    pub propositions: Out,
    pub templates: Out,
    pub choices: Out,
    pub cases: Out,
    pub revisions: Out,
    shared: HashSet<Sha>,
    scoped: HashMap<Sha, HashSet<Sha>>,
}

impl Shard {
    pub fn create(dir: &Path) -> Result<Shard, String> {
        Ok(Shard {
            bodies: Out::create(dir, "bodies")?,
            texts: Out::create(dir, "texts")?,
            documents: Out::create(dir, "documents")?,
            occurrences: Out::create(dir, "occurrences")?,
            propositions: Out::create(dir, "propositions")?,
            templates: Out::create(dir, "templates")?,
            choices: Out::create(dir, "choices")?,
            cases: Out::create(dir, "cases")?,
            revisions: Out::create(dir, "revisions")?,
            shared: HashSet::new(),
            scoped: HashMap::new(),
        })
    }

    /// Whether the shared record of this kind and id is yet to be written; it is from now on.
    fn first_shared(&mut self, kind: &str, record_id: &str) -> bool {
        self.shared.insert(digest(&[kind, record_id]))
    }

    /// Whether the record of this kind and id about the subject `scope` is yet to be written.
    fn first_in(&mut self, scope: &Sha, kind: &str, record_id: &str) -> bool {
        self.scoped.entry(*scope).or_default().insert(digest(&[kind, record_id]))
    }

    /// Forget what was written about a subject that no later item states.
    pub fn retire(&mut self, scope: &Sha) {
        self.scoped.remove(scope);
    }

    /// Write a page layer's body once.
    pub fn body(&mut self, layer: &str, body: &str) -> Result<(), String> {
        if self.first_shared("body", layer) {
            self.bodies.put(
                "body",
                &record::Body { sha256: layer.to_owned(), bytes: count(body.len()), text: body.to_owned() },
            )?;
        }
        Ok(())
    }

    /// Write a text of the subject `scope`, and its body, once.
    pub fn text(&mut self, text: &Text, body: &str, scope: &Sha) -> Result<(), String> {
        let layer = match text.pages.first() {
            Some(page) => page.layer.clone(),
            None => return Err(format!("text {} has no page", text.id)),
        };
        self.body(&layer, body)?;
        if self.first_in(scope, "text", &text.id) {
            self.texts.put("text", text)?;
        }
        Ok(())
    }

    /// Write a document once.
    pub fn document(&mut self, document: &record::Document) -> Result<(), String> {
        if self.first_shared("document", &document.id) {
            self.documents.put("document", document)?;
        }
        Ok(())
    }

    pub fn occurrence(&mut self, occurrence: &record::Occurrence, scope: &Sha) -> Result<(), String> {
        if self.first_in(scope, "occurrence", &occurrence.id) {
            self.occurrences.put("occurrence", occurrence)?;
        }
        Ok(())
    }

    pub fn proposition(&mut self, proposition: &record::Proposition, scope: &Sha) -> Result<(), String> {
        if self.first_in(scope, "proposition", &proposition.id) {
            self.propositions.put("proposition", proposition)?;
        }
        Ok(())
    }

    pub fn close(self) -> Result<serde_json::Value, String> {
        Ok(serde_json::json!({
            "bodies": self.bodies.close()?,
            "texts": self.texts.close()?,
            "documents": self.documents.close()?,
            "occurrences": self.occurrences.close()?,
            "propositions": self.propositions.close()?,
            "templates": self.templates.close()?,
            "choices": self.choices.close()?,
            "cases": self.cases.close()?,
            "revisions": self.revisions.close()?,
        }))
    }
}

/// Write a declaration's texts, each once per edition (subject, the source stating it, parameter,
/// source version and bytes), usable from the first declaration that carried it; their ids, in
/// order. Two sources stating one text of one subject make two texts over one body.
pub fn declare_texts(d: &Declared, shard: &mut Shard) -> Result<Vec<String>, String> {
    let mut ids = Vec::with_capacity(d.texts.len());
    for t in &d.texts {
        let sha = hex(&Sha256::digest(t.text.as_bytes()));
        let text_id = id(&[
            "text",
            &d.subject.registry,
            &d.subject.code,
            &d.frame.origin,
            &d.frame.grammar,
            &t.parameter.registry,
            &t.parameter.code,
            &t.source.registry,
            &t.source.code,
            &sha,
        ]);
        let text = Text {
            id: text_id.clone(),
            version: SourceVersion { source: t.source.clone(), sha256: sha.clone() },
            extraction: align::INLINE.to_owned(),
            pages: vec![Page { number: 1, layer: sha, bytes: count(t.text.len()), cell: None }],
            subject: Subject { agreement: d.subject.clone(), parameter: t.parameter.clone() },
            stated_by: d.frame.stated_by(),
            constituting_source: d.constituting_source.clone(),
            parents: d.parents.clone(),
            received: d.received.clone(),
            usable_from: d.received.clone(),
        };
        shard.text(&text, &t.text, &subject_key(&d.subject))?;
        ids.push(text_id);
    }
    Ok(ids)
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

/// What a build read from its spool and left for other channels, by kind.
#[derive(Debug, Default, Serialize)]
pub struct Read {
    pub declared: u64,
    pub determined: u64,
    pub finalized: u64,
    pub served: u64,
    pub measured: u64,
}

/// A spool's tape, from the first receipt read on it to the last.
fn span(manifest: &serde_json::Value) -> Result<TapeSpan, String> {
    let part = |key: &str| -> Result<serde_json::Value, String> {
        manifest.get(key).cloned().ok_or_else(|| format!("a spool's manifest without {key}"))
    };
    Ok(TapeSpan {
        tape: serde_json::from_value(part("tape")?).map_err(|e| format!("a spool's tape: {e}"))?,
        from: serde_json::from_value(part("from")?).map_err(|e| format!("a spool's first receipt: {e}"))?,
        through: serde_json::from_value(part("through")?).map_err(|e| format!("a spool's last receipt: {e}"))?,
    })
}

/// Build one shard from the spools of the tapes it reads, one per tape, reading the served
/// versions' bytes from their spool or from the content-addressed blob store at `blob_root`. The
/// spools are read as one stream in receipt order, twice: the first pass finds each template's
/// second distinct observation and the listings with a public determination; the second writes
/// the records.
pub fn build(spools: &[PathBuf], blob_root: &Path, out: &Path) -> Result<serde_json::Value, String> {
    if spools.is_empty() {
        return Err("a build reads one spool or more".to_owned());
    }
    std::fs::create_dir_all(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let generator = generator("corpus")?;
    let mut census = align::Census::default();
    let mut determined = cases::Census::default();
    // The ordinal in the merged stream of the last item of each subject, of each source's
    // statements of it, and of each template: the second pass drops each one's state there.
    let mut ends: HashMap<Sha, u64> = HashMap::new();
    let mut ordinal: u64 = 0;
    let (manifests, _) = spool::merged(spools, |item, _| {
        match &item {
            Item::Declared(d) => {
                for template in census.add(d) {
                    ends.insert(template, ordinal);
                }
                ends.insert(statement_key(&d.subject, &d.frame.stated_by()), ordinal);
                ends.insert(subject_key(&d.subject), ordinal);
            }
            Item::Determined(e) => {
                determined.add(e);
                ends.insert(subject_key(&e.listing), ordinal);
            }
            Item::Finalized(f) => {
                ends.insert(subject_key(&f.listing), ordinal);
            }
            Item::Served(_) | Item::Measured(_) => {}
        }
        ordinal += 1;
        Ok(())
    })?;
    let mut ending: HashMap<u64, Vec<Sha>> = HashMap::new();
    for (key, at) in ends {
        ending.entry(at).or_default().push(key);
    }
    let mut shard = Shard::create(out)?;
    let mut miner = align::Miner::new(generator.clone(), census);
    let mut book = cases::Book::new(generator.clone(), determined);
    let mut read = Read::default();
    let mut documents = documents::Stats::default();
    let mut ordinal: u64 = 0;
    let (_, merge) = spool::merged(spools, |item, lane| {
        match item {
            Item::Declared(d) => {
                read.declared += 1;
                let ids = declare_texts(&d, &mut shard)?;
                book.declared(&d, &ids, &mut shard)?;
                miner.add(&d, &ids, &mut shard)?;
            }
            Item::Determined(e) => {
                read.determined += 1;
                book.determined(&e, &mut shard)?;
            }
            Item::Finalized(f) => {
                read.finalized += 1;
                book.finalized(&f, &mut shard)?;
            }
            Item::Served(s) => {
                read.served += 1;
                let spool_blobs = spools.get(lane).ok_or("an item of no spool")?.join("blobs");
                documents::read(&s, &spool_blobs, blob_root, &mut shard, &mut documents)?;
            }
            Item::Measured(_) => read.measured += 1,
        }
        if let Some(keys) = ending.remove(&ordinal) {
            for key in &keys {
                book.retire(key);
                miner.retire(key, &mut shard)?;
                shard.retire(key);
            }
        }
        ordinal += 1;
        Ok(())
    })?;
    if !ending.is_empty() {
        return Err(format!("{} ordinals the second pass never reached", ending.len()));
    }
    let alignment = miner.finish(&mut shard)?;
    let outcomes = book.finish();
    let files = shard.close()?;
    let mut tapes = Vec::with_capacity(manifests.len());
    let mut sources = Vec::with_capacity(manifests.len());
    for (manifest, dir) in manifests.iter().zip(spools) {
        tapes.push(span(manifest)?);
        sources.push(serde_json::json!({
            "path": dir.display().to_string(),
            "tape": manifest.get("tape"),
            "decoder": manifest.get("decoder"),
            "events": manifest.get("files").and_then(|f| f.get("events")),
        }));
    }
    seal(
        out,
        files,
        serde_json::json!({
            "tapes": tapes,
            "spools": sources,
            "repeats_across_tapes": merge.repeats,
            "generator": generator,
            "read": read,
            "blob_root": blob_root.display().to_string(),
            "documents": documents,
            "cases": outcomes,
            "alignment": alignment,
        }),
    )
}
