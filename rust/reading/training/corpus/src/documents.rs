//! Governing documents: every source version an issuer served, read into the text layers System
//! One cites (`reading::source_text::SourceText`: a UTF-8 text is one layer, a PDF one layer per
//! page, a workbook one layer per cell), with the lineage the issuer stated: the version it
//! supersedes, and when it was published and takes effect.
//!
//! A version's bytes are the spool's own (a body the frame carried) or the blob store's, by the
//! version's digest; either way they are held to that digest before they are read. A version whose
//! bytes are not held, or that does not read, has no record; each is counted by reason.

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Arc;

use exact::name::{Scoped, Source};
use exact::schema::Digest;
use reading::corpus::Document as Original;
use reading::source_text::{PassageText, SourceText};
use serde::Serialize;
use sha2::{Digest as _, Sha256};

use crate::harvest::Served;
use crate::record::{Document, Page, SourceVersion};
use crate::{count, hex, id};

/// Where a served version's page bodies and its document are written.
pub trait Sink {
    fn body(&mut self, layer: &str, text: &str) -> Result<(), String>;
    fn document(&mut self, document: &Document) -> Result<(), String>;
}

/// The extraction identities of `SourceText`'s layers, versioned so a later reading never aliases
/// an earlier one.
pub const VERBATIM: &str = "reading-source-text-utf8-v1";
pub const PDF: &str = "reading-source-text-pdf-v1";
pub const WORKBOOK: &str = "reading-source-text-workbook-v1";

#[derive(Debug, Default, Serialize)]
pub struct Stats {
    pub versions: u64,
    pub read: u64,
    pub pages: u64,
    pub by_extraction: BTreeMap<&'static str, u64>,
    pub superseding: u64,
    /// Versions whose bytes neither the spool nor the blob store holds.
    pub bytes_not_held: u64,
    /// Versions that did not read, by reason.
    pub unread: BTreeMap<String, u64>,
}

impl Stats {
    pub fn absorb(&mut self, other: &Stats) {
        self.versions += other.versions;
        self.read += other.read;
        self.pages += other.pages;
        for (k, v) in &other.by_extraction {
            *self.by_extraction.entry(k).or_default() += v;
        }
        self.superseding += other.superseding;
        self.bytes_not_held += other.bytes_not_held;
        for (k, v) in &other.unread {
            *self.unread.entry(k.clone()).or_default() += v;
        }
    }
}

fn unread(stats: &mut Stats, why: String) {
    *stats.unread.entry(why).or_default() += 1;
}

/// The bytes of a served version: the body its frame carried, or the blob store's; none where
/// neither holds them. Any other failure to read them is an error.
fn held(served: &Served, spool_blobs: &Path, blob_root: &Path) -> Result<Option<Vec<u8>>, String> {
    let path = match &served.inline_body {
        Some(sha) => spool_blobs.join(sha),
        None => {
            let shard = served.digest.get(..2).ok_or("a version digest too short to address a blob")?;
            blob_root.join(shard).join(&served.digest)
        }
    };
    match std::fs::read(&path) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("{}: {e}", path.display())),
    }
}

/// Read one served version into a document record and its page bodies.
pub fn read(served: &Served, spool_blobs: &Path, blob_root: &Path, sink: &mut impl Sink, stats: &mut Stats) -> Result<(), String> {
    stats.versions += 1;
    if served.supersedes.is_some() {
        stats.superseding += 1;
    }
    let Some(bytes) = held(served, spool_blobs, blob_root)? else {
        stats.bytes_not_held += 1;
        return Ok(());
    };
    let Some(digest) = Digest::from_lower_hex(served.digest.as_bytes()) else {
        unread(stats, "a version digest that is not SHA-256 hex".to_owned());
        return Ok(());
    };
    let version = exact::schema::SourceVersion {
        source: Source::of(Scoped::of(served.source.registry.as_bytes(), served.source.code.as_bytes())),
        digest,
    };
    let original = match Original::of(version, Arc::from(bytes)) {
        Ok(original) => original,
        Err(e) => {
            unread(stats, e.to_string());
            return Ok(());
        }
    };
    let text = match SourceText::read(&original) {
        Ok(text) => text,
        Err(e) => {
            unread(stats, e.to_string());
            return Ok(());
        }
    };
    let mut pages: Vec<(Page, String)> = Vec::new();
    let mut extraction = VERBATIM;
    for number in 1..=text.page_count() {
        let Some(body) = text.page(number) else {
            unread(stats, "a page the text layer does not hold".to_owned());
            return Ok(());
        };
        let cited = match text.cite(number, 0..body.len()) {
            Ok(cited) => cited,
            Err(e) => {
                unread(stats, format!("a page that does not cite: {e}"));
                return Ok(());
            }
        };
        let (layer, cell, kind) = match &cited {
            PassageText::Verbatim(passage) => (hex(passage.version.digest.bytes()), None, VERBATIM),
            PassageText::Pdf { layer, .. } => (hex(layer.bytes()), None, PDF),
            PassageText::Cell { address, layer, .. } => {
                (hex(layer.bytes()), Some(format!("{}!{}", address.sheet, address.coordinate)), WORKBOOK)
            }
        };
        if hex(&Sha256::digest(body.as_bytes())) != layer {
            unread(stats, format!("a {kind} layer whose digest is not its bytes' SHA-256"));
            return Ok(());
        }
        extraction = kind;
        let number = u32::try_from(number).map_err(|_| "a page number past 32 bits")?;
        pages.push((Page { number, layer, bytes: count(body.len()), cell }, body.to_owned()));
    }
    stats.read += 1;
    stats.pages += count(pages.len());
    *stats.by_extraction.entry(extraction).or_default() += 1;
    let mut records = Vec::with_capacity(pages.len());
    for (page, body) in pages {
        sink.body(&page.layer, &body)?;
        records.push(page);
    }
    sink.document(&Document {
        id: id(&["document", &served.source.registry, &served.source.code, &served.digest]),
        version: SourceVersion { source: served.source.clone(), sha256: served.digest.clone() },
        extraction: extraction.to_owned(),
        pages: records,
        content_type: served.content_type.clone(),
        version_tag: served.version_tag.clone(),
        published_at: served.published_at.clone(),
        effective_at: served.effective_at.clone(),
        supersedes: served.supersedes.clone(),
        received: served.received.clone(),
        usable_from: served.received.clone(),
    })
}

#[cfg(test)]
mod tests {
    use crate::harvest::{Item, Served};
    use crate::record::{Frame, Name, Receipt};
    use crate::hex;
    use sha2::{Digest as _, Sha256};

    #[test]
    fn a_served_text_is_one_layer_with_the_lineage_its_issuer_stated() {
        let root = std::env::temp_dir().join(format!("corpus-documents-{}", std::process::id()));
        if root.exists() {
            std::fs::remove_dir_all(&root).expect("clear");
        }
        let spool = root.join("spool");
        let blobs = root.join("blobs");
        std::fs::create_dir_all(&blobs).expect("blobs");
        let body = "Rule 7.1. A contract settles to the closing value published by the source agency.";
        let sha = hex(&Sha256::digest(body.as_bytes()));
        let served = Served {
            source: Name { registry: "kalshi document".to_owned(), code: "rulebook".to_owned() },
            digest: sha.clone(),
            version_tag: Some("v2".to_owned()),
            published_at: Some("1797000000000000000".to_owned()),
            effective_at: None,
            supersedes: Some("ab".repeat(32)),
            content_type: Some("text/plain".to_owned()),
            body_len: Some(crate::count(body.len())),
            body_stored: false,
            inline_body: Some(sha.clone()),
            received: Receipt { cut_ns: 4, tape: "t".to_owned(), seq: 4, wall_ns: 4 },
            frame: Frame {
                origin: "kalshi".to_owned(),
                channel: "http/governing_root".to_owned(),
                grammar: "http/governing_root".to_owned(),
            },
        };
        crate::spool::write_items(&[Item::Served(served)], "t", &spool).expect("spool");
        std::fs::create_dir_all(spool.join("blobs")).expect("spool blobs");
        std::fs::write(spool.join("blobs").join(&sha), body).expect("body");
        let shard = root.join("shard");
        let manifest = crate::build::build(std::slice::from_ref(&spool), &blobs, &shard, 1, 1).expect("build");
        crate::check::check(&shard).expect("the shard holds what it claims");
        let documents: Vec<serde_json::Value> = std::fs::read_to_string(shard.join("documents.jsonl"))
            .expect("read")
            .lines()
            .map(|l| serde_json::from_str(l).expect("json"))
            .collect();
        assert_eq!(documents.len(), 1);
        assert_eq!(documents[0]["extraction"], super::VERBATIM);
        assert_eq!(documents[0]["pages"][0]["layer"], sha);
        assert_eq!(documents[0]["supersedes"], "ab".repeat(32));
        assert_eq!(documents[0]["version_tag"], "v2");
        assert_eq!(manifest["read"]["documents"]["read"], 1);
        std::fs::remove_dir_all(root).expect("clean");
    }
}
