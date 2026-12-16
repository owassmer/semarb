//! Immutable native-reader proposals. No model runtime, socket or inference in
//! the fold. Scores retain their exact f32 bits and never become probabilities.
use super::{egraph::Work, graph::ByteSpan, live::SystemOne};
use crate::{corpus::Bodies, safetensors::hex, source_text::SourceText};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::Path, sync::Arc};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocumentEvidence {
    pub document: [u8; 32],
    pub model: [u8; 32],
    pub page: usize,
    pub layer: String,
    pub clause: ByteSpan,
    pub head: ByteSpan,
    pub tail: ByteSpan,
    pub relation: String,
    pub head_role: String,
    pub tail_role: String,
    pub logits: [u32; 3],
    pub text: Arc<str>,
    pub(crate) citation: String,
}

impl DocumentEvidence {
    pub fn operands(&self) -> [&str; 2] {
        [self.head, self.tail]
            .map(|span| &self.text[span.start - self.clause.start..span.end - self.clause.start])
    }
}

pub(super) type Proposals = Vec<Arc<[DocumentEvidence]>>;

#[derive(Default)]
pub(super) struct Index {
    pub(super) pin: Option<[u8; 32]>,
    model: [u8; 32],
    roles: Vec<[String; 3]>,
    shards: BTreeMap<String, Value>,
    pub(super) bound: BTreeMap<[u8; 32], Arc<[DocumentEvidence]>>,
    pub(super) work: Work,
    pub(super) missing: usize,
    pub(super) abstained: usize,
    pub(super) proposed: usize,
}

fn digest(bytes: &[u8]) -> [u8; 32] {
    Sha256::digest(bytes).into()
}

fn hash(value: &Value) -> Result<&str, String> {
    value
        .as_str()
        .filter(|s| {
            s.len() == 64
                && s.bytes()
                    .all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
        })
        .ok_or_else(|| "invalid native digest".into())
}

fn parse(bytes: &[u8]) -> Result<Value, String> {
    serde_json::from_slice(bytes).map_err(|e| e.to_string())
}

fn file(path: &Path) -> Result<Vec<u8>, String> {
    fs::read(path).map_err(|e| format!("native reader {}: {e}", path.display()))
}

fn role(item: &Value, field: &str) -> Result<String, String> {
    item[field]
        .as_str()
        .filter(|s| !s.trim().is_empty())
        .map(str::to_owned)
        .ok_or_else(|| "missing native role".into())
}

impl Index {
    fn load(path: &Path) -> Result<Self, String> {
        let bytes = file(path)?;
        let data = parse(&bytes)?;
        if data["format"] != "native-document-v1" {
            return Err("unknown native document format".into());
        }
        let reader = &data["reader"];
        for key in ["weights", "tokenizer", "config"] {
            hash(&reader[key])?;
        }
        let mut index = Self {
            pin: Some(digest(&bytes)),
            model: digest(&serde_json::to_vec(reader).map_err(|e| e.to_string())?),
            ..Self::default()
        };
        for item in reader["schema"]["relations"]
            .as_array()
            .ok_or("missing native relations")?
        {
            let roles = [
                role(item, "head")?,
                role(item, "relation")?,
                role(item, "tail")?,
            ];
            if index.roles.contains(&roles) {
                return Err("duplicate native relation".into());
            }
            index.roles.push(roles);
        }
        let root = path.parent().ok_or("missing native manifest directory")?;
        for (key, checksum) in data["shards"].as_object().ok_or("missing native shards")? {
            let expected = hash(checksum)?;
            let bytes = file(&root.join(expected))?;
            if hex(&digest(&bytes)) != expected {
                return Err(format!("native shard digest for {key}"));
            }
            let shard = parse(&bytes)?;
            if hash(&shard["source"])? != key || hash(&shard["model"])? != hex(&index.model) {
                return Err(format!("native model or document mismatch for {key}"));
            }
            index.shards.insert(key.clone(), shard);
        }
        if index.roles.is_empty() || index.shards.is_empty() {
            return Err("empty native document index".into());
        }
        Ok(index)
    }

    pub(super) fn verify(
        &mut self,
        document: [u8; 32],
        source: &SourceText<'_>,
    ) -> Result<(), String> {
        if self.pin.is_none() {
            return Ok(());
        }
        let Some(shard) = self.shards.get(&hex(&document)) else {
            self.missing += 1;
            return Ok(());
        };
        if source.original().version().digest.bytes() != document.as_slice() {
            return Err("native document differs from active source".into());
        }
        let pages = shard["pages"].as_array().ok_or("missing source pages")?;
        if pages.len() != source.page_count() {
            return Err("native page count mismatch".into());
        }
        let mut evidence = Vec::new();
        for (i, page) in pages.iter().enumerate() {
            let text = source.page(i + 1).ok_or("native page absent")?;
            let layer = hex(&digest(text.as_bytes()));
            if hash(&page["layer"])? != layer {
                return Err("native source layer mismatch".into());
            }
            for raw in page["rows"].as_array().ok_or("missing native rows")? {
                let (r, start, end, [hs, he], [ts, te], head, tail, link): (
                    usize,
                    usize,
                    usize,
                    [usize; 2],
                    [usize; 2],
                    u32,
                    u32,
                    u32,
                ) = serde_json::from_value(raw.clone()).map_err(|e| e.to_string())?;
                let [head_role, relation, tail_role] =
                    self.roles.get(r).ok_or("unknown native relation")?.clone();
                let clause = ByteSpan::new(start, end)?;
                let head_span = ByteSpan::new(hs, he)?;
                let tail_span = ByteSpan::new(ts, te)?;
                let scores = [head, tail, link];
                if head_span == tail_span
                    || [head_span, tail_span]
                        .iter()
                        .any(|s| s.start < start || s.end > end || text.get(s.range()).is_none())
                    || scores
                        .iter()
                        .map(|x| f32::from_bits(*x))
                        .any(|s| !s.is_finite() || s <= 0.0)
                {
                    return Err("invalid native operands or scores".into());
                }
                let quoted = text.get(clause.range()).ok_or("invalid native clause")?;
                evidence.push(DocumentEvidence {
                    document,
                    model: self.model,
                    page: i + 1,
                    layer: layer.clone(),
                    clause,
                    head: head_span,
                    tail: tail_span,
                    relation,
                    head_role,
                    tail_role,
                    logits: scores,
                    text: Arc::from(quoted),
                    citation: hex(&digest(quoted.as_bytes())),
                });
            }
        }
        let [_, pairs, rejected]: [usize; 3] =
            serde_json::from_value(shard["work"].clone()).map_err(|e| e.to_string())?;
        if rejected.checked_add(evidence.len()) != Some(pairs) {
            return Err("incomplete native relation work".into());
        }
        self.abstained += usize::from(evidence.is_empty());
        self.proposed += evidence.len();
        self.shards.remove(&hex(&document));
        self.bound.insert(document, evidence.into());
        Ok(())
    }
}

/// A supplied pin is mandatory and checked. An absent pin supplies no proposals.
pub fn open(version: &str, bodies: Bodies, pinned: Option<&Path>) -> Result<SystemOne, String> {
    let mut one = SystemOne::new(version)?.with_bodies(bodies);
    if let Some(path) = pinned {
        one.documents = Index::load(path)?;
    }
    Ok(one)
}
