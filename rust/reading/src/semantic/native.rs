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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocumentSpan {
    pub document: [u8; 32],
    pub model: [u8; 32],
    pub page: usize,
    pub layer: String,
    pub clause: ByteSpan,
    pub bytes: ByteSpan,
    pub role: String,
    pub logit: u32,
    pub text: Arc<str>,
}

#[derive(PartialEq, Eq)]
pub(super) struct DocumentProposals {
    pub spans: Vec<DocumentSpan>,
    pub links: Vec<DocumentEvidence>,
    pub candidates: super::observed::Candidates,
}

pub(super) type Proposals = Vec<Arc<DocumentProposals>>;

#[derive(Default)]
pub(super) struct Index {
    pub(super) pin: Option<[u8; 32]>,
    model: [u8; 32],
    roles: Vec<[String; 3]>,
    shards: BTreeMap<String, Value>,
    pub(super) bound: BTreeMap<[u8; 32], Arc<DocumentProposals>>,
    pub(super) work: Work,
    pub(super) missing: Arc<std::collections::BTreeSet<[u8; 32]>>,
    pub(super) abstained: usize,
    pub(super) proposed: usize,
    pub(super) spans: usize,
    pub(super) windows: usize,
    /// The edition's witness bytes, verified against the manifest's pin, until folded.
    witness: Option<Vec<u8>>,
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
        Self::decode(path, &file(path)?)
    }

    fn decode(path: &Path, bytes: &[u8]) -> Result<Self, String> {
        let data = parse(bytes)?;
        if data["format"] != "native-document-v2" {
            return Err("unknown native document format".into());
        }
        let reader = &data["reader"];
        for key in ["weights", "tokenizer", "config"] {
            hash(&reader[key])?;
        }
        let mut index = Self {
            pin: Some(digest(bytes)),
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
        // A witness is pinned by its digest, as a shard is; the manifest's digest pins both.
        if !data["witness"].is_null() {
            let expected = hash(&data["witness"])?;
            let bytes = file(&root.join(expected))?;
            if hex(&digest(&bytes)) != expected {
                return Err("native witness digest".into());
            }
            index.witness = Some(bytes);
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
            Arc::make_mut(&mut self.missing).insert(document);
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
        let mut spans = Vec::new();
        let mut candidates = super::observed::Candidates::default();
        for (i, page) in pages.iter().enumerate() {
            let text = source.page(i + 1).ok_or("native page absent")?;
            let layer = hex(&digest(text.as_bytes()));
            if hash(&page["layer"])? != layer {
                return Err("native source layer mismatch".into());
            }
            let mut operands = BTreeMap::new();
            let first = spans.len();
            for raw in page["spans"].as_array().ok_or("missing native spans")? {
                let (role, start, end, [a, b], logit): (String, usize, usize, [usize; 2], u32) =
                    serde_json::from_value(raw.clone()).map_err(|e| e.to_string())?;
                let clause = ByteSpan::new(start, end)?;
                let bytes = ByteSpan::new(a, b)?;
                if !self.roles.iter().any(|[h, _, t]| h == &role || t == &role)
                    || a < start
                    || b > end
                    || text.get(clause.range()).is_none()
                    || !f32::from_bits(logit).is_finite()
                    || f32::from_bits(logit) <= 0.0
                    || operands
                        .insert((role.clone(), clause, bytes), logit)
                        .is_some()
                {
                    return Err("invalid native span role, address or score".into());
                }
                let value = text
                    .get(bytes.range())
                    .ok_or("invalid native span boundaries")?;
                spans.push(DocumentSpan {
                    document,
                    model: self.model,
                    page: i + 1,
                    layer: layer.clone(),
                    clause,
                    bytes,
                    role,
                    logit,
                    text: Arc::from(value),
                });
            }
            candidates.add_layer(text, spans[first..].iter().map(|s| s.bytes.range()));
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
                    || operands.get(&(head_role.clone(), clause, head_span)) != Some(&head)
                    || operands.get(&(tail_role.clone(), clause, tail_span)) != Some(&tail)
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
        self.abstained += usize::from(spans.is_empty());
        self.spans += spans.len();
        self.proposed += evidence.len();
        self.shards.remove(&hex(&document));
        self.bound.insert(
            document,
            Arc::new(DocumentProposals {
                spans,
                links: evidence,
                candidates,
            }),
        );
        Ok(())
    }
}

/// A supplied pin is mandatory and checked. An absent pin supplies no proposals.
pub fn open(version: &str, bodies: Bodies, pinned: Option<&Path>) -> Result<SystemOne, String> {
    let mut one = SystemOne::new(version)?.with_bodies(bodies);
    if let Some(path) = pinned {
        one.documents = Index::load(path)?;
        if let Some(bytes) = one.documents.witness.take() {
            one.witness(&super::witness::Witness::read(&bytes)?)?;
        }
    }
    Ok(one)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::corpus::Document;
    #[test]
    fn replay_refuses_foreign_model_cross_page_pairs_and_malformed_spans() -> Result<(), String> {
        let manifest =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/native/manifest.json");
        let bytes = file(&manifest)?;
        let mut data = parse(&bytes)?;
        let mut old = data.clone();
        old["format"] = serde_json::json!("unknown format");
        assert!(Index::decode(&manifest, &serde_json::to_vec(&old).unwrap()).is_err());
        data["reader"]["weights"] = data["reader"]["config"].clone();
        assert!(Index::decode(&manifest, &serde_json::to_vec(&data).unwrap()).is_err());
        let document = include_bytes!("../../tests/fixtures/kalshi_contract_terms_BTC.pdf");
        let doc = Document::field(b"issuer", b"pdf", Arc::from(document.as_slice())).unwrap();
        let key = digest(document);
        let source = SourceText::read(&doc).map_err(|e| e.to_string())?;
        let mut index = Index::load(&manifest)?;
        let original = index.shards[&hex(&key)].clone();
        for (path, corrupt) in [
            ("/pages/0/layer", serde_json::json!(hex(&key))),
            ("/pages/0/spans/0/4", serde_json::json!(f32::NAN.to_bits())),
            ("/pages/0/rows/0/3/1", serde_json::json!(usize::MAX)),
            ("/pages/0/rows/0/6", serde_json::json!(0)),
            ("/pages/0/spans", serde_json::json!([])),
        ] {
            let mut shard = original.clone();
            *shard.pointer_mut(path).ok_or("missing recorded operand")? = corrupt;
            index.shards.insert(hex(&key), shard);
            assert!(index.verify(key, &source).is_err());
            assert!(index.bound.is_empty() && index.shards.contains_key(&hex(&key)));
        }
        index.shards.insert(hex(&key), original);
        index.verify(key, &source)?;
        assert!(index.spans > 0 && index.proposed > 0);
        Ok(())
    }
}
