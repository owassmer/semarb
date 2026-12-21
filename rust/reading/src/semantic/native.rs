//! Immutable native-reader proposals. No model runtime, socket or inference in
//! the fold. Scores retain their exact f32 bits and never become probabilities.
#[cfg(feature = "encoder")]
pub mod live_reader;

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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocumentClassification {
    pub document: [u8; 32],
    pub model: [u8; 32],
    pub task: String,
    pub options: Vec<(String, u32)>,
}

#[derive(PartialEq, Eq)]
pub struct DocumentProposals {
    pub digest: [u8; 32],
    pub spans: Vec<DocumentSpan>,
    pub links: Vec<DocumentEvidence>,
    pub classifications: Vec<DocumentClassification>,
    pub(super) candidates: super::observed::Candidates,
}

pub(super) type Proposals = Vec<Arc<DocumentProposals>>;

#[derive(Default)]
pub(super) struct Index {
    pub(super) pin: Option<[u8; 32]>,
    pub(super) live_enabled: bool,
    model: [u8; 32],
    roles: Vec<[String; 3]>,
    shards: BTreeMap<String, Value>,
    pub(super) bound: BTreeMap<[u8; 32], Arc<DocumentProposals>>,
    partition_model: Option<[u8; 32]>,
    partitions: Vec<(String, Vec<String>)>,
    partition_shards: BTreeMap<String, Value>,
    pub(super) inline_bound: BTreeMap<[u8; 32], Arc<DocumentProposals>>,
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
        if !data["partitions"].is_null() {
            let bundle_expected = hash(&data["partitions"])?;
            let bundle_bytes = file(&root.join(bundle_expected))?;
            if hex(&digest(&bundle_bytes)) != bundle_expected {
                return Err("native partitions bundle digest".into());
            }
            let part = parse(&bundle_bytes)?;
            if part["format"] != "native-partitions-v1" {
                return Err("unknown native partitions format".into());
            }
            let schema_items = part["schema"]
                .as_array()
                .ok_or("missing native partition schema")?;
            if schema_items.is_empty() {
                return Err("empty native partition schema".into());
            }
            let mut partitions = Vec::with_capacity(schema_items.len());
            for item in schema_items {
                let task = role(item, "task")?;
                if partitions.iter().any(|(existing, _): &(String, Vec<String>)| existing == &task) {
                    return Err("duplicate native partition task".into());
                }
                let raw_opts = item["options"]
                    .as_array()
                    .ok_or("missing native partition options")?;
                let mut opts = Vec::with_capacity(raw_opts.len());
                for raw in raw_opts {
                    let opt = raw
                        .as_str()
                        .filter(|s| !s.trim().is_empty())
                        .map(str::to_owned)
                        .ok_or("invalid native partition option")?;
                    if opts.contains(&opt) {
                        return Err("duplicate native partition option".into());
                    }
                    opts.push(opt);
                }
                // classified(wire_fact): a canonical partition requires at least two disjoint options
                const MIN_PARTITION_OPTIONS: usize = 2;
                if opts.len() < MIN_PARTITION_OPTIONS {
                    return Err("native partition requires at least two options".into());
                }
                partitions.push((task, opts));
            }
            let part_info = serde_json::json!({
                "config": reader["config"],
                "schema": part["schema"],
                "symmetrized": true,
                "tokenizer": reader["tokenizer"],
                "weights": reader["weights"],
            });
            let part_model =
                digest(&serde_json::to_vec(&part_info).map_err(|e| e.to_string())?);
            if hash(&part["model"])? != hex(&part_model) {
                return Err("native partition model digest mismatch".into());
            }
            let raw_shards = part["shards"]
                .as_object()
                .ok_or("missing native partition shards")?;
            for (key, shard) in raw_shards {
                if hash(&serde_json::Value::String(key.clone())).is_err() {
                    return Err(format!("invalid native partition source digest {key}"));
                }
                if hash(&shard["layer"])? != key {
                    return Err(format!("native partition layer mismatch for {key}"));
                }
                index.partition_shards.insert(key.clone(), shard.clone());
            }
            index.partition_model = Some(part_model);
            index.partitions = partitions;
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
                digest: document,
                spans,
                links: evidence,
                classifications: Vec::new(),
                candidates,
            }),
        );
        Ok(())
    }

    pub(super) fn enable_live_reading(&mut self) {
        self.live_enabled = true;
    }

    pub(super) fn has_shard(&self, document: &[u8; 32]) -> bool {
        self.bound.contains_key(document) || self.shards.contains_key(&hex(document))
    }

    pub(super) fn has_inline(&self, text_digest: &[u8; 32]) -> bool {
        self.inline_bound.contains_key(text_digest)
            || self.partition_shards.contains_key(&hex(text_digest))
    }

    pub(super) fn install_live_document(&mut self, proposals: Arc<DocumentProposals>) -> bool {
        let key = proposals.digest;
        if self.bound.get(&key) == Some(&proposals) {
            return false;
        }
        Arc::make_mut(&mut self.missing).remove(&key);
        self.abstained += usize::from(proposals.spans.is_empty());
        self.spans += proposals.spans.len();
        self.proposed += proposals.links.len();
        self.bound.insert(key, proposals);
        true
    }

    pub(super) fn install_live_inline(&mut self, proposals: Arc<DocumentProposals>) -> bool {
        let key = proposals.digest;
        if self.inline_bound.get(&key) == Some(&proposals) {
            return false;
        }
        self.inline_bound.insert(key, proposals);
        true
    }

    /// Verify and bind an inline text's pinned zero-decode partition shard, when present in the
    /// edition manifest, or return a live-read inline classification when already installed.
    pub(super) fn verify_inline(
        &mut self,
        text: &str,
    ) -> Result<Option<Arc<DocumentProposals>>, String> {
        let key = digest(text.as_bytes());
        if let Some(existing) = self.inline_bound.get(&key) {
            return Ok(Some(Arc::clone(existing)));
        }
        let Some(model) = self.partition_model else {
            return Ok(None);
        };
        let key_hex = hex(&key);
        let Some(shard) = self.partition_shards.get(&key_hex) else {
            return Ok(None);
        };
        if hash(&shard["layer"])? != key_hex {
            return Err("native inline partition layer mismatch".into());
        }
        let raw_tasks = shard["tasks"]
            .as_array()
            .ok_or("missing native partition tasks")?;
        if raw_tasks.len() != self.partitions.len() {
            return Err("native partition task count mismatch".into());
        }
        let mut classifications = Vec::with_capacity(raw_tasks.len());
        let mut candidates = super::observed::Candidates::default();
        for (raw_task, (expected_task, expected_opts)) in raw_tasks.iter().zip(&self.partitions) {
            let task = role(raw_task, "task")?;
            if &task != expected_task {
                return Err("native partition task name mismatch".into());
            }
            let raw_opts = raw_task["options"]
                .as_array()
                .ok_or("missing native partition option scores")?;
            if raw_opts.len() != expected_opts.len() {
                return Err("native partition option count mismatch".into());
            }
            let mut options = Vec::with_capacity(raw_opts.len());
            for (raw_opt, expected_opt) in raw_opts.iter().zip(expected_opts) {
                let (name, bits): (String, u32) =
                    serde_json::from_value(raw_opt.clone()).map_err(|e| e.to_string())?;
                if &name != expected_opt || !f32::from_bits(bits).is_finite() {
                    return Err("invalid native partition option or score".into());
                }
                options.push((name, bits));
            }
            candidates.add_classification(&task, &options);
            classifications.push(DocumentClassification {
                document: key,
                model,
                task,
                options,
            });
        }
        self.partition_shards.remove(&key_hex);
        let bound = Arc::new(DocumentProposals {
            digest: key,
            spans: Vec::new(),
            links: Vec::new(),
            classifications,
            candidates,
        });
        self.inline_bound.insert(key, Arc::clone(&bound));
        Ok(Some(bound))
    }
}

/// A supplied pin is mandatory and checked. An absent pin supplies no proposals. If the edition
/// pins a raw-reply witness, callers must supply declarations and a frame decoder through
/// [`open_with_witness`].
pub fn open(version: &str, bodies: Bodies, pinned: Option<&Path>) -> Result<SystemOne, String> {
    let mut one = SystemOne::new(version)?.with_bodies(bodies);
    if let Some(path) = pinned {
        one.documents = Index::load(path)?;
        if one.documents.witness.is_some() {
            return Err("edition pins a raw-reply witness: open with open_with_witness".into());
        }
    }
    Ok(one)
}

/// Open a reader edition whose manifest may pin a raw-reply witness, decoding its replies with
/// the edition's own venue declarations and frame decoder before receipt 0.
pub fn open_with_witness(
    version: &str,
    bodies: Bodies,
    pinned: Option<&Path>,
    declarations: &[view::Event],
    decode: &mut super::witness::FrameDecoder<'_>,
) -> Result<SystemOne, String> {
    let mut one = SystemOne::new(version)?.with_bodies(bodies);
    if let Some(path) = pinned {
        one.documents = Index::load(path)?;
        if let Some(bytes) = one.documents.witness.take() {
            one.witness_with(&super::witness::Witness::read(&bytes)?, declarations, decode)?;
        }
    }
    Ok(one)
}

#[path = "root/native.rs"]
mod root;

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

    #[test]
    fn inline_partition_shards_verify_and_refuse_tampering() -> Result<(), String> {
        let base_manifest =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/native/manifest.json");
        let base_root = base_manifest.parent().ok_or("missing fixture dir")?;
        let mut data = parse(&file(&base_manifest)?)?;
        let tmp = std::env::temp_dir().join(format!(
            "semarb-native-part-test-{}",
            std::process::id()
        ));
        if tmp.exists() {
            fs::remove_dir_all(&tmp).map_err(|e| e.to_string())?;
        }
        fs::create_dir_all(&tmp).map_err(|e| e.to_string())?;
        for (_, v) in data["shards"].as_object().ok_or("shards")? {
            let name = hash(v)?;
            fs::copy(base_root.join(name), tmp.join(name)).map_err(|e| e.to_string())?;
        }
        let inline_text = "rules_primary\nMetals.XAU/USD closing price at 5 PM ET.\n";
        let source_key = hex(&digest(inline_text.as_bytes()));
        let schema = serde_json::json!([{
            "task": super::super::observed::OBSERVATION_SAMPLING_TASK,
            "options": [
                super::super::observed::OPT_POINT_IN_TIME,
                super::super::observed::OPT_WINDOW_AVERAGE,
            ]
        }]);
        let part_info = serde_json::json!({
            "config": data["reader"]["config"],
            "schema": schema,
            "symmetrized": true,
            "tokenizer": data["reader"]["tokenizer"],
            "weights": data["reader"]["weights"],
        });
        let part_model = hex(&digest(&serde_json::to_vec(&part_info).map_err(|e| e.to_string())?));
        let bundle_bytes = serde_json::to_vec(&serde_json::json!({
            "format": "native-partitions-v1",
            "model": part_model,
            "schema": schema,
            "shards": {
                source_key.clone(): {
                    "layer": source_key,
                    "tasks": [{
                        "task": super::super::observed::OBSERVATION_SAMPLING_TASK,
                        "options": [
                            [super::super::observed::OPT_POINT_IN_TIME, 3.25_f32.to_bits()],
                            [super::super::observed::OPT_WINDOW_AVERAGE, (-4.1_f32).to_bits()],
                        ]
                    }]
                }
            }
        }))
        .map_err(|e| e.to_string())?;
        let bundle_sha = hex(&digest(&bundle_bytes));
        fs::write(tmp.join(&bundle_sha), &bundle_bytes).map_err(|e| e.to_string())?;
        data["partitions"] = serde_json::json!(bundle_sha);
        let manifest_path = tmp.join("manifest.json");
        let manifest_bytes = serde_json::to_vec(&data).map_err(|e| e.to_string())?;
        fs::write(&manifest_path, &manifest_bytes).map_err(|e| e.to_string())?;

        // Valid manifest loads and binds inline text cleanly; unknown text returns Ok(None).
        let mut index = Index::load(&manifest_path)?;
        assert!(index.verify_inline("unrelated text")?.is_none());
        assert!(index.missing.is_empty());
        let bound = index.verify_inline(inline_text)?.ok_or("missing bound inline shard")?;
        assert_eq!(bound.classifications.len(), 1);
        // Cached hit returns identical Arc without touching shards again.
        let again = index.verify_inline(inline_text)?.ok_or("missing cached inline shard")?;
        assert!(Arc::ptr_eq(&bound, &again));

        // Adversarial: tampered NaN score or wrong layer must fail closed.
        let mut corrupt = Index::load(&manifest_path)?;
        let original = corrupt.partition_shards[&source_key].clone();
        for (ptr, val) in [
            ("/layer", serde_json::json!(part_model)),
            ("/tasks/0/options/0/1", serde_json::json!(f32::NAN.to_bits())),
            ("/tasks/0/options/0/0", serde_json::json!("wrong option")),
        ] {
            let mut bad = original.clone();
            *bad.pointer_mut(ptr).ok_or("missing ptr")? = val;
            corrupt.partition_shards.insert(source_key.clone(), bad);
            assert!(corrupt.verify_inline(inline_text).is_err());
        }
        fs::remove_dir_all(&tmp).map_err(|e| e.to_string())?;
        Ok(())
    }
}
