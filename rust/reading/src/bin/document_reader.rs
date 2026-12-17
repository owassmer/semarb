//! Offline document proposal producer. The live fold consumes immutable,
//! content-addressed citations and performs no inference in the receipt loop.
//!
//! Modes:
//! - `document_reader CHECKPOINT SCHEMA_JSON OUTPUT_DIR [--extend OLD_MANIFEST] DOCUMENT...`
//! - `document_reader --classify CHECKPOINT PARTITIONS_JSON EDITION_DIR TEXT_FILE...`
use burn::prelude::Device;
use reading::{
    attachment::{CitedPair, Head, Input},
    boundary,
    classify,
    corpus::Document,
    encoder::Encoder,
    extraction::Reader,
    processor::{self, Labels, Processor},
    safetensors::{file_digest, hex},
    source_text::{PassageText, SourceText},
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, num::NonZeroUsize, path::Path, sync::Arc};

fn digest(bytes: &[u8]) -> String {
    hex(&Sha256::digest(bytes).into())
}

fn err(e: impl std::fmt::Display) -> String {
    e.to_string()
}

struct Role {
    head: usize,
    tail: usize,
    relation: String,
}

struct Operand {
    address: PassageText,
    scores: Vec<f32>,
}

struct Extract<'a> {
    reader: Reader<'a>,
    attach: Head,
    roles: Vec<Role>,
}

impl Extract<'_> {
    fn clause(
        &self,
        source: &SourceText<'_>,
        page: usize,
        range: std::ops::Range<usize>,
        out: &mut Vec<Value>,
        operands: &mut Vec<Value>,
        work: &mut [usize; 3],
    ) -> Result<(), String> {
        let clause = source
            .cite(page, range.clone())
            .map_err(|e| format!("{e:?}"))?;
        let text = source.text_at(&clause).map_err(err)?;
        if text.trim().is_empty() {
            return Ok(());
        }
        // The boundary and each directional prompt must fit. Split only on
        // model capacity; every byte, including the tail, stays on its page.
        let fits = |r: Result<processor::Prepared, processor::Error>| match r {
            Ok(_) => Ok(true),
            Err(processor::Error::Length { .. }) => Ok(false),
            Err(e) => Err(err(e)),
        };
        let mut within = fits(self.reader.processor.entities(text, self.reader.labels))?;
        for role in &self.roles {
            match Input::prepare(self.reader.processor, source, &clause, &role.relation) {
                Err(reading::attachment::Error::Processor(processor::Error::Length { .. })) => {
                    within = false
                }
                Err(e) => return Err(err(e)),
                Ok(_) => {}
            }
        }
        if !within {
            let half = text.floor_char_boundary(text.len() / 2);
            if half == 0 {
                return Err("prompt exceeds encoder capacity".into());
            }
            let split = range.start + half;
            self.clause(source, page, range.start..split, out, operands, work)?;
            return self.clause(source, page, split..range.end, out, operands, work);
        }
        let mut spans = Vec::new();
        // classified(measured_machine): rows buffered by the span head, never a proposal limit
        let block = NonZeroUsize::new(512).expect("positive block");
        self.reader
            .read(source, &clause, block, |span| {
                work[0] += 1;
                // A positive logit votes for the named operand against its
                // binary null. Keep all positive roles including overlaps.
                if span.logits.iter().any(|s| *s > 0.0) {
                    spans.push(Operand {
                        address: span.passage,
                        scores: span.logits.to_vec(),
                    });
                }
            })
            .map_err(err)?;
        let bytes = |addr: &PassageText| -> Result<[usize; 2], String> {
            let r = source.relative_range(&clause, addr).map_err(err)?;
            Ok([range.start + r.start, range.start + r.end])
        };
        for span in &spans {
            let address = bytes(&span.address)?;
            for (role, logit) in self.reader.labels.names().iter().zip(&span.scores) {
                if *logit > 0.0 {
                    operands.push(json!([
                        role,
                        range.start,
                        range.end,
                        address,
                        logit.to_bits()
                    ]));
                }
            }
        }
        for (i, role) in self.roles.iter().enumerate() {
            let mut pairs = Vec::new();
            let mut scores = Vec::new();
            for head in spans.iter().filter(|s| s.scores[role.head] > 0.0) {
                for tail in spans.iter().filter(|s| s.scores[role.tail] > 0.0) {
                    if head.address == tail.address {
                        continue;
                    }
                    pairs.push(CitedPair {
                        head: &head.address,
                        tail: &tail.address,
                    });
                    scores.push([head.scores[role.head], tail.scores[role.tail]]);
                }
            }
            let input = Input::prepare(self.reader.processor, source, &clause, &role.relation)
                .map_err(err)?;
            let links = self
                .attach
                .read_cited(self.reader.encoder, &input, &pairs)
                .map_err(err)?;
            if links.len() != scores.len() {
                return Err("incomplete relation scores".into());
            }
            for (link, [h, t]) in links.into_iter().zip(scores) {
                work[1] += 1;
                if link.logit <= 0.0 {
                    work[2] += 1;
                    continue;
                }
                out.push(json!([
                    i,
                    range.start,
                    range.end,
                    bytes(&link.head)?,
                    bytes(&link.tail)?,
                    h.to_bits(),
                    t.to_bits(),
                    link.logit.to_bits()
                ]));
            }
        }
        Ok(())
    }

    fn document(&self, bytes: Vec<u8>, key: &str, model: &str) -> Result<Vec<u8>, String> {
        let doc = Document::field(b"document", key.as_bytes(), Arc::from(bytes))
            .map_err(|e| format!("{e:?}"))?;
        let source = SourceText::read(&doc).map_err(err)?;
        let mut pages = Vec::new();
        let mut work = [0usize; 3];
        for page in 1..=source.page_count() {
            let text = source.page(page).ok_or("missing extracted page")?;
            let mut rows = Vec::new();
            let mut operands = Vec::new();
            let mut start = 0;
            for line in text.split_inclusive('\n') {
                self.clause(
                    &source,
                    page,
                    start..start + line.len(),
                    &mut rows,
                    &mut operands,
                    &mut work,
                )?;
                start += line.len();
            }
            pages.push(json!({"layer":digest(text.as_bytes()),"rows":rows,"spans":operands}));
        }
        eprintln!(
            "document {key} pages={} spans={} pairs={} rejected={}",
            pages.len(),
            work[0],
            work[1],
            work[2]
        );
        serde_json::to_vec(&json!({"source":key,"model":model,"work":work,"pages":pages}))
            .map_err(err)
    }
}

fn run_classify(args: &[std::ffi::OsString]) -> Result<(), String> {
    let [checkpoint, schema_path, edition_dir, texts @ ..] = args else {
        return Err(
            "document_reader --classify CHECKPOINT PARTITIONS_JSON EDITION_DIR TEXT_FILE...".into(),
        );
    };
    if texts.is_empty() {
        return Err("missing text files to classify".into());
    }
    let dir = Path::new(checkpoint);
    let edition = Path::new(edition_dir);
    let manifest_path = edition.join("manifest.json");
    let mut manifest: Value =
        serde_json::from_slice(&fs::read(&manifest_path).map_err(err)?).map_err(err)?;
    if manifest["format"] != "native-document-v2" {
        return Err("manifest is not native-document-v2".into());
    }
    let schema: Value =
        serde_json::from_slice(&fs::read(schema_path).map_err(err)?).map_err(err)?;
    let schema_items = schema.as_array().ok_or("partitions schema must be a JSON array")?;
    if schema_items.is_empty() {
        return Err("empty partitions schema".into());
    }
    let mut tasks: Vec<(String, Vec<String>)> = Vec::with_capacity(schema_items.len());
    for item in schema_items {
        let task = item["task"]
            .as_str()
            .filter(|s| !s.trim().is_empty())
            .map(str::to_owned)
            .ok_or("missing partition task")?;
        let raw_opts = item["options"]
            .as_array()
            .ok_or("missing partition options")?;
        let mut opts = Vec::with_capacity(raw_opts.len());
        for raw in raw_opts {
            let opt = raw
                .as_str()
                .filter(|s| !s.trim().is_empty())
                .map(str::to_owned)
                .ok_or("invalid partition option")?;
            opts.push(opt);
        }
        // classified(wire_fact): a canonical partition requires at least two disjoint options
        const MIN_PARTITION_OPTIONS: usize = 2;
        if opts.len() < MIN_PARTITION_OPTIONS {
            return Err("partition task requires at least two options".into());
        }
        tasks.push((task, opts));
    }
    let device = Device::default();
    let processor = Processor::load(dir).map_err(err)?;
    let encoder = Encoder::load(dir, device.clone()).map_err(err)?;
    let head = classify::Head::load(dir, device).map_err(err)?;
    let weights_hex = hex(encoder.digest());
    let tok_hex = hex(processor.digest());
    let cfg_hex = hex(&file_digest(&dir.join("config.json")).map_err(err)?);
    if manifest["reader"]["weights"] != weights_hex
        || manifest["reader"]["tokenizer"] != tok_hex
        || manifest["reader"]["config"] != cfg_hex
    {
        return Err("checkpoint weights/tokenizer/config do not match edition manifest".into());
    }
    let part_info = json!({
        "config": cfg_hex,
        "schema": schema,
        "symmetrized": true,
        "tokenizer": tok_hex,
        "weights": weights_hex,
    });
    let part_model = digest(&serde_json::to_vec(&part_info).map_err(err)?);
    let mut part_shards: BTreeMap<String, Value> = BTreeMap::new();
    if let Some(old_pin) = manifest["partitions"].as_str() {
        let old_path = edition.join(old_pin);
        if old_path.exists() {
            let bytes = fs::read(&old_path).map_err(err)?;
            if digest(&bytes) == old_pin {
                let bundle: Value = serde_json::from_slice(&bytes).map_err(err)?;
                if bundle["format"] == "native-partitions-v1" && bundle["model"] == part_model {
                    if let Some(old) = bundle["shards"].as_object() {
                        for (source, shard) in old {
                            if shard["layer"].as_str() == Some(source.as_str()) {
                                part_shards.insert(source.clone(), shard.clone());
                            }
                        }
                    }
                    eprintln!("partition entries reused {}", part_shards.len());
                }
            }
        }
    }
    let mut newly = 0usize;
    for path in texts {
        let bytes = fs::read(path).map_err(err)?;
        let text = String::from_utf8(bytes).map_err(err)?;
        let key = digest(text.as_bytes());
        if part_shards.contains_key(&key) {
            continue;
        }
        let mut task_rows = Vec::with_capacity(tasks.len());
        for (task, opts) in &tasks {
            let opt_refs: Vec<(&str, Option<&str>)> =
                opts.iter().map(|s| (s.as_str(), None)).collect();
            let scored = head
                .classify_symmetrized(&processor, &encoder, &text, task, None, &opt_refs)
                .map_err(err)?;
            let encoded_opts: Vec<Value> = scored
                .into_iter()
                .map(|(name, logit)| json!([name, logit.to_bits()]))
                .collect();
            task_rows.push(json!({"task": task, "options": encoded_opts}));
        }
        part_shards.insert(key.clone(), json!({"layer": key, "tasks": task_rows}));
        newly += 1;
    }
    let bundle_bytes = serde_json::to_vec(&json!({
        "format": "native-partitions-v1",
        "model": part_model,
        "schema": schema,
        "shards": part_shards,
    }))
    .map_err(err)?;
    let bundle_sha = digest(&bundle_bytes);
    fs::write(edition.join(&bundle_sha), &bundle_bytes).map_err(err)?;
    manifest["partitions"] = json!(bundle_sha);
    let updated = serde_json::to_vec(&manifest).map_err(err)?;
    fs::write(edition.join("manifest.tmp"), &updated).map_err(err)?;
    fs::rename(edition.join("manifest.tmp"), &manifest_path).map_err(err)?;
    eprintln!(
        "partition bundle {bundle_sha} ({} bytes): new={} total={} manifest_pin={}",
        bundle_bytes.len(),
        newly,
        part_shards.len(),
        digest(&updated)
    );
    Ok(())
}

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if let [flag, rest @ ..] = args.as_slice() {
        if flag == "--classify" {
            return run_classify(rest);
        }
    }
    let [checkpoint, schema, output, documents @ ..] = args.as_slice() else {
        return Err(
            "document_reader CHECKPOINT SCHEMA_JSON OUTPUT_DIR [--extend OLD_MANIFEST] DOCUMENT..."
                .into(),
        );
    };
    let (previous, documents) = match documents {
        [flag, path, rest @ ..] if flag == "--extend" => (Some(Path::new(path)), rest),
        other => (None, other),
    };
    if documents.is_empty() {
        return Err("missing source documents".into());
    }
    let dir = Path::new(checkpoint);
    let out = Path::new(output);
    fs::create_dir_all(out).map_err(err)?;
    if out.join("manifest.json").exists() {
        return Err("manifest already published".into());
    }
    let schema: Value = serde_json::from_slice(&fs::read(schema).map_err(err)?).map_err(err)?;
    let mut names = Vec::<String>::new();
    let mut roles = Vec::new();
    for item in schema["relations"].as_array().ok_or("missing relations")? {
        let name = |field: &str| {
            item[field]
                .as_str()
                .filter(|x| !x.trim().is_empty())
                .ok_or("empty role")
        };
        let mut index = |field: &str| -> Result<usize, String> {
            let s = name(field)?;
            if let Some(i) = names.iter().position(|v| v == s) {
                return Ok(i);
            }
            names.push(s.to_owned());
            Ok(names.len() - 1)
        };
        roles.push(Role {
            head: index("head")?,
            tail: index("tail")?,
            relation: name("relation")?.into(),
        });
    }
    let labels = Labels::of(
        names,
        Sha256::digest(serde_json::to_vec(&schema).map_err(err)?).into(),
    )
    .map_err(err)?;
    let device = Device::default();
    let processor = Processor::load(dir).map_err(err)?;
    let encoder = Encoder::load(dir, device.clone()).map_err(err)?;
    let boundary = boundary::Head::load(dir, device.clone()).map_err(err)?;
    let attach = Head::load(dir, device).map_err(err)?;
    let info = json!({"schema":schema,"weights":hex(encoder.digest()),"tokenizer":hex(processor.digest()),"config":hex(&file_digest(&dir.join("config.json")).map_err(err)?)});
    let model = digest(&serde_json::to_vec(&info).map_err(err)?);
    let extract = Extract {
        reader: Reader {
            processor: &processor,
            encoder: &encoder,
            boundary: &boundary,
            labels: &labels,
        },
        attach,
        roles,
    };
    let mut shards = BTreeMap::new();
    if let Some(previous) = previous {
        let input: Value =
            serde_json::from_slice(&fs::read(previous).map_err(err)?).map_err(err)?;
        if input["format"] != "native-document-v2" || input["reader"] != info {
            return Err(
                "native reader, schema or checkpoint changed; rebuild all documents".into(),
            );
        }
        let root = previous.parent().ok_or("missing manifest directory")?;
        for (source, value) in input["shards"].as_object().ok_or("missing old shards")? {
            let name = value
                .as_str()
                .filter(|s| s.len() == 64 && s.bytes().all(|c| c.is_ascii_hexdigit()))
                .ok_or("invalid shard digest")?;
            let bytes = fs::read(root.join(name)).map_err(err)?;
            let row: Value = serde_json::from_slice(&bytes).map_err(err)?;
            if digest(&bytes) != name || row["source"] != *source || row["model"] != model {
                return Err("prior shard mismatch".into());
            }
            fs::write(out.join(name), bytes).map_err(err)?;
            shards.insert(source.clone(), name.to_owned());
        }
        eprintln!("document shards reused {}", shards.len());
    }
    for path in documents {
        let bytes = fs::read(path).map_err(err)?;
        let key = digest(&bytes);
        if shards.contains_key(&key) {
            continue;
        }
        let encoded = extract.document(bytes, &key, &model)?;
        let sha = digest(&encoded);
        fs::write(out.join(&sha), encoded).map_err(err)?;
        shards.insert(key, sha);
    }
    let manifest =
        serde_json::to_vec(&json!({"format":"native-document-v2","reader":info,"shards":shards}))
            .map_err(err)?;
    fs::write(out.join("manifest.tmp"), &manifest).map_err(err)?;
    fs::rename(out.join("manifest.tmp"), out.join("manifest.json")).map_err(err)?;
    eprintln!("document pin {}", digest(&manifest));
    Ok(())
}
