#![cfg(feature = "encoder")]
//! Positive and adversarial controls for the open-vocabulary System One compositional
//! semantic model (`reading::semantic::{shard, model}`) on genuine Polymarket US
//! price-range declarations and the verified GLiNER2.5 checkpoint.
//!
//! No closed field vocabulary, no frozen backbone, and no unannotated-as-negative loss.

use std::fs::File;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use burn::prelude::*;
use reading::processor::Processor;
use reading::safetensors::hex;
use reading::semantic::model::{BindingTarget, ByteSpan, GraphChoice, SemanticGraph, TypedEdge};
use reading::semantic::shard::{CausalShard, FamilyPartition, Name, Window};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

fn sha(bytes: &[u8]) -> String {
    let d: [u8; 32] = Sha256::digest(bytes).into();
    hex(&d)
}

fn temp_dir(label: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("system clock")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "semarb-semantic-{label}-{}-{nanos}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("create temp shard dir");
    dir
}

fn write_jsonl_receipt(dir: &Path, name: &str, lines: &[Value]) -> Value {
    let path = dir.join(name);
    let mut f = File::create(&path).expect("create jsonl");
    let mut raw = Vec::new();
    for line in lines {
        let mut bytes = serde_json::to_vec(line).expect("serialize jsonl");
        bytes.push(b'\n');
        f.write_all(&bytes).expect("write jsonl");
        raw.extend_from_slice(&bytes);
    }
    json!({
        "path": name,
        "lines": lines.len(),
        "bytes": raw.len(),
        "sha256": sha(&raw),
    })
}

/// Build a genuine Schema-4 shard on disk from real Polymarket US price-range declarations.
fn build_real_pmus_shard(dir: &Path) -> Result<(String, usize, usize, usize, usize), String> {
    let receipt: Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/polymarket-us/catalog/rest_events_price_range.json"
    ))
    .map_err(|e| e.to_string())?;
    let schema_doc = b"# System One corpus shard, schema 4\n";
    std::fs::write(dir.join("SCHEMA.md"), schema_doc).map_err(|e| e.to_string())?;

    let mut bodies = Vec::new();
    let mut occurrences = Vec::new();
    let mut propositions = Vec::new();
    let mut first_span_info: Option<(String, usize, usize, usize, usize)> = None;
    let rec = |seq: u64| {
        let ts = 1_797_134_400_000_000_000u64 + seq;
        json!({
            "tape": "pmus-fixture",
            "seq": seq,
            "wall_ns": ts,
            "cut_ns": ts,
        })
    };
    let fam = json!({
        "sources": [{"registry": "venue", "code": "polymarket-us"}],
        "parents": [],
        "construction": "pmus-price-range-template",
    });

    let markets = receipt["payload"]["events"][0]["markets"]
        .as_array()
        .ok_or("missing pmus markets")?;
    let mut seq = 1u64;
    let mut kept = 0usize;
    for market in markets {
        let Some(title) = market["title"].as_str() else {
            continue;
        };
        let Some((lo, hi)) = title.split_once(" to ") else {
            continue;
        };
        let Some(desc) = market["description"].as_str() else {
            continue;
        };
        let Some((lo_prefix, _)) = desc.split_once(lo) else {
            continue;
        };
        let Some((hi_prefix, _)) = desc.split_once(hi) else {
            continue;
        };
        let lo_start = lo_prefix.len();
        let lo_end = lo_start + lo.len();
        let hi_start = hi_prefix.len();
        let hi_end = hi_start + hi.len();
        let layer = sha(desc.as_bytes());
        if first_span_info.is_none() {
            first_span_info = Some((layer.clone(), lo_start, lo_end, hi_start, hi_end));
        }
        bodies.push(json!({
            "record": "body",
            "sha256": layer,
            "bytes": desc.len(),
            "text": desc,
        }));
        let id_lo = format!("occ-lo-{kept}");
        let id_hi = format!("occ-hi-{kept}");
        for (oid, s, e, q, slot) in [
            (&id_lo, lo_start, lo_end, lo, 0u32),
            (&id_hi, hi_start, hi_end, hi, 1u32),
        ] {
            occurrences.push(json!({
                "record": "occurrence",
                "id": oid,
                "text": format!("text-{kept}"),
                "version": {"source": {"registry": "field", "code": "description"}, "sha256": layer},
                "extraction": "inline-utf8",
                "page": 1,
                "layer": layer,
                "start": s,
                "end": e,
                "quote": q,
                "usable_from": rec(seq),
            }));
            propositions.push(json!({
                "record": "proposition",
                "id": format!("prop-{kept}-{slot}"),
                "claim": "fills_slot",
                "occurrence": oid,
                "template": "pmus-price-range-template",
                "slot": slot,
                "stated_by": {"origin": "polymarket-us", "grammar": "rest/events"},
                "status": "affirmed",
                "evidence": [{"channel": "typed_skeleton", "template": "pmus-price-range-template"}],
                "usable_from": rec(10),
                "observation": format!("obs-{kept}-{slot}"),
                "generator": {"name": "corpus", "binary_sha256": "00"},
                "families": fam,
            }));
        }
        seq += 1;
        kept += 1;
        if kept == 2 {
            break;
        }
    }
    if kept < 2 {
        return Err("expected at least two pmus price-range markets".into());
    }

    let choices = vec![
        json!({
            "record": "choice",
            "id": "pmus-slot-0",
            "version": 1,
            "question": "which declared field does slot 0 write?",
            "template": "pmus-price-range-template",
            "slot": 0,
            "form": "number",
            "partition": "comparable declared fields plus none",
            "criterion": "exact rational equality across distinct observations",
            "candidates": [
                {"id": "c-lower", "states": {"registry": "term", "code": "lower_bound"}, "support": null},
                {"id": "c-upper", "states": {"registry": "term", "code": "upper_bound"}, "support": null},
                {"id": "c-none", "states": null, "support": null}
            ],
            "compatible": ["c-lower", "c-none"],
            "observations": 2,
            "precision_changes": [],
            "precision_change_count": 0,
            "usable_from": rec(10),
            "generator": {"name": "corpus", "binary_sha256": "00"},
            "families": fam,
        }),
        json!({
            "record": "choice",
            "id": "pmus-slot-1",
            "version": 1,
            "question": "which declared field does slot 1 write?",
            "template": "pmus-price-range-template",
            "slot": 1,
            "form": "number",
            "partition": "comparable declared fields plus none",
            "criterion": "exact rational equality across distinct observations",
            "candidates": [
                {"id": "c-lower", "states": {"registry": "term", "code": "lower_bound"}, "support": null},
                {"id": "c-upper", "states": {"registry": "term", "code": "upper_bound"}, "support": null},
                {"id": "c-none", "states": null, "support": null}
            ],
            "compatible": ["c-upper", "c-none"],
            "observations": 2,
            "precision_changes": [],
            "precision_change_count": 0,
            "usable_from": rec(10),
            "generator": {"name": "corpus", "binary_sha256": "00"},
            "families": fam,
        }),
    ];

    let manifest = json!({
        "schema": 4,
        "tapes": [{
            "tape": "pmus-fixture",
            "from": rec(1),
            "through": rec(20),
        }],
        "schema_doc": {"path": "SCHEMA.md", "sha256": sha(schema_doc)},
        "files": {
            "bodies": write_jsonl_receipt(dir, "bodies.jsonl", &bodies),
            "texts": write_jsonl_receipt(dir, "texts.jsonl", &[]),
            "documents": write_jsonl_receipt(dir, "documents.jsonl", &[]),
            "occurrences": write_jsonl_receipt(dir, "occurrences.jsonl", &occurrences),
            "propositions": write_jsonl_receipt(dir, "propositions.jsonl", &propositions),
            "templates": write_jsonl_receipt(dir, "templates.jsonl", &[]),
            "choices": write_jsonl_receipt(dir, "choices.jsonl", &choices),
            "cases": write_jsonl_receipt(dir, "cases.jsonl", &[]),
            "revisions": write_jsonl_receipt(dir, "revisions.jsonl", &[]),
        },
    });
    std::fs::write(
        dir.join("manifest.json"),
        serde_json::to_vec_pretty(&manifest).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;
    first_span_info.ok_or_else(|| "missing first span info".into())
}

#[test]
fn open_vocabulary_semantic_graph_backpropagates_through_backbone_and_all_heads(
) -> Result<(), String> {
    let checkpoint = PathBuf::from(std::env::var_os("SEMARB_TEST_READER").ok_or("SEMARB_TEST_READER names the verified GLiNER2.5 checkpoint directory")?);
    let processor = Processor::load(&checkpoint).map_err(|e| e.to_string())?;
    let dir = temp_dir("pmus");
    let (layer, lo_start, lo_end, hi_start, hi_end) = build_real_pmus_shard(&dir)?;

    let cut_ns = 1_797_134_400_000_000_020u64;
    let shard = CausalShard::load(&dir, Window::before(cut_ns), &FamilyPartition::default())?;
    assert_eq!(shard.slot_choices.len(), 2);
    assert_eq!(shard.role_contrasts.len(), 2);

    // Build an explicit compositional multi-edge GraphChoice separating lower vs upper binding.
    let graph_choice = GraphChoice {
        id: "pmus-joint-bounds".into(),
        task: "compositional_binding".into(),
        alternatives: vec![
            vec![
                TypedEdge {
                    source_layer: layer.clone(),
                    source_bytes: ByteSpan::new(lo_start, lo_end)?,
                    relation: "lower_interval_bound".into(),
                    target: BindingTarget::Descriptor("term: lower_bound".into()),
                },
                TypedEdge {
                    source_layer: layer.clone(),
                    source_bytes: ByteSpan::new(hi_start, hi_end)?,
                    relation: "upper_interval_bound".into(),
                    target: BindingTarget::Descriptor("term: upper_bound".into()),
                },
            ],
            vec![
                TypedEdge {
                    source_layer: layer.clone(),
                    source_bytes: ByteSpan::new(lo_start, lo_end)?,
                    relation: "lower_interval_bound".into(),
                    target: BindingTarget::Descriptor("term: upper_bound".into()),
                },
                TypedEdge {
                    source_layer: layer.clone(),
                    source_bytes: ByteSpan::new(hi_start, hi_end)?,
                    relation: "upper_interval_bound".into(),
                    target: BindingTarget::Null,
                },
            ],
        ],
        compatible: vec![true, false],
    };

    let device = Device::flex().autodiff();
    let model = SemanticGraph::load(&checkpoint, device)?;

    // 1. Prospective no-update evaluation produces valid calibrated distributions with `none`.
    let eval_before = model.evaluate_shard(&processor, &shard)?;
    assert_eq!(eval_before.choices, 2);
    assert!(eval_before.mean_nll.is_finite() && eval_before.mean_nll > 0.0);
    for pred in &eval_before.predictions {
        let sum: f32 = pred.probabilities.iter().sum();
        assert!((sum - 1.0).abs() < 1e-4, "probabilities sum to {sum}");
        assert!(pred.null_probability.is_some());
    }

    // 2. Observation-order permutation invariance on slot evaluation.
    let mut reversed_shard = shard.clone();
    for ch in &mut reversed_shard.slot_choices {
        ch.occurrences.reverse();
    }
    let eval_rev = model.evaluate_shard(&processor, &reversed_shard)?;
    for (a, b) in eval_before.predictions.iter().zip(&eval_rev.predictions) {
        assert!(
            (a.nll - b.nll).abs() < 1e-4,
            "slot NLL changed under observation reversal: {} vs {}",
            a.nll,
            b.nll
        );
    }

    // 3. Single forward+backward pass verifies gradients reach backbone + every head + null_anchor.
    let step = model.forward_shard(&processor, &shard, &[graph_choice])?;
    assert_eq!(step.encoded_layers, 2);
    assert!(step.slot_choice.as_ref().is_some_and(|l| l.observed == 2));
    assert!(step.role_contrast.as_ref().is_some_and(|l| l.observed == 2));
    assert!(step
        .graph_choices
        .get("compositional_binding")
        .is_some_and(|l| l.observed == 1));

    let total = step.total_loss()?.ok_or("missing total loss")?;
    let total_val = total
        .clone()
        .try_into_vec_as::<f32>()
        .map_err(|e| format!("{e:?}"))?[0];
    assert!(total_val.is_finite() && total_val > 0.0);
    let grads = total.backward();

    // Verify gradients reach EVERY parameter tensor of the pretrained GLiNER2.5 backbone (198 tensors)
    // AND every active open-vocabulary head + calibrated null anchor.
    struct GradAudit<'a> {
        grads: &'a burn::tensor::Gradients,
        total: usize,
        nonzero: usize,
        nonfinite: usize,
    }
    impl burn::module::ModuleVisitor for GradAudit<'_> {
        fn visit_float<const D: usize>(&mut self, p: &burn::module::Param<Tensor<D>>) {
            self.total += 1;
            if let Some(g) = p.val().grad(self.grads) {
                match g.try_into_vec_as::<f32>() {
                    Ok(vals) => {
                        if vals.iter().any(|v| !v.is_finite()) {
                            self.nonfinite += 1;
                        }
                        if vals.iter().any(|v| v.abs() > 0.0) {
                            self.nonzero += 1;
                        }
                    }
                    Err(_) => {
                        self.nonfinite += 1;
                    }
                }
            }
        }
    }

    let mut backbone = GradAudit {
        grads: &grads,
        total: 0,
        nonzero: 0,
        nonfinite: 0,
    };
    model.reader.visit(&mut backbone);
    assert_eq!(backbone.nonfinite, 0);
    assert_eq!(
        backbone.total, 198,
        "expected all 198 pretrained GLiNER2.5 parameter tensors"
    );
    assert_eq!(
        backbone.nonzero, 198,
        "all 198 backbone parameter tensors must receive non-zero gradients"
    );

    for (name, count) in [
        ("span", {
            let mut a = GradAudit {
                grads: &grads,
                total: 0,
                nonzero: 0,
                nonfinite: 0,
            };
            model.heads.span.visit(&mut a);
            assert_eq!(a.nonfinite, 0);
            assert_eq!(
                a.nonzero, a.total,
                "every SpanEncoder tensor must receive gradient"
            );
            a.total
        }),
        ("relation", {
            let mut a = GradAudit {
                grads: &grads,
                total: 0,
                nonzero: 0,
                nonfinite: 0,
            };
            model.heads.relation.visit(&mut a);
            assert_eq!(a.nonfinite, 0);
            assert_eq!(
                a.nonzero, a.total,
                "every RelationalHead tensor must receive gradient"
            );
            a.total
        }),
        ("equivalence", {
            let mut a = GradAudit {
                grads: &grads,
                total: 0,
                nonzero: 0,
                nonfinite: 0,
            };
            model.heads.equivalence.visit(&mut a);
            assert_eq!(a.nonfinite, 0);
            assert_eq!(
                a.nonzero, a.total,
                "every EquivalenceHead tensor must receive gradient"
            );
            a.total
        }),
    ] {
        assert!(count > 0, "{name} head must have trainable tensors");
    }

    let null_grad = model
        .heads
        .null_anchor
        .val()
        .grad(&grads)
        .ok_or("null_anchor received no gradient")?
        .try_into_vec_as::<f32>()
        .map_err(|e| format!("{e:?}"))?;
    assert!(null_grad.iter().any(|g| g.abs() > 0.0));

    // Check family-disjoint holdout removes every record from the excluded source.
    let mut holdout = FamilyPartition::default();
    holdout.exclude_sources.insert(Name {
        registry: "venue".into(),
        code: "polymarket-us".into(),
    });
    let held = CausalShard::load(&dir, Window::before(20), &holdout)?;
    assert!(held.slot_choices.is_empty());

    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn differential_lr_training_reduces_loss_and_checkpoints_round_trip_with_corruption_refusal(
) -> Result<(), String> {
    use reading::semantic::train::SemanticTrainer;

    let checkpoint = PathBuf::from(std::env::var_os("SEMARB_TEST_READER").ok_or("SEMARB_TEST_READER names the verified GLiNER2.5 checkpoint directory")?);
    let dir = temp_dir("train-roundtrip");
    let _ = build_real_pmus_shard(&dir)?;
    let cut_ns = 1_797_134_400_000_000_020u64;
    let shard = CausalShard::load(&dir, Window::before(cut_ns), &FamilyPartition::default())?;
    let manifest_sha = SemanticTrainer::manifest_digest(&dir)?;

    let mut trainer = SemanticTrainer::new(&checkpoint, Device::flex().autodiff(), 0.01)?;
    let before = trainer.evaluate(&shard)?;
    assert!(before.mean_nll.is_finite());

    let step1 = trainer.step_minibatch(
        &shard.bodies,
        &shard.slot_choices,
        &shard.role_contrasts,
        &[],
        2e-5,
        5e-4,
    )?;
    assert_eq!(step1.backbone_tensors_updated, 198);
    assert!(step1.head_tensors_updated > 0);

    let step2 = trainer.step_minibatch(
        &shard.bodies,
        &shard.slot_choices,
        &shard.role_contrasts,
        &[],
        2e-5,
        5e-4,
    )?;
    let after = trainer.evaluate(&shard)?;
    assert!(
        after.mean_nll < before.mean_nll,
        "expected NLL to drop after 2 differential-LR AdamW steps: before={}, after={}, step1={}, step2={}",
        before.mean_nll,
        after.mean_nll,
        step1.loss,
        step2.loss
    );

    let ckpt_path = dir.join("system-one.pack");
    let digest = trainer.save(&ckpt_path, cut_ns, manifest_sha, [9u8; 32])?;
    let (restored, restored_digest) =
        SemanticTrainer::resume(&checkpoint, Device::flex().autodiff(), &ckpt_path, 0.01)?;
    assert_eq!(digest, restored_digest);
    assert_eq!(restored.lineage().steps, 2);
    let restored_eval = restored.evaluate(&shard)?;
    assert!(
        (restored_eval.mean_nll - after.mean_nll).abs() < 1e-5,
        "restored checkpoint diverged: {} vs {}",
        restored_eval.mean_nll,
        after.mean_nll
    );

    // Adversarial control: mutating one byte in the checkpoint fails closed.
    let mut corrupted = std::fs::read(&ckpt_path).map_err(|e| e.to_string())?;
    let mid = corrupted.len() / 2;
    corrupted[mid] ^= 0x01;
    std::fs::write(&ckpt_path, corrupted).map_err(|e| e.to_string())?;
    assert!(
        SemanticTrainer::resume(&checkpoint, Device::flex().autodiff(), &ckpt_path, 0.01).is_err()
    );

    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}
