//! System One open-vocabulary compositional trainer & prospective evaluator.
//!
//! Runs identically on Flex CPU (`--device flex`) and CUDA GPU (`--features cuda --device cuda:0`).
//!
//! It trains on every supervision target a shard holds before `--train-cut-ns`: the slot
//! bindings and role contrasts the venues' own fields establish, the amendments, and the lessons
//! every public determination teaches about its construction's payout program. It evaluates
//! three ways, each before any update (step 0) and after every epoch:
//! - prospectively: the training families' targets that became usable in
//!   `[train-cut, eval-cut)`, read against everything known before `eval-cut`;
//! - on held-out issuer families (`--holdout-bps` of every constituting source, chosen by
//!   `--seed` before any label is read), never trained on;
//! - on held-out constructions of seen sources, likewise.
//!
//! With `--holdout-bps 0` nothing is held out: every family trains, and the prospective window
//! is the only evaluation. After every epoch the weights, both optimizers and their provenance
//! are committed to one self-checking SHA-256 checkpoint, so a run stopped at any epoch resumes
//! from its last.

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

use reading::formula::Bindings;
use reading::semantic::determination::{DeterminationCensus, Governing};
use reading::semantic::egraph::LoweredReading;
use reading::semantic::relation::{candidates, relation};
use reading::semantic::model::{count_f64, GraphEvaluation, ShardEvaluation};
use reading::semantic::shard::{CausalShard, FamilyPartition, VerifiedManifest, Window};
use reading::semantic::train::{device, prospective_family_split, SemanticTrainer};
use serde_json::{json, Value};

fn eval_json(ev: &ShardEvaluation) -> Value {
    json!({
        "choices": ev.choices,
        "mean_nll": ev.mean_nll,
        "mean_compatible_mass": ev.mean_compatible_mass,
        "top_compatible_hits": ev.top_compatible_hits,
    })
}

fn graph_eval_json(ev: &GraphEvaluation) -> Value {
    json!({
        "choices": ev.choices,
        "mean_nll": ev.mean_nll,
        "mean_compatible_mass": ev.mean_compatible_mass,
        "top_compatible_hits": ev.top_compatible_hits,
    })
}

fn census_json(c: &DeterminationCensus) -> Value {
    json!({
        "cases": c.cases,
        "without_stated_value": c.without_stated_value,
        "without_asset_unit": c.without_asset_unit,
        "without_text": c.without_text,
        "unreadable_payout": c.unreadable_payout,
        "constructions": c.constructions,
        "explained_constructions": c.explained_constructions,
        "unexplained_constructions": c.unexplained_constructions,
        "reproduced_cases": c.reproduced_cases,
        "seeded": c.seeded,
        "confirmed": c.confirmed,
        "narrowed": c.narrowed,
        "revised": c.revised,
        "after_unexplained": c.after_unexplained,
        "choices": c.choices,
        "outside_window": c.outside_window,
        "indistinct": c.indistinct,
        "open_questions": c.open_questions,
        "readings": c.readings,
        "readings_without_contrast": c.readings_without_contrast,
        "inapplicable_programs": c.inapplicable_programs,
        "with_governing_pages": c.with_governing_pages,
    })
}

fn shard_json(shard: &CausalShard) -> Value {
    json!({
        "targets_from_ns": shard.window.targets_from_ns,
        "cut_ns": shard.window.cut_ns,
        "slot_choices": shard.slot_choices.len(),
        "role_contrasts": shard.role_contrasts.len(),
        "amendment_choices": shard.amendment_choices.len(),
        "determination_choices": shard.determination_choices.len(),
        "cases": shard.cases.len(),
        "revisions": shard.revisions.len(),
        "bodies": shard.bodies.len(),
        "determinations": census_json(&shard.determination_census),
    })
}

/// One evaluation view and what the reader scores on it.
struct View {
    name: &'static str,
    shard: CausalShard,
}

fn evaluate(trainer: &SemanticTrainer, views: &[View]) -> Result<Value, String> {
    let mut out = serde_json::Map::new();
    for v in views {
        out.insert(
            v.name.to_owned(),
            json!({
                "slot_choices": eval_json(&trainer.evaluate(&v.shard)?),
                "amendments": graph_eval_json(&trainer.evaluate_amendments(&v.shard)?),
                "determinations": graph_eval_json(&trainer.evaluate_determinations(&v.shard)?),
            }),
        );
    }
    Ok(Value::Object(out))
}

fn parse_args() -> Result<(String, BTreeMap<String, String>), String> {
    let mut args = std::env::args().skip(1);
    let cmd = args
        .next()
        .ok_or("usage: train_semantic <eval|train|read> --shard DIR --reader DIR ...")?;
    if cmd != "eval" && cmd != "train" && cmd != "read" {
        return Err(format!(
            "unknown command `{cmd}` (expected `eval`, `train` or `read`)"
        ));
    }
    let mut flags = BTreeMap::new();
    while let Some(flag) = args.next() {
        let val = args
            .next()
            .ok_or_else(|| format!("missing value for `{flag}`"))?;
        if flags.insert(flag, val).is_some() {
            return Err("duplicate CLI flag".into());
        }
    }
    Ok((cmd, flags))
}

fn take_req(flags: &mut BTreeMap<String, String>, key: &str) -> Result<String, String> {
    flags
        .remove(key)
        .ok_or_else(|| format!("missing required flag `{key}`"))
}

fn write_report(path: Option<&PathBuf>, out: &Value) -> Result<(), String> {
    let pretty = serde_json::to_string_pretty(out).map_err(|e| e.to_string())?;
    if let Some(p) = path {
        fs::write(p, format!("{pretty}\n")).map_err(|e| format!("{}: {e}", p.display()))?;
    }
    println!("{pretty}");
    Ok(())
}

fn run() -> Result<(), String> {
    let (cmd, mut flags) = parse_args()?;
    let shard_dir = PathBuf::from(take_req(&mut flags, "--shard")?);
    let reader_dir = PathBuf::from(take_req(&mut flags, "--reader")?);
    let dev_name = take_req(&mut flags, "--device")?;
    let holdout_bps: u64 = take_req(&mut flags, "--holdout-bps")?
        .parse()
        .map_err(|_| "invalid --holdout-bps")?;
    let seed = take_req(&mut flags, "--seed")?;
    let weight_decay: f32 = take_req(&mut flags, "--weight-decay")?
        .parse()
        .map_err(|_| "invalid --weight-decay")?;
    let report_path = flags.remove("--report").map(PathBuf::from);
    let resume_path = flags.remove("--resume").map(PathBuf::from);

    let manifest = VerifiedManifest::open_and_verify(&shard_dir)?;
    let manifest_sha = SemanticTrainer::manifest_digest(&shard_dir)?;
    let full_cut_ns = manifest.full_exclusive_cut()?;
    let tape_names: Vec<String> = manifest.tapes.keys().cloned().collect();
    let dev = device(&dev_name)?;

    let mut trainer = match &resume_path {
        Some(ckpt) => SemanticTrainer::resume(&reader_dir, dev, ckpt, weight_decay)?.0,
        None => SemanticTrainer::new(&reader_dir, dev, weight_decay)?,
    };

    if cmd == "read" {
        return read(&mut flags, &shard_dir, manifest, &trainer, report_path.as_ref(), &dev_name);
    }

    let parse_cut = |flags: &mut BTreeMap<String, String>, key: &str| -> Result<u64, String> {
        match flags.remove(key) {
            Some(s) => s.parse().map_err(|_| format!("invalid {key}")),
            None => Ok(full_cut_ns),
        }
    };
    let (train_cut_ns, eval_cut_ns) = if cmd == "eval" {
        let cut = parse_cut(&mut flags, "--cut-ns")?;
        let from = match flags.remove("--targets-from-ns") {
            Some(s) => s.parse().map_err(|_| "invalid --targets-from-ns")?,
            None => 0,
        };
        (from, cut)
    } else {
        (
            parse_cut(&mut flags, "--train-cut-ns")?,
            parse_cut(&mut flags, "--eval-cut-ns")?,
        )
    };
    if eval_cut_ns < train_cut_ns {
        return Err("the evaluation cut precedes the training cut".into());
    }
    let split = prospective_family_split(&shard_dir, &manifest, eval_cut_ns, holdout_bps, &seed)?;

    // The evaluation views: the training families' later targets, and each held-out set whole.
    let mut views = Vec::new();
    if eval_cut_ns > train_cut_ns {
        views.push(View {
            name: "prospective",
            shard: CausalShard::load_with_manifest(
                &shard_dir,
                manifest.clone(),
                Window::between(train_cut_ns, eval_cut_ns)?,
                &split.train,
            )?,
        });
    }
    let held: [(&'static str, &Option<FamilyPartition>); 2] = [
        ("unseen_sources", &split.unseen_sources),
        ("unseen_constructions", &split.unseen_constructions),
    ];
    for (name, partition) in held {
        if let Some(partition) = partition {
            views.push(View {
                name,
                shard: CausalShard::load_with_manifest(
                    &shard_dir,
                    manifest.clone(),
                    Window::before(eval_cut_ns),
                    partition,
                )?,
            });
        }
    }
    let views_json: serde_json::Map<String, Value> = views
        .iter()
        .map(|v| (v.name.to_owned(), shard_json(&v.shard)))
        .collect();
    let split_json = json!({
        "total_sources": split.total_sources,
        "heldout_sources": split.heldout_sources,
        "total_constructions": split.total_constructions,
        "heldout_constructions": split.heldout_constructions,
    });

    if cmd == "eval" {
        if !flags.is_empty() {
            return Err(format!(
                "unexpected flags: {:?}",
                flags.keys().collect::<Vec<_>>()
            ));
        }
        let out = json!({
            "command": "eval",
            "device": dev_name,
            "tapes": tape_names,
            "targets_from_ns": train_cut_ns,
            "cut_ns": eval_cut_ns,
            "steps": trainer.lineage().steps,
            "shard_manifest_sha256": SemanticTrainer::hex_digest(&manifest_sha),
            "holdout_digest": SemanticTrainer::hex_digest(&split.holdout_digest),
            "split": split_json,
            "views": views_json,
            "scores": evaluate(&trainer, &views)?,
        });
        return write_report(report_path.as_ref(), &out);
    }

    let epochs: usize = take_req(&mut flags, "--epochs")?
        .parse()
        .map_err(|_| "invalid --epochs")?;
    let batch_choices: usize = take_req(&mut flags, "--batch-choices")?
        .parse()
        .map_err(|_| "invalid --batch-choices")?;
    let obs_stride: Option<usize> = match flags.remove("--obs-stride") {
        Some(s) => Some(s.parse().map_err(|_| "invalid --obs-stride")?),
        None => None,
    };
    let backbone_lr: f64 = take_req(&mut flags, "--backbone-lr")?
        .parse()
        .map_err(|_| "invalid --backbone-lr")?;
    let head_lr: f64 = take_req(&mut flags, "--head-lr")?
        .parse()
        .map_err(|_| "invalid --head-lr")?;
    let checkpoint_path = PathBuf::from(take_req(&mut flags, "--checkpoint")?);
    if !flags.is_empty() {
        return Err(format!(
            "unexpected flags: {:?}",
            flags.keys().collect::<Vec<_>>()
        ));
    }

    let train_shard = CausalShard::load_with_manifest(
        &shard_dir,
        manifest.clone(),
        Window::before(train_cut_ns),
        &split.train,
    )?;

    // Measure step-0 baseline BEFORE any gradient step.
    let baseline = evaluate(&trainer, &views)?;

    let mut epoch_logs = Vec::with_capacity(epochs);
    let mut checkpoint = None;
    for epoch in 0..epochs {
        let steps = trainer.train_epoch(
            &train_shard,
            epoch,
            batch_choices,
            obs_stride,
            backbone_lr,
            head_lr,
        )?;
        let mean_loss = if steps.is_empty() {
            0.0f64
        } else {
            let sum: f64 = steps.iter().map(|s| f64::from(s.loss)).sum();
            sum / count_f64(steps.len())?
        };
        let mut tasks = BTreeMap::<String, usize>::new();
        for st in &steps {
            *tasks.entry("slot_choice".into()).or_default() += st.slot_choices;
            *tasks.entry("role_contrast".into()).or_default() += st.role_contrasts;
            for (task, n) in &st.graph_choices {
                *tasks.entry(task.clone()).or_default() += n;
            }
        }
        let sha = trainer.save(
            &checkpoint_path,
            train_cut_ns,
            manifest_sha,
            split.holdout_digest,
        )?;
        checkpoint = Some(sha);
        let row = json!({
            "epoch": epoch + 1,
            "steps": trainer.lineage().steps,
            "minibatches": steps.len(),
            "train_mean_loss": mean_loss,
            "targets_by_task": tasks,
            "checkpoint_sha256": SemanticTrainer::hex_digest(&sha),
            "scores": evaluate(&trainer, &views)?,
        });
        eprintln!("{row}");
        epoch_logs.push(row);
    }

    let out = json!({
        "command": "train",
        "device": dev_name,
        "tapes": tape_names,
        "train_cut_ns": train_cut_ns,
        "eval_cut_ns": eval_cut_ns,
        "backbone_lr": backbone_lr,
        "head_lr": head_lr,
        "weight_decay": weight_decay,
        "batch_choices": batch_choices,
        "obs_stride": obs_stride,
        "shard_manifest_sha256": SemanticTrainer::hex_digest(&manifest_sha),
        "holdout_digest": SemanticTrainer::hex_digest(&split.holdout_digest),
        "checkpoint_sha256": checkpoint.as_ref().map(SemanticTrainer::hex_digest),
        "split": split_json,
        "train": shard_json(&train_shard),
        "views": views_json,
        "baseline": baseline,
        "epochs": epoch_logs,
    });
    write_report(report_path.as_ref(), &out)
}

/// Read every listing of the shard at `--cut-ns` as the reader would at tick zero: its
/// candidate programs from its issuer's constructions, the reader's weights over them, the
/// credal hypergraph they make, and that hypergraph lowered.
fn read(
    flags: &mut BTreeMap<String, String>,
    shard_dir: &std::path::Path,
    manifest: VerifiedManifest,
    trainer: &SemanticTrainer,
    report_path: Option<&PathBuf>,
    dev_name: &str,
) -> Result<(), String> {
    let cut_ns: u64 = match flags.remove("--cut-ns") {
        Some(s) => s.parse().map_err(|_| "invalid --cut-ns")?,
        None => manifest.full_exclusive_cut()?,
    };
    if !flags.is_empty() {
        return Err(format!(
            "unexpected flags: {:?}",
            flags.keys().collect::<Vec<_>>()
        ));
    }
    let shard = CausalShard::load_with_manifest(
        shard_dir,
        manifest,
        Window::before(cut_ns),
        &FamilyPartition::default(),
    )?;
    let (listings, census) = candidates(
        &shard.texts,
        &shard.bodies,
        &shard.slot_sites,
        &Governing {
            documents: &shard.documents,
            index: &shard.governing,
        },
        &shard.determination_programs,
    )?;
    let mut weights = Vec::with_capacity(listings.len());
    for l in &listings {
        weights.push(if l.alternatives.len() == 1 {
            vec![1.0f32]
        } else {
            trainer
                .model
                .score_alternatives(&trainer.processor, &shard.bodies, &l.alternatives)?
        });
    }
    let reader_version = format!(
        "system-one steps {} from {}",
        trainer.lineage().steps,
        SemanticTrainer::hex_digest(&trainer.lineage().initial_weights)
    );
    let graph = relation(&listings, &weights, &reader_version)?;
    let lowered = graph.lower_joint_relation(&[], &Bindings::new())?;
    let (mut collapsed, mut competing) = (0usize, 0usize);
    for r in &lowered.readings {
        match r {
            LoweredReading::Collapsed { .. } => collapsed += 1,
            LoweredReading::Competing { .. } => competing += 1,
        }
    }
    let shared = lowered
        .coordinate_classes
        .values()
        .filter(|members| members.len() > 1)
        .count();
    let out = json!({
        "command": "read",
        "device": dev_name,
        "cut_ns": cut_ns,
        "steps": trainer.lineage().steps,
        "reader": reader_version,
        "determinations": census_json(&shard.determination_census),
        "listings": {
            "total": census.listings,
            "without_source": census.without_source,
            "without_candidates": census.without_candidates,
            "single": census.single,
            "competing": census.competing,
            "with_governing_pages": census.with_governing_pages,
        },
        "relation": {
            "digest": SemanticTrainer::hex_digest(&graph.canonical_digest()?),
            "readings": lowered.readings.len(),
            "collapsed": collapsed,
            "competing": competing,
            "shared_coordinates": shared,
        },
    });
    write_report(report_path, &out)
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("train_semantic: {why}");
            ExitCode::FAILURE
        }
    }
}
