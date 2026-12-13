//! System One open-vocabulary compositional trainer & prospective evaluator.
//!
//! Runs identically on Flex CPU (`--device flex`) and CUDA GPU (`--features cuda --device cuda:0`).
//! Evaluates step-0 zero-shot baseline BEFORE any optimizer update, trains strictly on
//! `usable_from.seq < train_cut` over non-heldout source/construction families, evaluates
//! prospectively on held-out issuer families and held-out constructions at `eval_cut`,
//! and commits weights + optimizer state + provenance to a self-checking SHA-256 checkpoint.

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

use reading::semantic::model::{GraphEvaluation, ShardEvaluation};
use reading::semantic::shard::{CausalShard, VerifiedManifest};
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

fn parse_args() -> Result<(String, BTreeMap<String, String>), String> {
    let mut args = std::env::args().skip(1);
    let cmd = args
        .next()
        .ok_or("usage: train_semantic <eval|train> --shard DIR --reader DIR ...")?;
    if cmd != "eval" && cmd != "train" {
        return Err(format!(
            "unknown command `{cmd}` (expected `eval` or `train`)"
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
    let default_cut_ns = manifest.full_exclusive_cut()?;
    let tape_names: Vec<String> = manifest.tapes.keys().cloned().collect();
    let dev = device(&dev_name)?;

    let mut trainer = match &resume_path {
        Some(ckpt) => SemanticTrainer::resume(&reader_dir, dev, ckpt, weight_decay)?.0,
        None => SemanticTrainer::new(&reader_dir, dev, weight_decay)?,
    };

    if cmd == "eval" {
        let cut_ns: u64 = match flags.remove("--cut-ns") {
            Some(s) => s.parse().map_err(|_| "invalid --cut-ns")?,
            None => default_cut_ns,
        };
        if !flags.is_empty() {
            return Err(format!(
                "unexpected flags: {:?}",
                flags.keys().collect::<Vec<_>>()
            ));
        }
        let split = prospective_family_split(&shard_dir, &manifest, cut_ns, holdout_bps, &seed)?;
        let unseen_src = CausalShard::load_with_manifest(
            &shard_dir,
            manifest.clone(),
            cut_ns,
            &split.unseen_sources,
            None,
        )?;
        let unseen_con = CausalShard::load_with_manifest(
            &shard_dir,
            manifest,
            cut_ns,
            &split.unseen_constructions,
            None,
        )?;
        let ev_src = trainer.evaluate(&unseen_src)?;
        let ev_con = trainer.evaluate(&unseen_con)?;
        let ev_src_amend = trainer.evaluate_amendments(&unseen_src)?;
        let out = json!({
            "command": "eval",
            "device": dev_name,
            "tapes": tape_names,
            "cut_ns": cut_ns,
            "steps": trainer.lineage().steps,
            "shard_manifest_sha256": SemanticTrainer::hex_digest(&manifest_sha),
            "holdout_digest": SemanticTrainer::hex_digest(&split.holdout_digest),
            "split": {
                "total_sources": split.total_sources,
                "heldout_sources": split.heldout_sources,
                "total_constructions": split.total_constructions,
                "heldout_constructions": split.heldout_constructions,
            },
            "unseen_sources": eval_json(&ev_src),
            "unseen_source_amendments": graph_eval_json(&ev_src_amend),
            "unseen_constructions": eval_json(&ev_con),
        });
        let pretty = serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?;
        if let Some(p) = report_path {
            fs::write(&p, format!("{pretty}\n")).map_err(|e| format!("{}: {e}", p.display()))?;
        }
        println!("{pretty}");
        return Ok(());
    }

    let train_cut_ns: u64 = match flags.remove("--train-cut-ns") {
        Some(s) => s.parse().map_err(|_| "invalid --train-cut-ns")?,
        None => default_cut_ns,
    };
    let eval_cut_ns: u64 = match flags.remove("--eval-cut-ns") {
        Some(s) => s.parse().map_err(|_| "invalid --eval-cut-ns")?,
        None => default_cut_ns,
    };
    if eval_cut_ns < train_cut_ns {
        return Err("--eval-cut-ns must be >= --train-cut-ns".into());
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

    let split = prospective_family_split(&shard_dir, &manifest, eval_cut_ns, holdout_bps, &seed)?;
    let train_shard = CausalShard::load_with_manifest(
        &shard_dir,
        manifest.clone(),
        train_cut_ns,
        &split.train,
        None,
    )?;
    let unseen_src = CausalShard::load_with_manifest(
        &shard_dir,
        manifest.clone(),
        eval_cut_ns,
        &split.unseen_sources,
        None,
    )?;
    let unseen_con = CausalShard::load_with_manifest(
        &shard_dir,
        manifest,
        eval_cut_ns,
        &split.unseen_constructions,
        None,
    )?;

    // Measure step-0 baseline BEFORE any gradient step.
    let before_src = trainer.evaluate(&unseen_src)?;
    let before_src_amend = trainer.evaluate_amendments(&unseen_src)?;
    let before_con = trainer.evaluate(&unseen_con)?;

    let mut epoch_logs = Vec::with_capacity(epochs);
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
            0.0f32
        } else {
            let sum: f32 = steps.iter().map(|s| s.loss).sum();
            let denom = u16::try_from(steps.len()).map_err(|_| "epoch step count overflow")?;
            sum / f32::from(denom)
        };
        let ev_src = trainer.evaluate(&unseen_src)?;
        let ev_src_amend = trainer.evaluate_amendments(&unseen_src)?;
        let ev_con = trainer.evaluate(&unseen_con)?;
        let row = json!({
            "epoch": epoch + 1,
            "steps": trainer.lineage().steps,
            "minibatches": steps.len(),
            "train_mean_loss": mean_loss,
            "unseen_sources": eval_json(&ev_src),
            "unseen_source_amendments": graph_eval_json(&ev_src_amend),
            "unseen_constructions": eval_json(&ev_con),
        });
        eprintln!("{row}");
        epoch_logs.push(row);
    }

    let ckpt_sha = trainer.save(
        &checkpoint_path,
        train_cut_ns,
        manifest_sha,
        split.holdout_digest,
    )?;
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
        "checkpoint_sha256": SemanticTrainer::hex_digest(&ckpt_sha),
        "split": {
            "total_sources": split.total_sources,
            "heldout_sources": split.heldout_sources,
            "total_constructions": split.total_constructions,
            "heldout_constructions": split.heldout_constructions,
            "train_choices": train_shard.slot_choices.len(),
            "train_role_contrasts": train_shard.role_contrasts.len(),
            "train_amendment_choices": train_shard.amendment_choices.len(),
            "train_cases": train_shard.cases.len(),
            "train_revisions": train_shard.revisions.len(),
            "unseen_source_choices": unseen_src.slot_choices.len(),
            "unseen_construction_choices": unseen_con.slot_choices.len(),
        },
        "baseline": {
            "unseen_sources": eval_json(&before_src),
            "unseen_source_amendments": graph_eval_json(&before_src_amend),
            "unseen_constructions": eval_json(&before_con),
        },
        "epochs": epoch_logs,
    });
    let pretty = serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?;
    if let Some(p) = report_path {
        fs::write(&p, format!("{pretty}\n")).map_err(|e| format!("{}: {e}", p.display()))?;
    }
    println!("{pretty}");
    Ok(())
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
