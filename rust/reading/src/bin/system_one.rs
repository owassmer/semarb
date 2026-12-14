//! System One over a corpus shard: what its compiled programs and relations reproduce, what the
//! reader reads at tick zero, and how the reader scores. It trains nothing: the reader trains in
//! the one step that trains everything (`ACCEPTANCE.md` E1).
//!
//! - `census`: every construction's programs from its determinations, every listing read against
//!   its issuer's programs, the credal hypergraph of those readings lowered, and every joint
//!   factor held to the determinations of its claims (`ACCEPTANCE.md` D4). No model is read.
//! - `read`: the same relation with the reader's weights over each listing's candidate programs.
//! - `eval`: the reader's scores on the prospective window and the held-out families, before
//!   `--cut-ns`.
//!
//! Runs on Flex CPU (`--device flex`) and CUDA GPU (`--features cuda --device cuda:0`).

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

use exact::num::Q;
use reading::formula::Bindings;
use reading::quantity::quantity;
use reading::semantic::determination::{DeterminationCensus, Governing};
use reading::semantic::egraph::{ClaimKey, LoweredJointRelation, LoweredReading, Unlowered};
use reading::semantic::relation::{
    all_factors, candidates, check_factors, observation_counts, relation, ListingCandidates,
    RelationCensus,
};
use reading::semantic::model::{GraphEvaluation, ShardEvaluation};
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
        .ok_or("usage: system_one <census|read|eval> --shard DIR ...")?;
    if cmd != "census" && cmd != "eval" && cmd != "read" {
        return Err(format!(
            "unknown command `{cmd}` (expected `census`, `read` or `eval`)"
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
    let report_path = flags.remove("--report").map(PathBuf::from);
    let manifest = VerifiedManifest::open_and_verify(&shard_dir)?;
    let cut_ns: u64 = match flags.remove("--cut-ns") {
        Some(s) => s.parse().map_err(|_| "invalid --cut-ns")?,
        None => manifest.full_exclusive_cut()?,
    };
    if cmd == "census" {
        no_more(&flags)?;
        return census(&shard_dir, manifest, cut_ns, report_path.as_ref());
    }
    let reader_dir = PathBuf::from(take_req(&mut flags, "--reader")?);
    let dev_name = take_req(&mut flags, "--device")?;
    let dev = device(&dev_name)?;
    // Nothing trains here, so no weight decay applies.
    let trainer = match flags.remove("--resume").map(PathBuf::from) {
        Some(ckpt) => SemanticTrainer::resume(&reader_dir, dev, &ckpt, 0.0)?.0,
        None => SemanticTrainer::new(&reader_dir, dev, 0.0)?,
    };
    if cmd == "read" {
        no_more(&flags)?;
        return read(&shard_dir, manifest, cut_ns, &trainer, report_path.as_ref(), &dev_name);
    }
    let holdout_bps: u64 = take_req(&mut flags, "--holdout-bps")?
        .parse()
        .map_err(|_| "invalid --holdout-bps")?;
    let seed = take_req(&mut flags, "--seed")?;
    let targets_from_ns: u64 = match flags.remove("--targets-from-ns") {
        Some(s) => s.parse().map_err(|_| "invalid --targets-from-ns")?,
        None => 0,
    };
    no_more(&flags)?;
    if cut_ns < targets_from_ns {
        return Err("the cut precedes the first target".into());
    }
    let manifest_sha = SemanticTrainer::manifest_digest(&shard_dir)?;
    let tape_names: Vec<String> = manifest.tapes.keys().cloned().collect();
    let split = prospective_family_split(&shard_dir, &manifest, cut_ns, holdout_bps, &seed)?;
    // The evaluation views: the training families' later targets, and each held-out set whole.
    let mut views = Vec::new();
    if cut_ns > targets_from_ns {
        views.push(View {
            name: "prospective",
            shard: CausalShard::load_with_manifest(
                &shard_dir,
                manifest.clone(),
                Window::between(targets_from_ns, cut_ns)?,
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
                    Window::before(cut_ns),
                    partition,
                )?,
            });
        }
    }
    let views_json: serde_json::Map<String, Value> = views
        .iter()
        .map(|v| (v.name.to_owned(), shard_json(&v.shard)))
        .collect();
    let out = json!({
        "command": "eval",
        "device": dev_name,
        "tapes": tape_names,
        "targets_from_ns": targets_from_ns,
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
        "views": views_json,
        "scores": evaluate(&trainer, &views)?,
    });
    write_report(report_path.as_ref(), &out)
}

fn no_more(flags: &BTreeMap<String, String>) -> Result<(), String> {
    if flags.is_empty() {
        return Ok(());
    }
    Err(format!(
        "unexpected flags: {:?}",
        flags.keys().collect::<Vec<_>>()
    ))
}

/// What one contract of each determined listing of the shard paid, in its payout asset.
fn paid(shard: &CausalShard) -> BTreeMap<ClaimKey, Q> {
    let mut out = BTreeMap::new();
    for case in &shard.cases {
        let (Some(payout), Some(scale)) = (quantity(&case.payout), quantity(&case.unit_scale)) else {
            continue;
        };
        out.insert(
            ClaimKey {
                registry: case.listing.registry.clone(),
                code: case.listing.code.clone(),
            },
            payout.mul(&scale),
        );
    }
    out
}

/// The relation a shard's listings make, read with `weights`, lowered, and held to every
/// determination of the claims each of its factors couples.
fn relation_json(
    listings: &[ListingCandidates],
    census: &RelationCensus,
    weights: &[Vec<f32>],
    version: &str,
    shard: &CausalShard,
) -> Result<Value, String> {
    let counts = observation_counts(&shard.cases, &shard.texts)?;
    let graph = relation(listings, weights, version, &counts)?;
    let lowered: LoweredJointRelation = graph.lower_joint_relation(&[], &Bindings::new())?;
    let (mut collapsed, mut competing) = (0usize, 0usize);
    for c in &lowered.claims {
        match c.reading {
            LoweredReading::Collapsed { .. } => collapsed += 1,
            LoweredReading::Competing { .. } => competing += 1,
        }
    }
    let shared = lowered
        .coordinate_classes
        .values()
        .filter(|members| members.len() > 1)
        .count();
    let mut unlowered = BTreeMap::<String, usize>::new();
    for (_, why) in &lowered.unlowered {
        let key = match why {
            Unlowered::WordObservation => "word observation".to_owned(),
            Unlowered::ForeignInput(_) => "foreign input".to_owned(),
            Unlowered::UnwrittenSlot(_) => "unwritten slot".to_owned(),
            Unlowered::NotPiecewise(why) => format!("not piecewise: {why}"),
            Unlowered::OneOutcome => "one outcome".to_owned(),
        };
        *unlowered.entry(key).or_default() += 1;
    }
    let mut kinds = BTreeMap::<String, (u64, u64)>::new();
    for ((_, registry), c) in &counts {
        let entry = kinds.entry(registry.clone()).or_default();
        entry.0 += c.pairs;
        entry.1 += c.disagreements;
    }
    let paid = paid(shard);
    let certified = check_factors(&lowered.factors, &paid);
    let credal = check_factors(&lowered.credal_factors, &paid);
    let factor_claims: usize = all_factors(&lowered).map(|f| f.claims.len()).sum();
    let example = |v: &[(Vec<ClaimKey>, Vec<Q>)]| -> Value {
        v.iter()
            .take(EXAMPLES)
            .map(|(claims, paid)| {
                json!({
                    "claims": claims.iter().map(|c| format!("{} {}", c.registry, c.code)).collect::<Vec<_>>(),
                    "paid": paid.iter().map(reading::semantic::determination::number_text).collect::<Vec<_>>(),
                })
            })
            .collect()
    };
    Ok(json!({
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
            "claims": lowered.claims.len(),
            "collapsed": collapsed,
            "competing": competing,
            "shared_certified_observations": shared,
            "certified_factors": lowered.factors.len(),
            "credal_factors": lowered.credal_factors.len(),
            "claims_in_factors": factor_claims,
            "unlowered": unlowered,
            "observation_pairs_by_parent_kind": kinds.into_iter().map(|(k, (p, d))| (k, json!({"pairs": p, "disagreements": d}))).collect::<serde_json::Map<_, _>>(),
        },
        "reproduction": {
            "certified_factors_checked": certified.checked,
            "certified_violations": certified.violations.len(),
            "certified_violation_examples": example(&certified.violations),
            "credal_factors_checked": credal.checked,
            "credal_violations": credal.violations.len(),
            "credal_violation_examples": example(&credal.violations),
        },
    }))
}

// classified(objective_output): how many violations a report names whole; the count is always whole
const EXAMPLES: usize = 20;

/// Every construction's programs from its determinations, every listing read against its
/// issuer's programs with no reader weighing them, and every factor held to its claims'
/// determinations (`ACCEPTANCE.md` D4).
fn census(
    shard_dir: &std::path::Path,
    manifest: VerifiedManifest,
    cut_ns: u64,
    report_path: Option<&PathBuf>,
) -> Result<(), String> {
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
    // With no reader, each listing's candidates weigh alike; a collapsed reading does not depend
    // on its weights, and a competing one stays out of every certified factor.
    let weights: Vec<Vec<f32>> = listings.iter().map(|l| vec![1.0f32; l.programs.len()]).collect();
    let out = json!({
        "command": "census",
        "cut_ns": cut_ns,
        "determinations": census_json(&shard.determination_census),
        "constructions": shard.determination_programs.iter().filter(|c| c.unexplained.is_some()).take(EXAMPLES).map(|c| json!({"construction": c.construction, "cases": c.cases, "unexplained": c.unexplained})).collect::<Vec<_>>(),
        "read": relation_json(&listings, &census, &weights, "system-one census, unweighted", &shard)?,
    });
    write_report(report_path, &out)
}

/// Read every listing of the shard at `cut_ns` as the reader would at tick zero: its candidate
/// programs from its issuer's constructions, the reader's weights over them, the credal
/// hypergraph they make, and that hypergraph lowered and held to the determinations.
fn read(
    shard_dir: &std::path::Path,
    manifest: VerifiedManifest,
    cut_ns: u64,
    trainer: &SemanticTrainer,
    report_path: Option<&PathBuf>,
    dev_name: &str,
) -> Result<(), String> {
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
    let out = json!({
        "command": "read",
        "device": dev_name,
        "cut_ns": cut_ns,
        "steps": trainer.lineage().steps,
        "reader": reader_version,
        "determinations": census_json(&shard.determination_census),
        "read": relation_json(&listings, &census, &weights, &reader_version, &shard)?,
    });
    write_report(report_path, &out)
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("system_one: {why}");
            ExitCode::FAILURE
        }
    }
}
