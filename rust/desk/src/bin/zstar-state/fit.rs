//! Train from one or more chronological Format-6 example sets and score held-out rows (`fit`).
//!
//! Supports:
//! - Single-tape training with `--train-segments`, `--held-out-ns`, or `--train-all true`;
//! - Multi-tape chronological training via repeated `--rows <dir1> --rows <dir2> ...` (and
//!   cross-tape `--resume` onto a strictly later tape) using `Trainer::begin_tape`, strictly
//!   refusing any tape whose earliest observation predates `max_maturity_wall_ns`;
//! - Step-0 whitened checkpoint resumption (`steps == 0, through == None`);
//! - Fixed-reader `f16` CUDA acceleration (`--rate 0 --reader-dtype f16`);
//! - Automatic cosine LR annealing (`--min-head-rate`) and decoupled AdamW weight decay
//!   (`--weight-decay`).

use super::score::{label, Report};
use latent::world::{
    dataset::{Reader, Reference, Row},
    device, parse_reader_dtype, Architecture, Example, FloatDType, Lesson, Query, Target, Trainer,
};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs::File, path::PathBuf, sync::Arc, time::Instant};

pub(super) struct FitOptions {
    /// One or more chronological Format-6 example sets (repeated `--rows`).
    pub rows: Vec<PathBuf>,
    pub reader: PathBuf,
    pub checkpoint: PathBuf,
    pub report: PathBuf,
    pub device: String,
    pub reader_dtype: FloatDType,
    /// Split applied to the final example set (earlier sets train completely in chronological order).
    pub train: Split,
    /// Where texts' readings are kept, for a run that fixes its reader.
    pub readings: Option<PathBuf>,
    /// How many times each tape's training evidence is passed over.
    pub epochs: u64,
    pub batch: usize,
    pub rates: latent::world::Rates,
    pub resume: Option<PathBuf>,
    pub architecture: Architecture,
}

/// Where the training evidence ends among the final set's segments.
#[derive(Clone, Copy, Debug)]
pub(super) enum Split {
    /// The first this many segments.
    Segments(u64),
    /// As many of the first segments as leave at least this many nanoseconds of tape, by the
    /// labels' maturity stamps, between their cut and the set's last label.
    HeldOut(u64),
    /// Train on all segments of the final set (when holding out a separate later-day tape via
    /// `zstar-state evaluate`).
    All,
}

impl FitOptions {
    pub(super) fn parse(mut args: impl Iterator<Item = String>) -> Result<Self, String> {
        let mut fields = BTreeMap::new();
        let mut rows = Vec::new();
        while let Some(flag) = args.next() {
            let value = args
                .next()
                .ok_or_else(|| format!("missing {flag} value"))?;
            if flag == "--rows" {
                rows.push(PathBuf::from(value));
            } else if fields.insert(flag, value).is_some() {
                return Err("duplicate argument".into());
            }
        }
        if rows.is_empty() {
            return Err("missing --rows".into());
        }
        let mut path = |name: &str| {
            fields
                .remove(name)
                .map(PathBuf::from)
                .ok_or_else(|| format!("missing {name}"))
        };
        let reader = path("--reader")?;
        let checkpoint = path("--checkpoint")?;
        let report = path("--report")?;
        let mut number = |name: &str, default: Option<&str>| -> Result<String, String> {
            match (fields.remove(name), default) {
                (Some(stated), _) => Ok(stated),
                (None, Some(default)) => Ok(default.to_owned()),
                (None, None) => Err(format!("missing {name}")),
            }
        };
        let epochs: u64 = number("--epochs", Some("1"))?
            .parse()
            .map_err(|_| "invalid --epochs")?;
        let batch: usize = number("--batch", Some("256"))?
            .parse()
            .map_err(|_| "invalid --batch")?;
        let device = number("--device", Some("flex"))?;
        let reader_dtype = match fields.remove("--reader-dtype") {
            Some(s) => parse_reader_dtype(&s)?,
            None => FloatDType::F32,
        };
        let rates = super::parse_rates(&mut fields)?;
        if reader_dtype != FloatDType::F32 && rates.reader > 0.0 {
            return Err("--reader-dtype f16 is only supported in fixed-reader (--rate 0) mode".into());
        }
        let train_all = match fields.remove("--train-all").as_deref() {
            None | Some("false") => false,
            Some("true") => true,
            Some(other) => return Err(format!("--train-all takes true or false, not {other}")),
        };
        let train = match (
            train_all,
            fields.remove("--train-segments"),
            fields.remove("--held-out-ns"),
        ) {
            (true, None, None) => Split::All,
            (false, Some(n), None) => Split::Segments(n.parse().map_err(|_| "invalid --train-segments")?),
            (false, None, Some(ns)) => Split::HeldOut(ns.parse().map_err(|_| "invalid --held-out-ns")?),
            (true, Some(_), _)
            | (true, None, Some(_))
            | (false, Some(_), Some(_))
            | (false, None, None) => {
                return Err(
                    "state exactly one of --train-segments, --held-out-ns, or --train-all true"
                        .into(),
                )
            }
        };
        if matches!(train, Split::Segments(0) | Split::HeldOut(0)) || epochs == 0 || batch == 0 {
            return Err("invalid fit settings".into());
        }
        let readings = fields.remove("--readings").map(PathBuf::from);
        if readings.is_some() && rates.reader > 0. {
            return Err(
                "a run that teaches its reader changes its coder every step: readings are kept for a fit only at --rate 0"
                    .into(),
            );
        }
        let resume = fields.remove("--resume").map(PathBuf::from);
        let architecture = super::parse_architecture(&mut fields, resume.is_some())?;
        if !fields.is_empty() {
            return Err(format!("unknown arguments: {:?}", fields.keys()));
        }
        Ok(Self {
            rows,
            reader,
            checkpoint,
            report,
            device,
            reader_dtype,
            train,
            readings,
            epochs,
            batch,
            rates,
            resume,
            architecture,
        })
    }
}

/// The observation a row reads, by its address in the segment read: the rows reading one
/// observation step together, so a step reads that observation once for all of them.
fn reads(row: &Row) -> Option<usize> {
    match &row.example.target {
        Target::Scalar { query, .. } | Target::Fill { query, .. } => {
            Some(Arc::as_ptr(&query.observation).addr())
        }
        Target::Native { domain, .. } => domain.scope.first().map(|o| Arc::as_ptr(o).addr()),
        Target::Decision(comparison) => comparison
            .domain()
            .scope
            .first()
            .map(|o| Arc::as_ptr(o).addr()),
        Target::Reading(_) => None,
    }
}

/// The order a segment's rows are stepped in on one pass: the rows reading one observation
/// together, and the observations in the order of a digest of the pass, the segment and the
/// observation's first row.
fn order(epoch: u64, segment: u64, rows: &[Option<Row>]) -> Result<Vec<usize>, String> {
    let mut first_of = BTreeMap::<usize, usize>::new();
    let mut groups = BTreeMap::<usize, Vec<usize>>::new();
    for (place, row) in rows.iter().enumerate() {
        let row = row.as_ref().ok_or("a row stepped twice")?;
        let first = match reads(row) {
            Some(address) => *first_of.entry(address).or_insert(place),
            None => place,
        };
        groups.entry(first).or_default().push(place);
    }
    let mut keyed = Vec::with_capacity(groups.len());
    for (first, places) in groups {
        let mut h = Sha256::new();
        h.update(b"fit order\0");
        h.update(epoch.to_le_bytes());
        h.update(segment.to_le_bytes());
        h.update(u64::try_from(first).map_err(|_| "a row's place")?.to_le_bytes());
        let digest: [u8; 32] = h.finalize().into();
        keyed.push((digest, places));
    }
    keyed.sort_unstable_by_key(|entry| entry.0);
    Ok(keyed.into_iter().flat_map(|(_, places)| places).collect())
}

/// A forecast and the outcome it will be scored on.
struct Held {
    query: Query,
    outcome: super::score::Outcome,
    table: Option<Reference>,
}

/// When each segment's labels had all matured: by segment, the latest maturity stamp (observation
/// wall stamp plus horizon) of a read in it or any segment before it.
fn matured(set: &Reader) -> Result<Vec<u64>, String> {
    let mut stamps = Vec::new();
    let mut latest = 0u64;
    for segment in 0..set.extent().segments {
        for row in set.segment_at(segment, set.boundary(segment)?.through)? {
            match &row.example.target {
                Target::Scalar { query, .. } | Target::Fill { query, .. } => {
                    let at = query
                        .observation
                        .at
                        .wall_ns
                        .checked_add(query.horizon_ns)
                        .ok_or("a maturity stamp past 64 bits")?;
                    latest = latest.max(at);
                }
                Target::Native { domain, .. } => {
                    for obs in &domain.scope {
                        latest = latest.max(obs.at.wall_ns);
                    }
                }
                Target::Decision(c) => {
                    for obs in &c.domain().scope {
                        latest = latest.max(obs.at.wall_ns);
                    }
                }
                Target::Reading(_) => {}
            }
        }
        stamps.push(latest);
    }
    Ok(stamps)
}

/// The most segments, from the first, whose cut leaves at least `window` between its stamp and the
/// last, by each segment's maturity stamp ([`matured`]), leaving at least one segment out; none
/// where even the first leaves less.
pub(super) fn split_at(stamps: &[u64], window: u64) -> Result<Option<usize>, String> {
    let last = *stamps.last().ok_or("a set with no segment")?;
    for n in (1..stamps.len()).rev() {
        if last.checked_sub(stamps[n - 1]).ok_or("maturity stamps that fall")? >= window {
            return Ok(Some(n));
        }
    }
    Ok(None)
}

/// The training segments a split names, and what it measured where it chose them.
fn training_segments(set: &Reader, split: Split) -> Result<(u64, serde_json::Value), String> {
    match split {
        Split::All => {
            let n = set.extent().segments;
            Ok((n, json!({ "train_segments": n, "train_all": true })))
        }
        Split::Segments(n) => Ok((n, json!({ "train_segments": n }))),
        Split::HeldOut(window) => {
            let stamps = matured(set)?;
            let (first, last) = match (stamps.first(), stamps.last()) {
                (Some(first), Some(last)) => (*first, *last),
                (None, _) | (_, None) => return Err("a set with no segment".into()),
            };
            let after = |cut: u64| last.checked_sub(cut).ok_or("maturity stamps that fall");
            let n = match split_at(&stamps, window)? {
                Some(n) => n,
                None => {
                    return Err(format!(
                        "the set's labels span {} ns after its first segment, short of --held-out-ns {window}",
                        after(first)?
                    ))
                }
            };
            let cut = stamps[n - 1];
            let n = u64::try_from(n).map_err(|_| "a segment count past 64 bits")?;
            Ok((
                n,
                json!({
                    "train_segments": n,
                    "held_out_ns": window,
                    "cut_matured_ns": cut,
                    "last_matured_ns": last,
                    "held_out_span_ns": after(cut)?,
                }),
            ))
        }
    }
}

fn progress(report: &Report) -> Result<(), String> {
    eprintln!("{}", serde_json::to_string(report).map_err(|e| e.to_string())?);
    Ok(())
}

struct PlannedSet {
    reader: Arc<Reader>,
    train_segments: u64,
    through: u64,
    prefix: [u8; 32],
    tape_and_min_wall: Option<([u8; 32], u64)>,
}

pub(super) fn run(options: FitOptions) -> Result<(), String> {
    let mut planned: Vec<PlannedSet> = Vec::with_capacity(options.rows.len());
    let mut final_split = json!({});
    let last_idx = options.rows.len() - 1;
    for (idx, path) in options.rows.iter().enumerate() {
        let set = Reader::open(path)?;
        let segments = set.extent().segments;
        let train_segments = if idx == last_idx {
            let (n, info) = training_segments(&set, options.train)?;
            final_split = info;
            n
        } else {
            segments
        };
        if train_segments > segments {
            return Err(format!(
                "training on {train_segments} segments of a set of {segments}"
            ));
        }
        let boundary = set.boundary(train_segments - 1)?.clone();
        if set
            .origin()
            .through
            .is_some_and(|cut| set.revises(cut, boundary.through))
        {
            return Err("example features depend on a withdrawn label, recode from the tape".into());
        }
        let tape_and_min_wall = set.tape_and_min_wall_ns(train_segments)?;
        planned.push(PlannedSet {
            reader: Arc::new(set),
            train_segments,
            through: boundary.through,
            prefix: boundary.prefix,
            tape_and_min_wall,
        });
    }

    let device = device(&options.device)?;
    let mut resumed = None;
    let mut refit_after_withdrawal = false;
    let first_set = &planned[0];
    let mut trainer = match &options.resume {
        Some(checkpoint) => {
            let (mut trainer, digest) =
                Trainer::resume(&options.reader, device.clone(), checkpoint)?;
            let lineage = trainer.lineage().clone();
            if lineage.steps == 0 && lineage.through.is_none() {
                // Step-0 whitened checkpoint: 100% causal, zero prior tape restriction.
                resumed = Some(digest);
                trainer
            } else {
                let cut = lineage.through.ok_or("checkpoint without cut")?;
                let same_tape = match (lineage.trained_tape, first_set.tape_and_min_wall) {
                    (Some(ckpt_tape), Some((set_tape, _))) => ckpt_tape == set_tape,
                    (None, _) | (_, None) => true,
                };
                if same_tape {
                    if cut > first_set.through {
                        return Err("checkpoint trained past the training evidence".into());
                    }
                    first_set.reader.check_prefix(digest, cut, lineage.prefix)?;
                    if first_set.reader.revises(cut, first_set.through) {
                        refit_after_withdrawal = true;
                        final_split["retrained_after_withdrawal"] = json!(cut);
                        let mut fresh =
                            Trainer::new(&options.reader, device, lineage.architecture)?;
                        fresh.set_prior(lineage.prior);
                        fresh
                    } else {
                        resumed = Some(digest);
                        trainer
                    }
                } else {
                    // Strictly prospective cross-tape continuation via `begin_tape`.
                    let (set_tape, min_wall) = first_set.tape_and_min_wall.ok_or(
                        "cross-tape resume requires tape identity and wall-clock timestamps",
                    )?;
                    trainer.begin_tape(set_tape, min_wall)?;
                    final_split["cross_tape_resumed"] = json!(true);
                    resumed = Some(digest);
                    trainer
                }
            }
        }
        None => Trainer::new(&options.reader, device, options.architecture)?,
    };

    if options.reader_dtype != FloatDType::F32 {
        trainer.set_reader_dtype(options.reader_dtype)?;
    }
    if let Some(root) = &options.readings {
        trainer.keep_readings(root);
    }
    let fixed = options.rates.reader <= 0.;
    if fixed {
        trainer.fix_reader()?;
    }

    let ours = trainer.origin(resumed);
    for item in &planned {
        let theirs = item.reader.origin();
        if (ours.initial, ours.tokenizer, ours.config)
            != (theirs.initial, theirs.tokenizer, theirs.config)
        {
            return Err("the set was written with another reader".into());
        }
        if theirs.through.is_some_and(|c| c > item.through) {
            return Err("the set's own weights trained past the training evidence".into());
        }
    }

    // Compute automatic cosine total_steps when `--min-head-rate < --head-rate` and `--total-steps`
    // was omitted.
    let mut rates = options.rates;
    if rates.min_heads < rates.heads && rates.total_steps.is_none() {
        let mut total_rows: u64 = 0;
        for item in &planned {
            let mut set_rows: u64 = 0;
            for seg in 0..item.train_segments {
                set_rows = set_rows
                    .checked_add(item.reader.segment_rows(seg)?)
                    .ok_or("row count overflow")?;
            }
            let epochs_rows = set_rows
                .checked_mul(options.epochs)
                .ok_or("epoch row count overflow")?;
            total_rows = total_rows
                .checked_add(epochs_rows)
                .ok_or("total row count overflow")?;
        }
        let batch_u64 = u64::try_from(options.batch).map_err(|_| "batch size overflow")?;
        let planned_steps = total_rows.div_ceil(batch_u64).max(1);
        rates.total_steps = Some(
            trainer
                .lineage()
                .steps
                .checked_add(planned_steps)
                .ok_or("planned steps overflow")?,
        );
    }

    let last_set = &planned[last_idx];
    let has_held_out = last_set.train_segments < last_set.reader.extent().segments;
    let total_segments: u64 = planned.iter().map(|p| p.reader.extent().segments).sum();
    let total_rows_all: u64 = planned.iter().map(|p| p.reader.extent().rows).sum();
    let mut total_withdrawn: u64 = 0;
    for p in &planned {
        total_withdrawn += p.reader.withdrawals()?;
    }
    let mut report = Report {
        rows: Some((total_segments, total_rows_all)),
        withdrawn_rows: total_withdrawn,
        refit_after_withdrawal,
        model_invalidated_at: last_set.reader.first_revision(last_set.through),
        ..Report::default()
    };

    let mut before = Report {
        model_invalidated_at: report.model_invalidated_at,
        ..Report::default()
    };
    if has_held_out {
        score_held_out(
            &trainer,
            &last_set.reader,
            &options,
            last_set.train_segments,
            last_set.through,
            &mut before,
        )?;
        progress(&before)?;
    }

    let started = Instant::now();
    for (set_idx, item) in planned.iter().enumerate() {
        if set_idx > 0 {
            let (set_tape, min_wall) = item.tape_and_min_wall.ok_or(
                "multi-tape fit requires tape identity and wall-clock timestamps on every set",
            )?;
            trainer.begin_tape(set_tape, min_wall)?;
        }
        let set = Arc::clone(&item.reader);
        let through = item.through;
        let train_segments = item.train_segments;
        let (tx, rx) = std::sync::mpsc::sync_channel::<Result<Vec<Row>, String>>(1);
        let loader = {
            let set = Arc::clone(&set);
            let epochs = options.epochs;
            std::thread::spawn(move || {
                for _ in 0..epochs {
                    for segment in 0..train_segments {
                        if tx.send(set.segment_at(segment, through)).is_err() {
                            return;
                        }
                    }
                }
            })
        };
        for epoch in 0..options.epochs {
            let mut waiting: Vec<Example> = Vec::new();
            for segment in 0..train_segments {
                let read = rx.recv().map_err(|_| "the segment reader stopped")??;
                let mut rows: Vec<Option<Row>> = read.into_iter().map(Some).collect();
                for place in order(epoch, segment, &rows)? {
                    let row = rows[place].take().ok_or("a row stepped twice")?;
                    if row.example.usable > through {
                        return Err("a training segment with a label from after its end".into());
                    }
                    if rates.reader == 0.0 && matches!(row.example.target, Target::Reading(_)) {
                        continue;
                    }
                    waiting.push(row.example);
                }
                let last = segment + 1 == train_segments;
                let mut batches = Vec::new();
                while waiting.len() >= options.batch || (last && !waiting.is_empty()) {
                    let n = options.batch.min(waiting.len());
                    batches.push(waiting.drain(..n).collect::<Vec<Example>>());
                }
                for batch in &batches {
                    let step = Instant::now();
                    let stats = trainer.fit(through, batch, &rates)?;
                    report.backward_and_forward_ns += step.elapsed().as_nanos();
                    report.steps = stats.steps;
                    report.parameters = stats.parameters;
                    report.training_examples +=
                        u64::try_from(stats.examples).map_err(|_| "batch count")?;
                    report.reader_gradient_batches += u64::from(stats.reader_updated);
                    report.economic_decisions +=
                        u64::try_from(stats.decision_count).map_err(|_| "decision count")?;
                    report.training_loss_last = Some(stats.loss);
                    report.grad_norm_last = Some(stats.grad_norm);
                    report.grad_norm_max = report.grad_norm_max.max(stats.grad_norm);
                    report.wall_ns = started.elapsed().as_nanos();
                    if !stats.loss.is_finite() || !stats.grad_norm.is_finite() {
                        progress(&report)?;
                        return Err(format!(
                            "step {} left the loss or its gradient not finite",
                            stats.steps
                        ));
                    }
                    if stats.steps.is_power_of_two() {
                        progress(&report)?;
                    }
                }
            }
        }
        loader
            .join()
            .map_err(|_| "the segment reader panicked".to_owned())?;
        let stamps = matured(&item.reader)?;
        if let Some(&cut_wall) = stamps.get(
            usize::try_from(train_segments - 1).map_err(|_| "segment index overflow")?,
        ) {
            if cut_wall > 0 {
                trainer.advance_maturity_wall_ns(cut_wall);
            }
        }
    }

    if report.training_examples == 0 {
        return Err("no row to train on".into());
    }
    let digest = trainer.save(&options.checkpoint, last_set.through, last_set.prefix)?;
    report.checkpoint_sha256 = Some(digest);
    report.trained_through = Some(last_set.through);
    report.prefix_sha256 = Some(last_set.prefix);
    report.learned_timescales_s = trainer.decay_rates()?.iter().map(|r| 1.0 / *r).collect();
    report.learned_tail_df = trainer.tail_df_base()?;
    progress(&report)?;

    if has_held_out {
        score_held_out(
            &trainer,
            &last_set.reader,
            &options,
            last_set.train_segments,
            last_set.through,
            &mut report,
        )?;
    }
    report.wall_ns = started.elapsed().as_nanos();
    final_split["reader"] = json!(if fixed { "fixed" } else { "taught" });
    final_split["reader_dtype"] = json!(format!("{:?}", options.reader_dtype));
    final_split["tapes_trained"] = json!(planned.len());
    final_split["weight_decay"] = json!(rates.weight_decay);
    final_split["min_head_rate"] = json!(rates.min_heads);
    final_split["total_steps"] = json!(rates.total_steps);
    final_split["max_maturity_wall_ns"] = json!(trainer.lineage().max_maturity_wall_ns);
    if let Some((kept, read, found)) = trainer.fixed_readings() {
        report.readings = kept;
        final_split["readings_read"] = json!(read);
        final_split["readings_found"] = json!(found);
    }
    report.fit = final_split.clone();
    let per_second = u64::try_from(
        u128::from(report.training_examples) * 1_000_000_000
            / report.backward_and_forward_ns.max(1),
    )
    .map_err(|_| "a rate past 64 bits")?;
    let file = File::options()
        .write(true)
        .create_new(true)
        .open(&options.report)
        .map_err(|e| format!("{}: {e}", options.report.display()))?;
    serde_json::to_writer_pretty(file, &report).map_err(|e| e.to_string())?;
    println!(
        "{}",
        json!({
            "trained_through": last_set.through,
            "max_maturity_wall_ns": trainer.lineage().max_maturity_wall_ns,
            "tapes_trained": planned.len(),
            "steps": report.steps,
            "training_rows": report.training_examples,
            "training_rows_per_second": per_second,
            "training_loss_last": report.training_loss_last,
            "grad_norm_max": report.grad_norm_max,
            "scored_rows": report.predictions,
            "held_out_before_training": { "lesson_nll": before.lesson_nll, "lesson_uniform": before.lesson_uniform, "lesson_spread": before.lesson_spread, "scored_rows": before.predictions, "native": before.native, "test": before.test },
            "held_out_after_training": { "lesson_nll": report.lesson_nll, "lesson_uniform": report.lesson_uniform, "lesson_spread": report.lesson_spread, "scored_rows": report.predictions, "native": report.native, "test": report.test },
            "observed_before_the_cut_and_labelled_after": report.overlap_with_training,
            "checkpoint_sha256": report.checkpoint_sha256,
            "fit": final_split,
        })
    );
    Ok(())
}

/// Read every row of the set's held-out segments observed strictly after `through` with
/// `trainer`, and score it against what it came to, into `report`.
fn score_held_out(
    trainer: &Trainer,
    set: &Reader,
    options: &FitOptions,
    train_segments: u64,
    through: u64,
    report: &mut Report,
) -> Result<(), String> {
    use super::score::{Filled, Outcome};
    let segments = set.extent().segments;
    for segment in train_segments..segments {
        let mut held = Vec::new();
        let mut lessons: Vec<Arc<Lesson>> = Vec::new();
        for row in set.segment(segment)? {
            let Example { target, usable } = row.example;
            let issued = target.cut()?;
            if issued >= usable || usable > set.boundary(segment)?.through {
                return Err("held-out label outside its evidence interval".into());
            }
            if issued <= through {
                report.overlap_with_training += 1;
                continue;
            }
            if report.model_invalidated_at.is_some_and(|at| issued >= at) {
                report.withheld_after_withdrawal += 1;
                continue;
            }
            match target {
                Target::Scalar { query, value, cell } => {
                    if super::score::partial(query.measure) {
                        report.conditional_partial += 1;
                    } else {
                        held.push(Held {
                            query,
                            outcome: Outcome::Scalar { value, cell },
                            table: row.table,
                        });
                    }
                }
                Target::Fill { query, outcome } => match outcome {
                    latent::world::FillObservation::Observed { filled } => {
                        let order = query.action.as_ref().ok_or("a fill without its order")?;
                        let outcome = Outcome::Fill(Filled::of(&filled, &order.quantity)?);
                        held.push(Held {
                            query,
                            outcome,
                            table: row.table,
                        });
                    }
                    latent::world::FillObservation::RightCensoredEmpty { .. }
                    | latent::world::FillObservation::RightCensoredPartial { .. }
                    | latent::world::FillObservation::Interval { .. } => {}
                },
                Target::Reading(lesson) => {
                    *report.lessons.entry(lesson.choice.task.clone()).or_default() += 1;
                    lessons.push(lesson);
                }
                Target::Native { domain, compatible } => {
                    let first = domain.scope.first().ok_or("empty held-out scope")?;
                    if domain.scope.iter().any(|o| o.one_in != first.one_in) {
                        return Err("held-out joint scope lacks an inclusion probability".into());
                    }
                    let forecast = trainer.distribution(&domain)?;
                    report.native.observe(&forecast, &compatible, first.one_in)?;
                    report.predictions += 1;
                    *report.targets.entry("native".to_owned()).or_default() += 1;
                }
                Target::Decision(_) => {
                    *report
                        .support_errors
                        .entry("a decision row, which fit has no score for".into())
                        .or_default() += 1;
                }
            }
        }
        for batch in held.chunks(options.batch) {
            let queries: Vec<Query> = batch.iter().map(|h| h.query.clone()).collect();
            let estimates = trainer.predict(&queries)?;
            if estimates.len() != batch.len() {
                return Err("prediction count differs from the held-out queries".into());
            }
            for (row, estimate) in batch.iter().zip(estimates) {
                report.predictions += 1;
                *report.targets.entry(label(&row.query)).or_default() += 1;
                report.score(&row.query, estimate, row.outcome, row.table)?;
            }
        }
        for batch in lessons.chunks(options.batch) {
            report.add_lessons(trainer.lesson_scores(batch)?)?;
        }
    }
    Ok(())
}
