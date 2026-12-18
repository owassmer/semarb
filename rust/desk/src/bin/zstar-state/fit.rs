//! Train from a set of examples and score what the training did not see (`fit`).
//!
//! The set's first `--train-segments` segments are the training evidence: every label usable by
//! the cut the last of them ends at, and nothing later. Or, with `--held-out-ns`, as many of its
//! first segments as leave at least that much tape between their cut and the set's last label, so
//! the held-out rows span every horizon a score needs: a label matures a horizon after its
//! observation, and a held-out window shorter than a horizon holds no row of it. A step takes a batch of their rows as it
//! takes a batch in the fold's own loop, the reader in it. The weights are then saved, bound to
//! the recording's digest through that cut, and every later row observed strictly after the cut
//! is read by them and scored against what it came to, beside the count table's read of the same
//! order where the table had one. A row observed by the cut whose label came after it is neither
//! trained on nor scored, and is counted.
//!
//! The rows' neighbours and codes are those the set's own weights recalled and coded, not these
//! weights as they train: a set is rewritten under newer weights to refresh them.
//!
//! At `--rate 0` the reader and its pooling are fixed for the run, and every step and every read
//! takes each text's reading from one coder of those weights, found where `--readings` keeps them
//! or read once: the steps teach the rest of the network over the readings the set's pass read.
use super::score::{label, Report};
use latent::world::{
    dataset::{Reader, Reference, Row},
    device, Architecture, Example, Lesson, Query, Target, Trainer,
};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs::File, path::PathBuf, sync::Arc, time::Instant};

pub(super) struct FitOptions {
    pub rows: PathBuf,
    pub reader: PathBuf,
    pub checkpoint: PathBuf,
    pub report: PathBuf,
    pub device: String,
    /// Which of the set's segments, from its first, are the training evidence.
    pub train: Split,
    /// Where texts' readings are kept, for a run that fixes its reader.
    pub readings: Option<PathBuf>,
    /// How many times the training evidence is passed over.
    pub epochs: u64,
    pub batch: usize,
    pub rates: latent::world::Rates,
    pub resume: Option<PathBuf>,
    pub architecture: Architecture,
}
/// Where the training evidence ends among a set's segments.
#[derive(Clone, Copy, Debug)]
pub(super) enum Split {
    /// The first this many segments.
    Segments(u64),
    /// As many of the first segments as leave at least this many nanoseconds of tape, by the
    /// labels' maturity stamps, between their cut and the set's last label.
    HeldOut(u64),
}
impl FitOptions {
    pub(super) fn parse(args: impl Iterator<Item = String>) -> Result<Self, String> {
        let mut fields = BTreeMap::new();
        let mut args = args;
        while let Some(flag) = args.next() {
            let value = args.next().ok_or_else(|| format!("missing {flag} value"))?;
            if fields.insert(flag, value).is_some() {
                return Err("duplicate argument".into());
            }
        }
        let mut path = |name: &str| {
            fields
                .remove(name)
                .map(PathBuf::from)
                .ok_or_else(|| format!("missing {name}"))
        };
        let rows = path("--rows")?;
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
        let rates = super::parse_rates(&mut fields)?;
        let train = match (fields.remove("--train-segments"), fields.remove("--held-out-ns")) {
            (Some(n), None) => Split::Segments(n.parse().map_err(|_| "invalid --train-segments")?),
            (None, Some(ns)) => Split::HeldOut(ns.parse().map_err(|_| "invalid --held-out-ns")?),
            (Some(_), Some(_)) | (None, None) => {
                return Err("state one of --train-segments and --held-out-ns".into())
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
/// observation's first row. A batch draws its observations from the whole segment (a segment's rows
/// stand in the order their labels matured), reads each once for all its rows, and a rerun steps
/// the same batches.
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
/// wall stamp plus horizon) of a read in it or any segment before it. A segment's rows stand in
/// the order their labels matured, so its stamp is where its cut fell on the tape.
fn matured(set: &Reader) -> Result<Vec<u64>, String> {
    let mut stamps = Vec::new();
    let mut latest = 0u64;
    for segment in 0..set.extent().segments {
        for row in set.segment_at(segment, set.boundary(segment)?.through)? {
            if let Target::Scalar { query, .. } | Target::Fill { query, .. } = &row.example.target {
                let at = query
                    .observation
                    .at
                    .wall_ns
                    .checked_add(query.horizon_ns)
                    .ok_or("a maturity stamp past 64 bits")?;
                latest = latest.max(at);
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
        // The stamps only rise, so the span after a cut is the last stamp less the cut's.
        if last.checked_sub(stamps[n - 1]).ok_or("maturity stamps that fall")? >= window {
            return Ok(Some(n));
        }
    }
    Ok(None)
}

/// The training segments a split names, and what it measured where it chose them.
fn training_segments(set: &Reader, split: Split) -> Result<(u64, serde_json::Value), String> {
    match split {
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

pub(super) fn run(options: FitOptions) -> Result<(), String> {
    let set = Reader::open(&options.rows)?;
    let segments = set.extent().segments;
    let (train_segments, mut split) = training_segments(&set, options.train)?;
    if train_segments > segments {
        return Err(format!("training on {train_segments} segments of a set of {segments}"));
    }
    let boundary = set.boundary(train_segments - 1)?.clone();
    let through = boundary.through;
    if set.origin().through.is_some_and(|cut| set.revises(cut, through)) {
        return Err("example features depend on a withdrawn label, recode from the tape".into());
    }
    let device = device(&options.device)?;
    let mut resumed = None;
    let mut refit_after_withdrawal = false;
    let mut trainer = match &options.resume {
        Some(checkpoint) => {
            let (trainer, digest) = Trainer::resume(&options.reader, device.clone(), checkpoint)?;
            let lineage = trainer.lineage();
            let cut = lineage.through.ok_or("checkpoint without cut")?;
            if cut > through {
                return Err("checkpoint trained past the training evidence".into());
            }
            set.check_prefix(digest, cut, lineage.prefix)?;
            if set.revises(cut, through) {
                // No subtraction of a loss can undo all subsequent Adam steps.
                // Retain the architecture and prior, relearn from the clean origin.
                refit_after_withdrawal = true;
                split["retrained_after_withdrawal"] = json!(cut);
                let mut fresh = Trainer::new(&options.reader, device, lineage.architecture)?;
                fresh.set_prior(lineage.prior);
                fresh
            } else {
                resumed = Some(digest);
                trainer
            }
        }
        None => Trainer::new(&options.reader, device, options.architecture)?,
    };
    if let Some(root) = &options.readings {
        trainer.keep_readings(root);
    }
    // At a reader rate of zero the reader is fixed from the first read, the scores before any
    // step included.
    let fixed = options.rates.reader <= 0.;
    if fixed {
        trainer.fix_reader()?;
    }
    let (ours, theirs) = (trainer.origin(resumed), set.origin());
    if (ours.initial, ours.tokenizer, ours.config) != (theirs.initial, theirs.tokenizer, theirs.config)
    {
        return Err("the set was written with another reader".into());
    }
    // Rows observed after the cut are out of sample only for weights whose every ancestor
    // stopped by it, the weights that recalled and coded the set's observations included.
    if theirs.through.is_some_and(|c| c > through) {
        return Err("the set's own weights trained past the training evidence".into());
    }
    let mut report = Report {
        rows: Some((segments, set.extent().rows)),
        withdrawn_rows: set.withdrawals()?,
        refit_after_withdrawal,
        model_invalidated_at: set.first_revision(through),
        ..Report::default()
    };
    // Every held-out row scored by the weights before any step, as the trained weights score
    // them after: what training is measured against, on the same rows.
    let mut before = Report {
        model_invalidated_at: report.model_invalidated_at,
        ..Report::default()
    };
    score_held_out(&trainer, &set, &options, train_segments, through, &mut before)?;
    progress(&before)?;
    let started = Instant::now();
    // The next training segment is read and checked while this one steps.
    let set = Arc::new(set);
    let (tx, rx) = std::sync::mpsc::sync_channel::<Result<Vec<Row>, String>>(1);
    let loader = {
        let set = Arc::clone(&set);
        let (epochs, segments) = (options.epochs, train_segments);
        std::thread::spawn(move || {
            for _ in 0..epochs {
                for segment in 0..segments {
                    if tx.send(set.segment_at(segment, through)).is_err() {
                        return;
                    }
                }
            }
        })
    };
    for epoch in 0..options.epochs {
        // Rows waiting for a whole batch: a segment's last few step with the next segment's
        // first, and a pass's last few as the batch they are.
        let mut waiting: Vec<Example> = Vec::new();
        for segment in 0..train_segments {
            let read = rx.recv().map_err(|_| "the segment reader stopped")??;
            let mut rows: Vec<Option<Row>> = read.into_iter().map(Some).collect();
            for place in order(epoch, segment, &rows)? {
                let row = rows[place].take().ok_or("a row stepped twice")?;
                if row.example.usable > through {
                    return Err("a training segment with a label from after its end".into());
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
                let stats = trainer.fit(through, batch, &options.rates)?;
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
                    return Err(format!("step {} left the loss or its gradient not finite", stats.steps));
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
    if report.training_examples == 0 {
        return Err("no row to train on".into());
    }
    let stamps = matured(&set)?;
    if let Some(&cut_wall) = stamps.get(
        usize::try_from(train_segments - 1).map_err(|_| "segment index overflow")?,
    ) {
        if cut_wall > 0 {
            trainer.advance_maturity_wall_ns(cut_wall);
        }
    }
    let digest = trainer.save(&options.checkpoint, through, boundary.prefix)?;
    report.checkpoint_sha256 = Some(digest);
    report.trained_through = Some(through);
    report.prefix_sha256 = Some(boundary.prefix);
    report.learned_timescales_s = trainer.decay_rates()?.iter().map(|r| 1.0 / *r).collect();
    report.learned_tail_df = trainer.tail_df_base()?;
    progress(&report)?;

    score_held_out(&trainer, &set, &options, train_segments, through, &mut report)?;
    report.wall_ns = started.elapsed().as_nanos();
    split["reader"] = json!(if fixed { "fixed" } else { "taught" });
    if let Some((kept, read, found)) = trainer.fixed_readings() {
        report.readings = kept;
        split["readings_read"] = json!(read);
        split["readings_found"] = json!(found);
    }
    report.fit = split.clone();
    // Rows a second of stepping: the rows over the nanoseconds the steps took.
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
            "trained_through": through,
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
            "fit": split,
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
            // Observed by the cut, labelled after it: its features were inside the training
            // evidence, so a read of it is not prospective, and its label was not, so no step
            // took it.
            if issued <= through {
                report.overlap_with_training += 1;
                continue;
            }
            // A later settlement may still answer a question issued on
            // supported weights. No new question can be issued after the
            // model loses its training support, just as on the live spool.
            if report.model_invalidated_at.is_some_and(|at| issued >= at) {
                report.withheld_after_withdrawal += 1;
                continue;
            }
            match target {
                Target::Scalar { query, value, cell } => {
                    // The response at an intermediate realized fraction is not a read anyone
                    // could have asked for before the fill.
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
