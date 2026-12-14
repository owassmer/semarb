//! Train from a set of examples and score what the training did not see (`fit`).
//!
//! The set's first `--train-segments` segments are the training evidence: every label usable by
//! the cut the last of them ends at, and nothing later. A step takes a batch of their rows as it
//! takes a batch in the fold's own loop, the reader in it. The weights are then saved, bound to
//! the recording's digest through that cut, and every later row observed strictly after the cut
//! is read by them and scored against what it came to, beside the count table's read of the same
//! order where the table had one. A row observed by the cut whose label came after it is neither
//! trained on nor scored, and is counted.
//!
//! The rows' neighbours and codes are those the set's own weights recalled and coded, not these
//! weights as they train: a set is rewritten under newer weights to refresh them.
use super::score::{label, Report};
use exact::num::Q;
use latent::world::{
    dataset::{Reader, Row},
    device, value, Architecture, Example, Lesson, Measure, Query, Target, Trainer,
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
    /// How many of the set's segments, from its first, are the training evidence.
    pub train_segments: u64,
    /// How many times the training evidence is passed over.
    pub epochs: u64,
    pub batch: usize,
    pub rates: latent::world::Rates,
    pub resume: Option<PathBuf>,
    pub architecture: Architecture,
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
        let train_segments: u64 = number("--train-segments", None)?
            .parse()
            .map_err(|_| "invalid --train-segments")?;
        let epochs: u64 = number("--epochs", Some("1"))?
            .parse()
            .map_err(|_| "invalid --epochs")?;
        let batch: usize = number("--batch", Some("256"))?
            .parse()
            .map_err(|_| "invalid --batch")?;
        let device = number("--device", Some("flex"))?;
        let rates = super::parse_rates(&mut fields)?;
        if train_segments == 0 || epochs == 0 || batch == 0 {
            return Err("invalid fit settings".into());
        }
        let resume = fields.remove("--resume").map(PathBuf::from);
        let mut architecture = Architecture::default();
        for (flag, d) in [
            ("--width", &mut architecture.width),
            ("--heads", &mut architecture.heads),
            ("--layers", &mut architecture.blocks),
            ("--scales", &mut architecture.scales),
            ("--neighbors", &mut architecture.neighbors),
            ("--probes", &mut architecture.probes),
            ("--recall", &mut architecture.recall),
        ] {
            if let Some(s) = fields.remove(flag) {
                if resume.is_some() {
                    return Err("checkpoint defines architecture".into());
                }
                *d = s.parse().map_err(|_| format!("invalid {flag}"))?;
            }
        }
        architecture.check()?;
        if !fields.is_empty() {
            return Err(format!("unknown arguments: {:?}", fields.keys()));
        }
        Ok(Self {
            rows,
            reader,
            checkpoint,
            report,
            device,
            train_segments,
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

/// How much of the order filled, as the score reads it: none and all decided exactly on the
/// quantities, a part as its fraction.
fn filled_fraction(filled: &Q, query: &Query) -> Result<f32, String> {
    let quantity = &query.action.as_ref().ok_or("a fill without its order")?.quantity;
    if filled.is_zero() {
        Ok(0.)
    } else if filled == quantity {
        Ok(1.)
    } else {
        let ratio = proposer::qmath::q_div(filled, quantity).map_err(|e| e.to_string())?;
        value(&ratio)
    }
}

/// A held-out row waiting to be read: its query, what it came to, the table's read.
struct Held {
    query: Query,
    truth: f32,
    table: Option<f32>,
    cell: Option<latent::world::Cell>,
}

fn progress(report: &Report) -> Result<(), String> {
    eprintln!("{}", serde_json::to_string(report).map_err(|e| e.to_string())?);
    Ok(())
}

pub(super) fn run(options: FitOptions) -> Result<(), String> {
    let set = Reader::open(&options.rows)?;
    let segments = set.extent().segments;
    if options.train_segments > segments {
        return Err(format!(
            "training on {} segments of a set of {segments}",
            options.train_segments
        ));
    }
    let boundary = set.boundary(options.train_segments - 1)?.clone();
    let through = boundary.through;
    let device = device(&options.device)?;
    let mut resumed = None;
    let mut trainer = match &options.resume {
        Some(checkpoint) => {
            let (trainer, digest) = Trainer::resume(&options.reader, device, checkpoint)?;
            if trainer.lineage().through.is_none_or(|c| c > through) {
                return Err("checkpoint trained past the training evidence".into());
            }
            resumed = Some(digest);
            trainer
        }
        None => Trainer::new(&options.reader, device, options.architecture)?,
    };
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
        ..Report::default()
    };
    // Every held-out row scored by the weights before any step, as the trained weights score
    // them after: what training is measured against, on the same rows.
    let mut before = Report::default();
    score_held_out(&trainer, &set, &options, through, &mut before)?;
    progress(&before)?;
    let started = Instant::now();
    // The next training segment is read and checked while this one steps.
    let set = Arc::new(set);
    let (tx, rx) = std::sync::mpsc::sync_channel::<Result<Vec<Row>, String>>(1);
    let loader = {
        let set = Arc::clone(&set);
        let (epochs, segments) = (options.epochs, options.train_segments);
        std::thread::spawn(move || {
            for _ in 0..epochs {
                for segment in 0..segments {
                    if tx.send(set.segment(segment)).is_err() {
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
        for segment in 0..options.train_segments {
            let read = rx.recv().map_err(|_| "the segment reader stopped")??;
            let mut rows: Vec<Option<Row>> = read.into_iter().map(Some).collect();
            for place in order(epoch, segment, &rows)? {
                let row = rows[place].take().ok_or("a row stepped twice")?;
                if row.example.usable > through {
                    return Err("a training segment with a label from after its end".into());
                }
                waiting.push(row.example);
            }
            let last = segment + 1 == options.train_segments;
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
    let digest = trainer.save(&options.checkpoint, through, boundary.prefix)?;
    report.checkpoint_sha256 = Some(digest);
    report.trained_through = Some(through);
    report.prefix_sha256 = Some(boundary.prefix);
    report.learned_timescales_s = trainer.decay_rates()?.iter().map(|r| 1.0 / *r).collect();
    report.learned_tail_df = trainer.tail_df_base()?;
    progress(&report)?;

    score_held_out(&trainer, &set, &options, through, &mut report)?;
    report.wall_ns = started.elapsed().as_nanos();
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
            "held_out_before_training": { "lesson_nll": before.lesson_nll, "scored_rows": before.predictions, "test": before.test },
            "held_out_after_training": { "lesson_nll": report.lesson_nll, "scored_rows": report.predictions, "test": report.test },
            "observed_before_the_cut_and_labelled_after": report.overlap_with_training,
            "checkpoint_sha256": report.checkpoint_sha256,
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
    through: u64,
    report: &mut Report,
) -> Result<(), String> {
    let segments = set.extent().segments;
    for segment in options.train_segments..segments {
        let mut held = Vec::new();
        let mut lessons: Vec<Arc<Lesson>> = Vec::new();
        for row in set.segment(segment)? {
            let Example { target, .. } = row.example;
            // Observed by the cut, labelled after it: its features were inside the training
            // evidence, so a read of it is not prospective, and its label was not, so no step
            // took it.
            if target.cut()? <= through {
                report.overlap_with_training += 1;
                continue;
            }
            match target {
                Target::Scalar { query, value, cell } => {
                    // The response at an intermediate realized fraction is not a read anyone
                    // could have asked for before the fill.
                    let partial = match query.measure {
                        Measure::BidGiven { fraction } | Measure::AskGiven { fraction } => {
                            fraction > 0. && fraction < 1.
                        }
                        Measure::Bid
                        | Measure::Ask
                        | Measure::Print
                        | Measure::Settlement
                        | Measure::Fill
                        | Measure::Entry
                        | Measure::Exit => false,
                    };
                    if partial {
                        report.conditional_partial += 1;
                    } else {
                        held.push(Held {
                            query,
                            truth: value,
                            table: row.table,
                            cell,
                        });
                    }
                }
                Target::Fill { query, filled } => {
                    let truth = filled_fraction(&filled, &query)?;
                    held.push(Held {
                        query,
                        truth,
                        table: row.table,
                        cell: None,
                    });
                }
                Target::Reading(lesson) => {
                    *report.lessons.entry(lesson.choice.task.clone()).or_default() += 1;
                    lessons.push(lesson);
                }
                Target::Native { .. } => {
                    *report
                        .support_errors
                        .entry("a joint settlement row, which fit has no score for".into())
                        .or_default() += 1;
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
            for (row, estimate) in batch.iter().zip(estimates) {
                report.predictions += 1;
                *report.targets.entry(label(&row.query)).or_default() += 1;
                report.score(&row.query, estimate, row.truth, row.table, row.cell)?;
            }
        }
        for batch in lessons.chunks(options.batch) {
            for (task, (n, sum)) in trainer.lesson_scores(batch)? {
                let entry = report.lesson_nll.entry(task).or_insert((0, 0.));
                entry.0 += u64::try_from(n).map_err(|_| "lesson count")?;
                entry.1 += f64::from(sum);
            }
        }
    }
    Ok(())
}
