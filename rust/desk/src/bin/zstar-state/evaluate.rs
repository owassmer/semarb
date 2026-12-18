//! Format-6 cross-tape and prospective evaluation (`zstar-state evaluate`, Pillar 6).
//!
//! Scores a saved Format-6 checkpoint on any Format-6 example set:
//! - Default (`--diagnostic false`): enforces strict causality (`same tape => obs.cut > through`;
//!   `different tape => obs.at.wall_ns > max_maturity_wall_ns`), unblocking cross-day evaluation
//!   even when the target tape restarts at `cut = 0` while refusing overlapping or past tapes.
//! - Explicit `--diagnostic true`: runs retrospective diagnostic scoring clearly marked
//!   `"diagnostic": true` in the report (never for prospective claims).

use super::score::{label, Filled, Outcome, Report};
use latent::world::{
    dataset::{Reader, Reference},
    device, Example, FillObservation, Lesson, Query, Target, Trainer,
};
use serde_json::json;
use std::{collections::BTreeMap, fs::File, path::PathBuf, sync::Arc, time::Instant};

pub(super) struct EvaluateOptions {
    pub checkpoint: PathBuf,
    pub rows: PathBuf,
    pub reader: PathBuf,
    pub report: PathBuf,
    pub device: String,
    pub batch: usize,
    pub readings: Option<PathBuf>,
    pub diagnostic: bool,
}

impl EvaluateOptions {
    pub(super) fn parse(mut args: impl Iterator<Item = String>) -> Result<Self, String> {
        let mut fields = BTreeMap::new();
        while let Some(flag) = args.next() {
            let value = args
                .next()
                .ok_or_else(|| format!("missing {flag} value"))?;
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
        let checkpoint = path("--checkpoint")?;
        let rows = path("--rows")?;
        let reader = path("--reader")?;
        let report = path("--report")?;
        let device = match fields.remove("--device") {
            Some(d) => d,
            None => "flex".into(),
        };
        let batch: usize = match fields.remove("--batch") {
            Some(b) => b.parse().map_err(|_| "invalid --batch")?,
            None => 256,
        };
        if batch == 0 {
            return Err("invalid --batch".into());
        }
        let readings = fields.remove("--readings").map(PathBuf::from);
        let diagnostic = match fields.remove("--diagnostic").as_deref() {
            None | Some("false") => false,
            Some("true") => true,
            Some(other) => return Err(format!("--diagnostic takes true or false, not {other}")),
        };
        if !fields.is_empty() {
            return Err(format!("unknown arguments: {:?}", fields.keys()));
        }
        Ok(Self {
            checkpoint,
            rows,
            reader,
            report,
            device,
            batch,
            readings,
            diagnostic,
        })
    }
}

struct PendingEval {
    query: Query,
    outcome: Outcome,
    table: Option<Reference>,
}

pub(super) fn run(options: EvaluateOptions) -> Result<(), String> {
    let started = Instant::now();
    let set = Reader::open(&options.rows)?;
    let dev = device(&options.device)?;
    let (mut trainer, checkpoint_sha256) =
        Trainer::resume(&options.reader, dev, &options.checkpoint)?;
    if let Some(root) = &options.readings {
        trainer.keep_readings(root);
    }
    trainer.fix_reader()?;

    let mut report = Report {
        rows: Some((set.extent().segments, set.extent().rows)),
        withdrawn_rows: set.withdrawals()?,
        checkpoint_sha256: Some(checkpoint_sha256),
        trained_through: trainer.lineage().through,
        ..Report::default()
    };
    let mut censored_survival_rows: u64 = 0;
    let mut interval_fill_rows: u64 = 0;
    let mut refused_causal_rows: u64 = 0;

    for segment in 0..set.extent().segments {
        let mut pending: Vec<PendingEval> = Vec::new();
        let mut lessons: Vec<Arc<Lesson>> = Vec::new();
        for row in set.segment(segment)? {
            let Example { target, .. } = row.example;
            match target {
                Target::Scalar { query, value, cell } => {
                    if !options.diagnostic && trainer.validate_observation(&query.observation).is_err() {
                        refused_causal_rows += 1;
                        continue;
                    }
                    if super::score::partial(query.measure) {
                        report.conditional_partial += 1;
                    } else {
                        pending.push(PendingEval {
                            query,
                            outcome: Outcome::Scalar { value, cell },
                            table: row.table,
                        });
                    }
                }
                Target::Fill { query, outcome } => {
                    if !options.diagnostic && trainer.validate_observation(&query.observation).is_err() {
                        refused_causal_rows += 1;
                        continue;
                    }
                    match outcome {
                        FillObservation::Observed { filled } => {
                            let order =
                                query.action.as_ref().ok_or("a fill without its order")?;
                            let f = Filled::of(&filled, &order.quantity)?;
                            pending.push(PendingEval {
                                query,
                                outcome: Outcome::Fill(f),
                                table: row.table,
                            });
                        }
                        FillObservation::RightCensoredEmpty { .. }
                        | FillObservation::RightCensoredPartial { .. } => {
                            censored_survival_rows += 1;
                        }
                        FillObservation::Interval { .. } => {
                            interval_fill_rows += 1;
                        }
                    }
                }
                Target::Native { domain, compatible } => {
                    if !options.diagnostic
                        && domain
                            .scope
                            .iter()
                            .any(|o| trainer.validate_observation(o).is_err())
                    {
                        refused_causal_rows += 1;
                        continue;
                    }
                    let first = domain.scope.first().ok_or("empty scope")?;
                    let forecast = if options.diagnostic {
                        trainer.distribution_diagnostic(&domain)?.0
                    } else {
                        trainer.distribution(&domain)?
                    };
                    report.native.observe(&forecast, &compatible, first.one_in)?;
                    report.predictions += 1;
                    *report.targets.entry("native".to_owned()).or_default() += 1;
                }
                Target::Reading(lesson) => {
                    if !options.diagnostic {
                        lessons.push(lesson);
                    }
                }
                Target::Decision(_) => {}
            }
        }
        for batch in pending.chunks(options.batch) {
            let queries: Vec<Query> = batch.iter().map(|h| h.query.clone()).collect();
            let estimates = if options.diagnostic {
                trainer.predict_diagnostic(&queries)?
            } else {
                trainer.predict(&queries)?
            };
            for (item, est) in batch.iter().zip(estimates) {
                report.predictions += 1;
                *report.targets.entry(label(&item.query)).or_default() += 1;
                report.score(&item.query, est, item.outcome, item.table)?;
            }
        }
        for batch in lessons.chunks(options.batch) {
            if let Ok(scores) = trainer.lesson_scores(batch) {
                report.add_lessons(scores)?;
            }
        }
    }

    report.wall_ns = started.elapsed().as_nanos();
    let payload = json!({
        "diagnostic": options.diagnostic,
        "checkpoint_sha256": checkpoint_sha256,
        "trained_tape": trainer.lineage().trained_tape,
        "trained_through": trainer.lineage().through,
        "max_maturity_wall_ns": trainer.lineage().max_maturity_wall_ns,
        "refused_causal_rows": refused_causal_rows,
        "censored_survival_rows": censored_survival_rows,
        "interval_fill_rows": interval_fill_rows,
        "report": report,
    });
    let file = File::options()
        .write(true)
        .create_new(true)
        .open(&options.report)
        .map_err(|e| format!("{}: {e}", options.report.display()))?;
    serde_json::to_writer_pretty(file, &payload).map_err(|e| e.to_string())?;
    println!("{payload}");
    Ok(())
}
