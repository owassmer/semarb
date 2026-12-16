//! Keep only the sufficient statistics of a revocable grade. Each series
//! has one receipt order, even when several claims taught it in one step.
//! Rebuild only affected scores on withdrawal so floating point reductions
//! and percentiles exactly match a cold pass over surviving labels.
use super::{Estimate, LessonScore, Query, Report, Score};
use std::collections::{BTreeMap, BTreeSet};
use view::Key;

#[derive(Clone, Ord, PartialOrd, Eq, PartialEq)]
pub(crate) enum Series {
    Target(String),
    Lesson(String),
}

pub(crate) enum Credit {
    Example,
    Overlap,
    Prediction(Fix),
    Reading(LessonScore),
}

pub(crate) struct Fix {
    y: f64,
    p: f64,
    anchors: [Option<f32>; 2],
    one_in: u64,
}

impl Fix {
    pub(crate) fn new(q: &Query, p: Estimate, y: f32) -> Result<Self, String> {
        let full = q.bounded().ok_or("unbounded settlement score")?;
        let one_in = match &q.action {
            Some(a) => a.one_in,
            None => q.observation.one_in,
        };
        let y = f64::from(y) / f64::from(full);
        if !(0.0..=1.0).contains(&y)
            || !p.mean.is_finite()
            || p.fill.is_some()
            || one_in == 0
            || !(full > 0. && full.is_finite())
        {
            return Err("invalid bounded settlement score".into());
        }
        Ok(Self {
            y,
            p: (p.mean / f64::from(full)).clamp(f64::EPSILON, 1. - f64::EPSILON),
            anchors: q.anchors().map(|a| a.map(|value| value / full)),
            one_in,
        })
    }

    pub(super) fn add(&self, s: &mut Score) {
        let Self {
            y,
            p,
            anchors,
            one_in,
        } = *self;
        s.observed += 1;
        s.weight += u128::from(one_in);
        s.bounded_n += 1;
        s.bounded_sum_squared_error += (y - p).powi(2);
        s.bounded_log_score -= y * p.ln() + (1. - y) * (1. - p).ln();
        for (pair, anchor) in s.bounded_mean.iter_mut().zip(anchors) {
            if let Some(a) = anchor {
                pair.add(y, p, f64::from(a), one_in);
            }
        }
    }
}

impl Series {
    fn apply(&self, r: &mut Report, credit: &Credit) -> Result<(), String> {
        match self {
            Self::Target(name) => {
                *r.targets.entry(name.clone()).or_default() += 1;
                match credit {
                    Credit::Example => {}
                    Credit::Overlap => r.overlap_with_training += 1,
                    Credit::Prediction(fix) => fix.add(r.test.entry(name.clone()).or_default()),
                    Credit::Reading(_) => return Err("reading on a scalar target".into()),
                }
            }
            Self::Lesson(task) => {
                *r.lessons.entry(task.clone()).or_default() += 1;
                match credit {
                    Credit::Example => {}
                    Credit::Overlap => r.lessons_in_training_evidence += 1,
                    Credit::Reading(score) => r.add_lesson(task, score)?,
                    Credit::Prediction(_) => return Err("scalar prediction on a reading".into()),
                }
            }
        }
        Ok(())
    }

    fn clear(&self, r: &mut Report) {
        match self {
            Self::Target(name) => {
                r.targets.remove(name);
                r.test.remove(name);
            }
            Self::Lesson(task) => {
                r.lessons.remove(task);
                r.lesson_nll.remove(task);
                r.lesson_uniform.remove(task);
                r.lesson_spread.remove(task);
            }
        }
    }
}

#[derive(Default)]
pub(crate) struct Grades {
    next: u64,
    by_claim: BTreeMap<Key, Vec<(Series, u64)>>,
    by_series: BTreeMap<Series, BTreeMap<u64, Credit>>,
}

impl Grades {
    pub(crate) fn record(
        &mut self,
        report: &mut Report,
        claims: &[Key],
        series: Series,
        credit: Credit,
    ) -> Result<(), String> {
        if claims.is_empty() {
            return Err("settlement without a subject".into());
        }
        series.apply(report, &credit)?;
        for claim in claims {
            self.by_claim
                .entry(claim.clone())
                .or_default()
                .push((series.clone(), self.next));
        }
        self.by_series
            .entry(series)
            .or_default()
            .insert(self.next, credit);
        self.next += 1;
        Ok(())
    }

    pub(crate) fn withdraw(&mut self, report: &mut Report, claim: &Key) -> Result<(), String> {
        let Some(labels) = self.by_claim.remove(claim) else {
            return Ok(());
        };
        let mut dirty = BTreeSet::new();
        for (series, id) in labels {
            let scores = self
                .by_series
                .get_mut(&series)
                .ok_or("missing grading series")?;
            // An earlier member of a joint question may already have withdrawn it.
            let Some(removed) = scores.remove(&id) else {
                continue;
            };
            report.withdrawn_targets += 1;
            if matches!(removed, Credit::Overlap) {
                Self::remove_overlap(report, &series);
            }
            dirty.insert(series);
        }
        for series in dirty {
            let scores = self
                .by_series
                .get(&series)
                .ok_or("missing grading series")?;
            series.clear(report);
            for value in scores.values() {
                if matches!(value, Credit::Overlap) {
                    Self::remove_overlap(report, &series);
                }
                series.apply(report, value)?;
            }
        }
        Ok(())
    }

    fn remove_overlap(report: &mut Report, series: &Series) {
        match series {
            Series::Target(_) => report.overlap_with_training -= 1,
            Series::Lesson(_) => report.lessons_in_training_evidence -= 1,
        }
    }
}
