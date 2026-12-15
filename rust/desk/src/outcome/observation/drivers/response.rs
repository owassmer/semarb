//! Predict the following publisher return from an already observed book
//! innovation. Fit through the origin in log returns: neither sign, scale,
//! nor a shared instrument identity is required.
use super::{f, lead_id, Commitment, EProcess, Midpoint, Series};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use view::{Key, Stamp};

// Indexed counterparts of the public stream and book guard sources.
// The publisher identity is shared by the entire response graph.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Source {
    Publication,
    Book(String, Key),
}

#[derive(Default, Clone)]
pub(super) struct Responses {
    last: BTreeMap<Source, Midpoint>,
    fits: BTreeMap<Source, Fit>,
    pending: BTreeMap<Source, Trial>,
    live: BTreeMap<Source, Prediction>,
}

#[derive(Clone)]
struct Fit {
    alpha: f64,
    xx: f64,
    xy: f64,
    score: EProcess,
    incremental: EProcess,
}

#[derive(Clone)]
struct Trial {
    source: Midpoint,
    change: f64,
    forecast: Option<f64>,
    cut: u64,
    issued: Stamp,
    reference_ms: i64,
    reference: f64,
}

#[derive(Clone)]
pub(super) struct Prediction {
    pub cut: u64,
    pub reference_ms: i64,
    pub reference: f64,
    pub movement: f64,
    pub slope: f64,
    pub residual: f64,
    pub baseline: f64,
}

impl Responses {
    // Resolve before looking at whether the source has moved again. A
    // missing or quiet *next* book must not select the scored outcomes.
    pub fn resolve(
        &mut self,
        series: &Series,
        target_ns: i128,
        spot: f64,
        cut: u64,
        stamp: Stamp,
        commitment: &mut Commitment,
    ) {
        self.withdraw(series, commitment);
        // Both forecasts were frozen before this label. An external
        // source must also beat the publisher's own fitted dynamics.
        let own = self
            .pending
            .get(&Source::Publication)
            .and_then(|t| t.forecast);
        for (book, trial) in std::mem::take(&mut self.pending) {
            let fit = self.fits.get_mut(&book).expect("issued response fit");
            if cut <= trial.cut
                || stamp.monotonic_ns <= trial.issued.monotonic_ns
                || target_ns <= i128::from(trial.issued.wall_ns)
                || target_ns > i128::from(stamp.wall_ns)
            {
                continue;
            }
            let actual = spot.ln() - trial.reference.ln();
            if let Some(prediction) = trial.forecast {
                fit.score.update(actual, prediction, fit.alpha);
                if book != Source::Publication {
                    // With no active publisher innovation its forecast is
                    // persistence. Keep that trial in the comparison too.
                    match own {
                        Some(value) => {
                            fit.incremental
                                .update(actual - value, prediction - value, fit.alpha)
                        }
                        None => fit.incremental.update(actual, prediction, fit.alpha),
                    }
                }
            }
            fit.xx += trial.change * trial.change;
            fit.xy += trial.change * actual;
        }
    }

    pub fn observe(
        &mut self,
        book: &Source,
        source: Option<Midpoint>,
        anchor: &Anchor,
        allocate: impl FnOnce() -> Result<f64, String>,
    ) -> Result<Option<f64>, String> {
        let Some(source) = source.filter(|t| {
            t.value.is_finite()
                && t.value > 0.0
                && (t.cut < anchor.cut || (*book == Source::Publication && t.cut == anchor.cut))
                && t.wall_ns <= anchor.stamp.wall_ns
        }) else {
            self.last.remove(book);
            return Ok(None);
        };
        let Some(old) = self.last.insert(book.clone(), source) else {
            return Ok(None);
        };
        if source.cut <= old.cut || source.wall_ns < old.wall_ns {
            return Ok(None);
        }
        let change = source.value.ln() - old.value.ln();
        if change != 0.0 && i128::from(anchor.at_ms) * 1_000_000 <= i128::from(anchor.stamp.wall_ns)
        {
            let fit = match self.fits.entry(book.clone()) {
                std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
                std::collections::btree_map::Entry::Vacant(entry) => entry.insert(Fit {
                    alpha: allocate()?,
                    xx: 0.0,
                    xy: 0.0,
                    score: EProcess::default(),
                    incremental: EProcess::default(),
                }),
            };
            if !fit.score.refuted && !fit.incremental.refuted {
                let forecast = if fit.xx > 0.0 {
                    Some(change * (fit.xy / fit.xx))
                } else {
                    None
                };
                if let Some(movement) = forecast.filter(|_| {
                    fit.score.is_promoted(fit.alpha)
                        && (*book == Source::Publication || fit.incremental.is_promoted(fit.alpha))
                }) {
                    let score = &fit.score;
                    // Prequential error already includes estimation error.
                    // Inflate uncertainty at high leverage.
                    let leverage = change * change / fit.xx;
                    self.live.insert(
                        book.clone(),
                        Prediction {
                            cut: source.cut,
                            reference_ms: anchor.at_ms,
                            reference: anchor.spot,
                            movement,
                            slope: fit.xy / fit.xx,
                            residual: score.sum_e2 / f(score.trials) * (1.0 + leverage),
                            baseline: score.sum_r2 / f(score.trials),
                        },
                    );
                }
                self.pending.insert(
                    book.clone(),
                    Trial {
                        source,
                        change,
                        forecast,
                        cut: anchor.cut,
                        issued: anchor.stamp,
                        reference_ms: anchor.at_ms,
                        reference: anchor.spot,
                    },
                );
            }
        }
        Ok(Some(old.value))
    }

    pub fn promoted(&self) -> impl Iterator<Item = (&Source, &Prediction)> {
        self.live.iter()
    }

    pub fn commit(&self, series: &Series, commitment: &mut Commitment) {
        for (book, prediction) in self.promoted() {
            let trial = &self.pending[book];
            let mut hash = Sha256::new();
            hash.update(trial.cut.to_le_bytes());
            hash.update(trial.source.wall_ns.to_le_bytes());
            hash.update(trial.source.value.to_le_bytes());
            hash.update(trial.reference_ms.to_le_bytes());
            hash.update(prediction.slope.to_le_bytes());
            hash.update(trial.issued.wall_ns.to_le_bytes());
            hash.update(trial.issued.monotonic_ns.to_le_bytes());
            hash.update(prediction.cut.to_le_bytes());
            hash.update(prediction.reference_ms.to_le_bytes());
            for v in [
                prediction.reference,
                prediction.movement,
                prediction.residual,
                prediction.baseline,
            ] {
                hash.update(v.to_le_bytes());
            }
            commitment.set(response_key(series, book), Some(hash.finalize().into()));
        }
    }

    pub fn withdraw(&mut self, series: &Series, commitment: &mut Commitment) {
        for source in self.live.keys() {
            commitment.set(response_key(series, source), None);
        }
        self.live.clear();
    }

    pub fn retire(
        &mut self,
        series: &Series,
        applies: &impl Fn(&str, &Key) -> bool,
        commitment: &mut Commitment,
    ) -> bool {
        let mut changed = false;
        let remove = |source: &Source| matches!(source,Source::Book(who,key) if applies(who,key));
        self.last.retain(|source, _| !remove(source));
        self.pending.retain(|book, _| {
            if !remove(book) {
                return true;
            }
            if self.live.remove(book).is_some() {
                commitment.set(response_key(series, book), None);
                changed = true;
            }
            false
        });
        self.fits.retain(|source, _| !remove(source));
        changed
    }
}

pub(super) struct Anchor {
    pub cut: u64,
    pub stamp: Stamp,
    pub at_ms: i64,
    pub spot: f64,
}

fn response_key(series: &Series, book: &Source) -> [u8; 32] {
    match book {
        Source::Publication => super::identity(b"self-response", series).finalize().into(),
        Source::Book(origin, key) => {
            lead_id(b"response", &(series.clone(), origin.clone(), key.clone()))
        }
    }
}
