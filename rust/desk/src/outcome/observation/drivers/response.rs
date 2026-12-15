//! Signed responses to earlier public evidence. A source can reprice the
//! current cut without replacing a forecast that is awaiting its label.
use super::{allocate, f, identity, lead_id, Commitment, EProcess, Midpoint, Path, Public, Series};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use view::{Key, Stamp};

// The next publication can be irregular. Later horizons are disjoint
// blocks of contractual whole seconds: second 2, seconds 3..4, 5..8, ...
// classified(wire_fact): milliseconds per contractual second.
const SECOND: i64 = 1000;
const NEXT: i64 = 1;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Source {
    Publication,
    Stream(Series),
    Book(String, Key),
}

#[derive(Clone, Copy)]
pub(super) struct Anchor {
    pub cut: u64,
    pub stamp: Stamp,
    pub at_ms: i64,
    pub spot: f64,
}

impl Anchor {
    pub fn point(self) -> Midpoint {
        Midpoint {
            value: self.spot,
            cut: self.cut,
            wall_ns: self.stamp.wall_ns,
            monotonic_ns: self.stamp.monotonic_ns,
            at_ms: Some(self.at_ms),
        }
    }
}

#[derive(Clone, Default)]
pub(super) struct Responses {
    last: BTreeMap<Source, Midpoint>,
    horizons: BTreeMap<i64, Horizon>,
    anchor: Option<Anchor>,
    first_ms: Option<i64>,
}

#[derive(Clone, Default)]
struct Horizon {
    fits: BTreeMap<Source, Fit>,
    pending: Option<Batch>,
    live: BTreeMap<Source, Prediction>,
    own: Option<f64>,
}

#[derive(Clone)]
struct Batch {
    anchor: Anchor,
    trials: BTreeMap<Source, Trial>,
}

#[derive(Clone)]
struct Trial {
    change: f64,
    forecast: Option<f64>,
    benchmark: Option<f64>,
    issued: Midpoint,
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
pub(super) struct Prediction {
    pub source: Midpoint,
    pub reference_ms: i64,
    pub reference: f64,
    pub movement: f64,
    pub slope: f64,
    pub residual: f64,
    pub baseline: f64,
}

impl Fit {
    fn score(&mut self, trial: Trial, actual: f64) {
        if let Some(prediction) = trial.forecast {
            self.score.update(actual, prediction, self.alpha);
            if let Some(own) = trial.benchmark {
                self.incremental
                    .update(actual - own, prediction - own, self.alpha);
            }
        }
        self.xx += trial.change * trial.change;
        self.xy += trial.change * actual;
    }
}

pub(super) fn block(reference_ms: i64, horizon: i64) -> Option<(i64, i64)> {
    let start = reference_ms.div_euclid(SECOND);
    let first = start
        .checked_add(horizon / 2)?
        .checked_add(1)?
        .checked_mul(SECOND)?;
    let last = start.checked_add(horizon)?.checked_mul(SECOND)?;
    Some((first, last))
}

impl Horizon {
    fn resolve(&mut self, horizon: i64, now: Anchor, path: &Path) {
        self.own = None;
        let Some(batch) = self.pending.as_ref() else {
            return;
        };
        let (first, last) = if horizon == NEXT {
            (now.at_ms, now.at_ms)
        } else {
            let Some(range) = block(batch.anchor.at_ms, horizon) else {
                return;
            };
            range
        };
        if last > now.at_ms {
            return;
        }
        let batch = self.pending.take().expect("due response batch");
        if now.cut <= batch.anchor.cut
            || now.stamp.monotonic_ns <= batch.anchor.stamp.monotonic_ns
            || i128::from(last) * 1_000_000 > i128::from(now.stamp.wall_ns)
        {
            return;
        }
        let label = if horizon == NEXT {
            now.spot
        } else {
            let (observed, sum) = path.count_and_sum_in(first, last);
            if i64::try_from(observed) != Ok(horizon / 2)
                || path.disputed.range(first..=last).next().is_some()
            {
                return;
            }
            sum / f(observed)
        };
        if !(label > 0.0 && label.is_finite()) {
            return;
        }
        let actual = label.ln() - batch.anchor.spot.ln();
        for (source, trial) in batch.trials {
            if now.cut > trial.issued.cut
                && now.stamp.monotonic_ns > trial.issued.monotonic_ns
                && i128::from(first) * 1_000_000
                    > i128::from(trial.issued.wall_ns.max(batch.anchor.stamp.wall_ns))
            {
                self.fits
                    .get_mut(&source)
                    .expect("issued response fit")
                    .score(trial, actual);
            }
        }
    }

    fn issue(
        &mut self,
        source: &Source,
        input: Midpoint,
        change: f64,
        anchor: Anchor,
        allocate: &mut impl FnMut() -> Result<f64, String>,
    ) -> Result<(), String> {
        let fit = match self.fits.entry(source.clone()) {
            std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
            std::collections::btree_map::Entry::Vacant(e) => e.insert(Fit {
                alpha: allocate()?,
                xx: 0.0,
                xy: 0.0,
                score: EProcess::default(),
                incremental: EProcess::default(),
            }),
        };
        if fit.score.refuted || fit.incremental.refuted {
            return Ok(());
        }
        let forecast = if fit.xx > 0.0 {
            Some(change * (fit.xy / fit.xx))
        } else {
            None
        };
        let benchmark = if *source == Source::Publication {
            self.own = forecast;
            None
        } else {
            // With no innovation the publisher predicts persistence.
            self.own.or(Some(0.0))
        };
        if let Some(movement) = forecast.filter(|_| {
            fit.score.is_promoted(fit.alpha)
                && (benchmark.is_none() || fit.incremental.is_promoted(fit.alpha))
        }) {
            let leverage = change * change / fit.xx;
            self.live.insert(
                source.clone(),
                Prediction {
                    source: input,
                    reference_ms: anchor.at_ms,
                    reference: anchor.spot,
                    movement,
                    slope: fit.xy / fit.xx,
                    residual: fit.score.sum_e2 / f(fit.score.trials) * (1.0 + leverage),
                    baseline: fit.score.sum_r2 / f(fit.score.trials),
                },
            );
        }
        // Only the first issue in a non-overlapping interval enters
        // calibration. Live replacements never rewrite the held-out trial.
        let batch = self.pending.get_or_insert_with(|| Batch {
            anchor,
            trials: BTreeMap::new(),
        });
        if batch.anchor.cut == anchor.cut && batch.anchor.at_ms == anchor.at_ms {
            batch.trials.entry(source.clone()).or_insert(Trial {
                change,
                forecast,
                benchmark,
                issued: input,
            });
        }
        Ok(())
    }
}

impl Responses {
    pub fn resolve(
        &mut self,
        series: &Series,
        now: Anchor,
        path: &Path,
        commitment: &mut Commitment,
    ) {
        self.withdraw(series, commitment);
        self.anchor = Some(now);
        self.first_ms.get_or_insert(now.at_ms);
        for (&horizon, state) in &mut self.horizons {
            state.resolve(horizon, now, path);
        }
    }

    pub fn observe(
        &mut self,
        source: &Source,
        input: Option<Midpoint>,
        anchor: &Anchor,
        allocate: impl FnMut() -> Result<f64, String>,
    ) -> Result<Option<f64>, String> {
        let Some(point) = input.filter(|t| {
            t.value.is_finite()
                && t.value > 0.0
                && (t.cut < anchor.cut || (*source == Source::Publication && t.cut == anchor.cut))
                && t.monotonic_ns <= anchor.stamp.monotonic_ns
                && t.wall_ns <= anchor.stamp.wall_ns
        }) else {
            self.last.remove(source);
            return Ok(None);
        };
        let Some(old) = self.last.insert(source.clone(), point) else {
            return Ok(None);
        };
        if point.cut <= old.cut
            || point.wall_ns < old.wall_ns
            || point.monotonic_ns <= old.monotonic_ns
        {
            return Ok(None);
        }
        self.issue(source, point, point.value.ln() - old.value.ln(), allocate)?;
        Ok(Some(old.value))
    }

    fn issue(
        &mut self,
        source: &Source,
        input: Midpoint,
        change: f64,
        mut allocate: impl FnMut() -> Result<f64, String>,
    ) -> Result<(), String> {
        let Some(anchor) = self.anchor else {
            return Ok(());
        };
        if change == 0.0 || i128::from(anchor.at_ms) * 1_000_000 > i128::from(anchor.stamp.wall_ns)
        {
            return Ok(());
        }
        let history = anchor
            .at_ms
            .abs_diff(self.first_ms.expect("anchored response history"));
        let mut horizon = NEXT;
        while let Some((first, _)) = block(anchor.at_ms, horizon) {
            if i128::from(first) * 1_000_000 > i128::from(input.wall_ns.max(anchor.stamp.wall_ns)) {
                self.horizons.entry(horizon).or_default().issue(
                    source,
                    input,
                    change,
                    anchor,
                    &mut allocate,
                )?;
            }
            let Some(next) = horizon.checked_mul(2) else {
                break;
            };
            if next.unsigned_abs() > history / SECOND.unsigned_abs() {
                break;
            }
            horizon = next;
        }
        Ok(())
    }

    pub fn promoted(&self) -> impl Iterator<Item = (i64, &Source, &Prediction)> {
        self.horizons
            .iter()
            .flat_map(|(&h, state)| state.live.iter().map(move |(s, p)| (h, s, p)))
    }

    pub fn commit(&self, series: &Series, commitment: &mut Commitment) {
        for (h, source, prediction) in self.promoted() {
            publish(series, h, source, prediction, commitment);
        }
    }

    pub fn withdraw(&mut self, series: &Series, commitment: &mut Commitment) {
        for (&h, state) in &mut self.horizons {
            for source in state.live.keys() {
                commitment.set(response_key(series, h, source), None);
            }
            state.live.clear();
        }
    }

    pub fn retire(
        &mut self,
        series: &Series,
        applies: &impl Fn(&str, &Key) -> bool,
        commitment: &mut Commitment,
    ) -> bool {
        self.remove(
            series,
            &|source| matches!(source,Source::Book(who,key) if applies(who,key)),
            commitment,
        )
    }

    fn remove(
        &mut self,
        series: &Series,
        remove: &impl Fn(&Source) -> bool,
        commitment: &mut Commitment,
    ) -> bool {
        self.last.retain(|source, _| !remove(source));
        let mut changed = false;
        for (&h, state) in &mut self.horizons {
            if let Some(batch) = &mut state.pending {
                batch.trials.retain(|source, _| !remove(source));
            }
            state.live.retain(|source, _| {
                if !remove(source) {
                    return true;
                }
                commitment.set(response_key(series, h, source), None);
                changed = true;
                false
            });
            state.fits.retain(|source, _| !remove(source));
        }
        changed
    }
}

fn response_key(series: &Series, horizon: i64, source: &Source) -> [u8; 32] {
    let key: [u8; 32] = match source {
        Source::Publication => identity(b"self-response", series).finalize().into(),
        Source::Book(origin, key) => {
            lead_id(b"response", &(series.clone(), origin.clone(), key.clone()))
        }
        Source::Stream(other) => identity(b"publisher-response", series)
            .chain_update(identity(b"input", other).finalize())
            .finalize()
            .into(),
    };
    Sha256::new()
        .chain_update(key)
        .chain_update(horizon.to_le_bytes())
        .finalize()
        .into()
}

fn publish(
    series: &Series,
    horizon: i64,
    source: &Source,
    p: &Prediction,
    commitment: &mut Commitment,
) {
    let mut hash = Sha256::new();
    hash.update(p.source.cut.to_le_bytes());
    hash.update(p.source.wall_ns.to_le_bytes());
    hash.update(p.source.monotonic_ns.to_le_bytes());
    if let Some(at) = p.source.at_ms {
        hash.update(at.to_le_bytes());
    }
    hash.update(p.reference_ms.to_le_bytes());
    for v in [
        p.source.value,
        p.reference,
        p.slope,
        p.movement,
        p.residual,
        p.baseline,
    ] {
        hash.update(v.to_le_bytes());
    }
    commitment.set(
        response_key(series, horizon, source),
        Some(hash.finalize().into()),
    );
}

// Every publisher occupies one position in receipt order. A new move
// tests only targets that have advanced since the last source observation
// and replaces any still-live forecasts from that same source.
#[derive(Default, Clone)]
pub(super) struct Network {
    order: BTreeMap<u128, Series>,
    latest: BTreeMap<Series, (u128, Anchor)>,
    dependents: BTreeMap<Series, BTreeSet<Series>>,
    live: BTreeMap<Series, BTreeSet<Series>>,
    generation: u128,
}

impl Public {
    pub(in crate::outcome::observation) fn publisher_users(
        &self,
        series: &Series,
    ) -> impl Iterator<Item = &Series> {
        self.network.live.get(series).into_iter().flatten()
    }

    pub(super) fn invalidate_publisher(&mut self, series: &Series) {
        let net = &mut self.network;
        if let Some((id, _)) = net.latest.remove(series) {
            net.order.remove(&id);
        }
        net.live.remove(series);
        let key = Source::Stream(series.clone());
        for target in net.dependents.remove(series).into_iter().flatten() {
            if let Some(responses) = self.responses.get_mut(&target) {
                if responses.remove(&target, &|s| *s == key, &mut self.commitment) {
                    self.leads.record(&target);
                }
            }
        }
        if let Some(mut old) = self.responses.remove(series) {
            old.withdraw(series, &mut self.commitment);
            self.leads.record(series);
        }
    }

    pub(super) fn propagate(&mut self, series: &Series, now: Anchor) -> Result<(), String> {
        let net = &mut self.network;
        net.generation += 1;
        net.order.insert(net.generation, series.clone());
        let Some((id, old)) = net.latest.insert(series.clone(), (net.generation, now)) else {
            return Ok(());
        };
        net.order.remove(&id);
        let mut targets = net
            .live
            .remove(series)
            .into_iter()
            .flatten()
            .collect::<BTreeSet<_>>();
        let change = now.spot.ln() - old.spot.ln();
        let causal = now.cut > old.cut
            && now.stamp.monotonic_ns > old.stamp.monotonic_ns
            && now.stamp.wall_ns >= old.stamp.wall_ns
            && i128::from(now.at_ms) * 1_000_000 <= i128::from(now.stamp.wall_ns);
        if change != 0.0 && causal {
            targets.extend(
                net.order
                    .range((id + 1)..net.generation)
                    .map(|(_, target)| target.clone()),
            );
        }
        let input = Source::Stream(series.clone());
        for target in targets {
            let Some(responses) = self.responses.get_mut(&target) else {
                continue;
            };
            let mut changed = false;
            for (&h, state) in &mut responses.horizons {
                if state.live.remove(&input).is_some() {
                    self.commitment.set(response_key(&target, h, &input), None);
                    changed = true;
                }
            }
            if let Some(anchor) = responses.anchor.filter(|a| {
                causal
                    && change != 0.0
                    && a.cut < now.cut
                    && a.stamp.monotonic_ns < now.stamp.monotonic_ns
                    && a.stamp.wall_ns <= now.stamp.wall_ns
            }) {
                net.dependents
                    .entry(series.clone())
                    .or_default()
                    .insert(target.clone());
                responses.issue(&input, now.point(), change, || {
                    allocate(self.risk, &mut self.nominations)
                })?;
                for (&h, state) in &responses.horizons {
                    if let Some(prediction) = state.live.get(&input) {
                        debug_assert_eq!(prediction.reference_ms, anchor.at_ms);
                        publish(&target, h, &input, prediction, &mut self.commitment);
                        net.live
                            .entry(series.clone())
                            .or_default()
                            .insert(target.clone());
                        changed = true;
                    }
                }
            }
            if changed {
                self.leads.record(&target);
            }
        }
        Ok(())
    }
}
