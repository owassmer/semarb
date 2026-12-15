//! Signed responses to earlier public evidence. A source can reprice the
//! current cut without replacing a forecast that is awaiting its label.
use super::{allocate, f, identity, lead_id, Commitment, EProcess, Midpoint, Path, Public, Series};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use view::{Key, Stamp};

// Score only the fixing samples a prediction prices, in disjoint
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
    horizons: BTreeMap<i64, Horizon>,
    anchor: Option<Anchor>,
    first_ms: Option<i64>,
}

#[derive(Clone, Default)]
struct Horizon {
    fits: BTreeMap<Source, Fit>,
    pending: BTreeMap<i64, BTreeMap<Source, Trial>>,
    live: BTreeMap<Source, Prediction>,
    own: Option<f64>,
}

#[derive(Clone)]
struct Trial {
    anchor: Anchor,
    change: f64,
    forecast: Option<f64>,
    benchmark: Option<f64>,
    issued: Midpoint,
}

#[derive(Clone)]
struct Fit {
    pending: bool,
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
        while self
            .pending
            .first_key_value()
            .is_some_and(|(&last, _)| last <= now.at_ms)
        {
            let (last, trials) = self.pending.pop_first().expect("due forecasts");
            let first = last - (horizon / 2 - 1).max(0) * SECOND;
            // All trials due together share the same label, even when
            // different publishers issued at different subsecond cuts.
            let label = Self::label(path, first, last);
            for (source, trial) in trials {
                let fit = self.fits.get_mut(&source).expect("issued response fit");
                fit.pending = false;
                let Some(value) = label else {
                    continue;
                };
                if now.cut > trial.issued.cut.max(trial.anchor.cut)
                    && now.stamp.monotonic_ns
                        > trial
                            .issued
                            .monotonic_ns
                            .max(trial.anchor.stamp.monotonic_ns)
                    && i128::from(last) * 1_000_000 <= i128::from(now.stamp.wall_ns)
                    && i128::from(first) * 1_000_000
                        > i128::from(trial.issued.wall_ns.max(trial.anchor.stamp.wall_ns))
                {
                    let actual = value.ln() - trial.anchor.spot.ln();
                    fit.score(trial, actual);
                }
            }
        }
    }

    fn label(path: &Path, first: i64, last: i64) -> Option<f64> {
        if path.disputed.range(first..=last).next().is_some() {
            return None;
        }
        let label = if first == last {
            super::q_f64(path.value(first)?)
        } else {
            let (observed, sum) = path.count_and_sum_in(first, last);
            if i64::try_from(observed) != Ok((last - first) / SECOND + 1) {
                return None;
            }
            sum / f(observed)
        };
        (label > 0.0 && label.is_finite()).then_some(label)
    }

    fn issue(
        &mut self,
        source: &Source,
        input: Midpoint,
        change: f64,
        anchor: Anchor,
        last: i64,
        allocate: &mut impl FnMut() -> Result<f64, String>,
    ) -> Result<(), String> {
        let fit = match self.fits.entry(source.clone()) {
            std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
            std::collections::btree_map::Entry::Vacant(e) => e.insert(Fit {
                alpha: allocate()?,
                pending: false,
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
        if !fit.pending {
            fit.pending = true;
            self.pending.entry(last).or_default().insert(
                source.clone(),
                Trial {
                    anchor,
                    change,
                    forecast,
                    benchmark,
                    issued: input,
                },
            );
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
    ) -> Option<Anchor> {
        self.withdraw(series, commitment);
        let previous = self.anchor.replace(now);
        self.first_ms.get_or_insert(now.at_ms);
        for (&horizon, state) in &mut self.horizons {
            state.resolve(horizon, now, path);
        }
        previous
    }

    pub fn observe(
        &mut self,
        source: &Source,
        input: Option<Midpoint>,
        previous: Option<(Midpoint, Anchor)>,
        allocate: impl FnMut() -> Result<f64, String>,
    ) -> Result<Option<f64>, String> {
        let (Some(point), Some((old, before)), Some(anchor)) = (input, previous, self.anchor)
        else {
            return Ok(None);
        };
        let usable = |p: Midpoint, a: Anchor| {
            p.value.is_finite()
                && p.value > 0.0
                && (p.cut < a.cut || (*source == Source::Publication && p.cut == a.cut))
                && p.monotonic_ns <= a.stamp.monotonic_ns
                && p.wall_ns <= a.stamp.wall_ns
        };
        if !usable(point, anchor) || !usable(old, before) {
            return Ok(None);
        }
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
        while let Some((first, last)) = block(anchor.at_ms, horizon) {
            if i128::from(first) * 1_000_000 > i128::from(input.wall_ns.max(anchor.stamp.wall_ns)) {
                self.horizons.entry(horizon).or_default().issue(
                    source,
                    input,
                    change,
                    anchor,
                    last,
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
        let mut changed = false;
        for (&h, state) in &mut self.horizons {
            state.pending.retain(|_, trials| {
                trials.retain(|source, _| !remove(source));
                !trials.is_empty()
            });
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
    order: BTreeMap<(u64, u128), Series>,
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
        // The same corrected measurement trained the book basis and
        // the signed responses. Retire only this publisher's incident rows.
        let start = (series.clone(), String::new(), (Vec::new(), Vec::new()));
        let keys = self
            .basis
            .range(start.clone()..)
            .take_while(|((s, ..), _)| s == series)
            .map(|(id, _)| id.clone())
            .collect::<Vec<_>>();
        for id in keys {
            self.basis.remove(&id);
            self.commitment.set(lead_id(b"basis", &id), None);
        }
        for rows in [&mut self.coherence, &mut self.studies] {
            let keys = rows
                .range(start.clone()..)
                .take_while(|((s, ..), _)| s == series)
                .map(|(id, _)| id.clone())
                .collect::<Vec<_>>();
            for id in keys {
                if rows.remove(&id).is_some_and(|c| c.is_promoted()) {
                    self.commitment.set(lead_id(b"coherence", &id), None);
                }
            }
        }
        self.leads.record(series);
        let net = &mut self.network;
        if let Some((id, old)) = net.latest.remove(series) {
            net.order.remove(&(old.cut, id));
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
        }
    }

    pub(super) fn propagate(&mut self, series: &Series, now: Anchor) -> Result<(), String> {
        let net = &mut self.network;
        net.generation += 1;
        net.order.insert((now.cut, net.generation), series.clone());
        let Some((id, old)) = net.latest.insert(series.clone(), (net.generation, now)) else {
            return Ok(());
        };
        net.order.remove(&(old.cut, id));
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
            // A receipt can contain thousands of simultaneous publications.
            // None can predict another on that cut. Query the open upper
            // endpoint directly instead of constructing all same-cut pairs.
            targets.extend(
                net.order
                    .range((old.cut, id + 1)..(now.cut, 0))
                    .filter(|((_, generation), _)| *generation > id)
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

#[cfg(test)]
mod tests {
    use super::super::super::{q_f64, tests::rows};
    use super::*;

    #[test]
    fn staggered_sources_freeze_independent_trials_and_require_every_sample() {
        let tape = rows();
        let rows = &tape[1..];
        let anchor = |i: usize| {
            let cut = u64::try_from(i + 1).unwrap();
            Anchor {
                cut,
                stamp: Stamp {
                    wall_ns: cut * 1_000_000_000,
                    monotonic_ns: cut,
                },
                at_ms: i64::try_from(cut).unwrap() * SECOND,
                spot: q_f64(&rows[i].value),
            }
        };
        let mut path = Path::default();
        let mut state = Horizon::default();
        let own = Source::Publication;
        let other = Source::Stream(Series {
            publisher: (b"publisher".to_vec(), b"control".to_vec()),
            id: b"opaque".to_vec(),
        });
        for i in 0..=5 {
            let now = anchor(i);
            path.note(now.at_ms, &rows[i].value);
            state.resolve(4, now, &path);
            if i == 0 || i == 1 {
                let end = block(now.at_ms, 4).unwrap().1;
                let change = now.spot.ln() - q_f64(&tape[i].value).ln();
                state
                    .issue(&own, now.point(), change, now, end, &mut || Ok(0.01))
                    .unwrap();
                if i == 1 {
                    state
                        .issue(&other, now.point(), change, now, end, &mut || Ok(0.01))
                        .unwrap();
                    assert_eq!(state.pending.len(), 2);
                }
            }
            if i == 4 {
                assert!(!state.fits[&own].pending && state.fits[&other].pending);
                assert_eq!(state.pending.len(), 1);
            }
        }
        assert!(state.pending.is_empty());
        assert!(!state.fits[&other].pending);
        let mut sparse = Path::default();
        sparse.note(anchor(3).at_ms, &rows[3].value);
        let first = anchor(3).at_ms;
        let last = anchor(4).at_ms;
        assert!(Horizon::label(&sparse, first, last).is_none());
        sparse.note(last, &rows[4].value);
        assert_eq!(
            Horizon::label(&sparse, first, last),
            Some((anchor(3).spot + anchor(4).spot) / 2.0)
        );
        sparse.note(last, &rows[4].value.add(&exact::num::Q::one()));
        assert!(Horizon::label(&sparse, first, last).is_none());
    }
}
