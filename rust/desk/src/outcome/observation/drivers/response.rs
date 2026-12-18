//! Signed responses to earlier public evidence. A source can reprice the
//! current cut without replacing a forecast that is awaiting its label.
use super::{allocate, f, identity, lead_id, Commitment, EProcess, Midpoint, Path, Public, Series};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;
use view::{Key, Stamp};

// Score only the fixing samples a prediction prices, in disjoint
// blocks of contractual whole seconds: second 2, seconds 3..4, 5..8, ...
// classified(wire_fact): milliseconds per contractual second.
const SECOND: i64 = 1000;
const NEXT: i64 = 1;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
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
    // Resolve the full identity once per movement across all horizons.
    // Slots are private to this response history and never persisted.
    slots: HashMap<Arc<Source>, usize>,
    next_slot: usize,
    horizons: BTreeMap<i64, Horizon>,
    anchor: Option<Anchor>,
    first_ms: Option<i64>,
}

#[derive(Clone, Default)]
struct Horizon {
    fits: HashMap<usize, Fit>,
    /// Slots permanently refuted at this horizon: their `Fit` and `Box<Scores>` are evicted
    /// immediately rather than held in RAM and serialized across every checkpoint.
    refuted: HashSet<usize>,
    pending: BTreeMap<i64, BTreeMap<usize, Trial>>,
    live: BTreeMap<Source, Prediction>,
    own: Option<f64>,
}

#[derive(Clone)]
struct Trial {
    // Both observations must precede the label on all three clocks.
    through_cut: u64,
    through: Stamp,
    spot: f64,
    change: f64,
    forecast: Option<f64>,
    benchmark: Option<f64>,
}

#[derive(Clone)]
struct Fit {
    due: Option<i64>,
    alpha: f64,
    xx: f64,
    xy: f64,
    evidence: Option<Box<Scores>>,
}

#[derive(Clone, Default)]
struct Scores {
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
            let evidence = self.evidence.get_or_insert_with(Box::default);
            evidence.score.update(actual, prediction, self.alpha);
            if let Some(own) = trial.benchmark {
                evidence
                    .incremental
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
            // Each score updates only its own fit. This traversal neither
            // allocates risk nor reduces floating values across sources.
            for (source, trial) in trials {
                let fit = self.fits.get_mut(&source).expect("issued response fit");
                debug_assert_eq!(fit.due, Some(last));
                fit.due = None;
                let Some(value) = label else {
                    continue;
                };
                if now.cut > trial.through_cut
                    && now.stamp.monotonic_ns > trial.through.monotonic_ns
                    && i128::from(last) * 1_000_000 <= i128::from(now.stamp.wall_ns)
                    && i128::from(first) * 1_000_000 > i128::from(trial.through.wall_ns)
                {
                    let actual = value.ln() - trial.spot.ln();
                    fit.score(trial, actual);
                    if fit
                        .evidence
                        .as_ref()
                        .is_some_and(|e| e.score.refuted || e.incremental.refuted)
                    {
                        self.fits.remove(&source);
                        self.refuted.insert(source);
                    }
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
        (slot, source): (usize, &Source),
        input: Midpoint,
        change: f64,
        anchor: Anchor,
        last: i64,
        allocate: &mut impl FnMut() -> Result<f64, String>,
    ) -> Result<(), String> {
        if self.refuted.contains(&slot) {
            return Ok(());
        }
        let fit = match self.fits.entry(slot) {
            std::collections::hash_map::Entry::Occupied(e) => e.into_mut(),
            std::collections::hash_map::Entry::Vacant(e) => e.insert(Fit {
                alpha: allocate()?,
                due: None,
                xx: 0.0,
                xy: 0.0,
                evidence: None,
            }),
        };
        if fit
            .evidence
            .as_ref()
            .is_some_and(|e| e.score.refuted || e.incremental.refuted)
        {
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
        let promoted = fit.evidence.as_ref().filter(|e| {
            e.score.is_promoted(fit.alpha)
                && (benchmark.is_none() || e.incremental.is_promoted(fit.alpha))
        });
        if let (Some(movement), Some(evidence)) = (forecast, promoted) {
            let leverage = change * change / fit.xx;
            self.live.insert(
                source.clone(),
                Prediction {
                    source: input,
                    reference_ms: anchor.at_ms,
                    reference: anchor.spot,
                    movement,
                    slope: fit.xy / fit.xx,
                    residual: evidence.score.sum_e2 / f(evidence.score.trials) * (1.0 + leverage),
                    baseline: evidence.score.sum_r2 / f(evidence.score.trials),
                },
            );
        }
        // Only the first issue in a non-overlapping interval enters
        // calibration. Live replacements never rewrite the held-out trial.
        if fit.due.is_none() {
            fit.due = Some(last);
            self.pending.entry(last).or_default().insert(
                slot,
                Trial {
                    through_cut: input.cut.max(anchor.cut),
                    through: Stamp {
                        wall_ns: input.wall_ns.max(anchor.stamp.wall_ns),
                        monotonic_ns: input.monotonic_ns.max(anchor.stamp.monotonic_ns),
                    },
                    spot: anchor.spot,
                    change,
                    forecast,
                    benchmark,
                },
            );
        }
        Ok(())
    }
}

impl Responses {
    fn slot(&mut self, source: &Source) -> usize {
        if let Some(&slot) = self.slots.get(source) {
            return slot;
        }
        let slot = self.next_slot;
        self.next_slot = slot.checked_add(1).expect("response slot overflow");
        self.slots.insert(Arc::new(source.clone()), slot);
        slot
    }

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

    /// A usable return carries its prior price and whether the source
    /// already had a registered response slot for this publisher.
    pub fn observe(
        &mut self,
        source: &Source,
        input: Option<Midpoint>,
        previous: Option<(Midpoint, Anchor)>,
        allocate: impl FnMut() -> Result<f64, String>,
    ) -> Result<Option<(f64, bool)>, String> {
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
        // Equal prices cannot nominate a return study or issue a response.
        // Existing studies still receive this observation through candidates.
        if point.value == old.value {
            return Ok(None);
        }
        let registered = self.issue(source, point, point.value.ln() - old.value.ln(), allocate)?;
        Ok(Some((old.value, registered)))
    }

    fn issue(
        &mut self,
        source: &Source,
        input: Midpoint,
        change: f64,
        mut allocate: impl FnMut() -> Result<f64, String>,
    ) -> Result<bool, String> {
        let Some(anchor) = self.anchor else {
            return Ok(false);
        };
        if change == 0.0 || i128::from(anchor.at_ms) * 1_000_000 > i128::from(anchor.stamp.wall_ns)
        {
            return Ok(false);
        }
        let history = anchor
            .at_ms
            .abs_diff(self.first_ms.expect("anchored response history"));
        let next = self.next_slot;
        let mut slot = None;
        let mut horizon = NEXT;
        while let Some((first, last)) = block(anchor.at_ms, horizon) {
            if i128::from(first) * 1_000_000 > i128::from(input.wall_ns.max(anchor.stamp.wall_ns)) {
                let id = *slot.get_or_insert_with(|| self.slot(source));
                self.horizons.entry(horizon).or_default().issue(
                    (id, source),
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
        Ok(slot.is_some_and(|id| id < next))
    }

    pub fn pricing_snapshot(&self) -> Option<Self> {
        let mut result = Self::default();
        for (&h, horizon) in &self.horizons {
            if !horizon.live.is_empty() {
                result.horizons.insert(
                    h,
                    Horizon {
                        live: horizon.live.clone(),
                        ..Horizon::default()
                    },
                );
            }
        }
        (!result.horizons.is_empty()).then_some(result)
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

    // Each source has at most one unresolved trial per horizon. Its fit
    // owns the due index, so retirement never scans unrelated forecasts.
    pub fn retire(
        &mut self,
        series: &Series,
        source: &Source,
        commitment: &mut Commitment,
    ) -> bool {
        let Some(slot) = self.slots.remove(source) else {
            return false;
        };
        let mut changed = false;
        for (&h, state) in &mut self.horizons {
            state.refuted.remove(&slot);
            if let Some(fit) = state.fits.remove(&slot) {
                if let Some(last) = fit.due {
                    let trials = state.pending.get_mut(&last).expect("issued horizon");
                    trials.remove(&slot).expect("pending response");
                    if trials.is_empty() {
                        state.pending.remove(&last);
                    }
                }
            }
            if state.live.remove(source).is_some() {
                commitment.set(response_key(series, h, source), None);
                changed = true;
            }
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

    pub(super) fn pricing_network(&self) -> Network {
        Network {
            live: self.network.live.clone(),
            ..Network::default()
        }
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
        self.study_edits.remove(series);
        for rows in [&mut self.coherence, &mut self.studies] {
            let keys = rows
                .range(start.clone()..)
                .take_while(|((s, ..), _)| s == series)
                .map(|(id, _)| id.clone())
                .collect::<Vec<_>>();
            for id in keys {
                let book = (id.1.clone(), id.2.clone());
                if let Some(targets) = self.study_readers.get_mut(&book) {
                    targets.remove(series);
                    if targets.is_empty() {
                        self.study_readers.remove(&book);
                    }
                }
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
                if Arc::make_mut(responses).retire(&target, &key, &mut self.commitment) {
                    self.leads.record(&target);
                }
            }
        }
        if let Some(mut old) = self.responses.remove(series) {
            Arc::make_mut(&mut old).withdraw(series, &mut self.commitment);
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
            let responses = Arc::make_mut(responses);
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

use super::super::checkpoint::{malformed, record, Store};
record!(Anchor {
    cut,
    stamp,
    at_ms,
    spot
});
record!(Trial {
    through_cut,
    through,
    spot,
    change,
    forecast,
    benchmark
});
record!(Fit {
    due,
    alpha,
    xx,
    xy,
    evidence
});
record!(Scores { score, incremental });
record!(Prediction {
    source,
    reference_ms,
    reference,
    movement,
    slope,
    residual,
    baseline
});
record!(Network {
    order,
    latest,
    dependents,
    live,
    generation
});

impl Store for Source {
    fn save(&self, out: &mut impl std::io::Write) -> std::io::Result<()> {
        match self {
            Self::Publication => 0u8.save(out),
            Self::Stream(series) => {
                1u8.save(out)?;
                series.save(out)
            }
            Self::Book(origin, key) => {
                2u8.save(out)?;
                origin.save(out)?;
                key.save(out)
            }
        }
    }
    fn load(input: &mut impl std::io::Read) -> std::io::Result<Self> {
        match u8::load(input)? {
            0 => Ok(Self::Publication),
            1 => Ok(Self::Stream(Series::load(input)?)),
            2 => Ok(Self::Book(String::load(input)?, Key::load(input)?)),
            _ => Err(malformed()),
        }
    }
}

// Preserve the original horizon and source ordering, independent of
// discovery order. Encode the sorted `Source` table ONCE per `Responses`
// instead of repeating every source string across every horizon, and store
// permanently refuted slots as 4-byte dense IDs without dead `Fit`/`Scores`.
impl Store for Responses {
    fn save(&self, out: &mut impl std::io::Write) -> std::io::Result<()> {
        let mut referenced: HashSet<usize> = HashSet::new();
        for state in self.horizons.values() {
            referenced.extend(state.fits.keys().copied());
            referenced.extend(state.refuted.iter().copied());
        }
        let mut slots: Vec<(&Source, usize)> = self
            .slots
            .iter()
            .filter_map(|(source, &slot)| referenced.contains(&slot).then_some((source.as_ref(), slot)))
            .collect();
        slots.sort_unstable_by_key(|(source, _)| *source);
        let mut dense_of: HashMap<usize, u32> = HashMap::with_capacity(slots.len());
        slots.len().save(out)?;
        for (idx, &(source, slot)) in slots.iter().enumerate() {
            let dense_id = u32::try_from(idx).map_err(|_| malformed())?;
            dense_of.insert(slot, dense_id);
            source.save(out)?;
        }
        self.horizons.len().save(out)?;
        for (h, state) in &self.horizons {
            h.save(out)?;
            state.fits.len().save(out)?;
            for &(_, slot) in &slots {
                let Some(fit) = state.fits.get(&slot) else {
                    continue;
                };
                dense_of[&slot].save(out)?;
                fit.save(out)?;
                if let Some(last) = fit.due {
                    state.pending[&last][&slot].save(out)?;
                }
            }
            let mut refuted_ids: Vec<u32> = state
                .refuted
                .iter()
                .filter_map(|slot| dense_of.get(slot).copied())
                .collect();
            refuted_ids.sort_unstable();
            refuted_ids.save(out)?;
            state.live.save(out)?;
            state.own.save(out)?;
        }
        self.anchor.save(out)?;
        self.first_ms.save(out)
    }
    fn load(input: &mut impl std::io::Read) -> std::io::Result<Self> {
        let mut responses = Self::default();
        let source_count = usize::load(input)?;
        let mut slot_of_dense: Vec<usize> = Vec::with_capacity(source_count);
        for _ in 0..source_count {
            let source = Source::load(input)?;
            slot_of_dense.push(responses.slot(&source));
        }
        for _ in 0..usize::load(input)? {
            let h = i64::load(input)?;
            if responses
                .horizons
                .last_key_value()
                .is_some_and(|(&prior, _)| prior >= h)
            {
                return Err(malformed());
            }
            let mut state = Horizon::default();
            for _ in 0..usize::load(input)? {
                let dense_id = usize::try_from(u32::load(input)?).map_err(|_| malformed())?;
                let &slot = slot_of_dense.get(dense_id).ok_or_else(malformed)?;
                let fit = Fit::load(input)?;
                if let Some(last) = fit.due {
                    state
                        .pending
                        .entry(last)
                        .or_default()
                        .insert(slot, Trial::load(input)?);
                }
                if state.fits.insert(slot, fit).is_some() {
                    return Err(malformed());
                }
            }
            for raw_id in Vec::<u32>::load(input)? {
                let dense_id = usize::try_from(raw_id).map_err(|_| malformed())?;
                let &slot = slot_of_dense.get(dense_id).ok_or_else(malformed)?;
                if state.fits.contains_key(&slot) || !state.refuted.insert(slot) {
                    return Err(malformed());
                }
            }
            state.live = BTreeMap::load(input)?;
            state.own = Option::load(input)?;
            responses.horizons.insert(h, state);
        }
        responses.anchor = Option::load(input)?;
        responses.first_ms = Option::load(input)?;
        Ok(responses)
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
                    .issue((0, &own), now.point(), change, now, end, &mut || Ok(0.01))
                    .unwrap();
                if i == 1 {
                    state
                        .issue((1, &other), now.point(), change, now, end, &mut || Ok(0.01))
                        .unwrap();
                    assert_eq!(state.pending.len(), 2);
                    let Source::Stream(series) = &other else {
                        unreachable!()
                    };
                    let mut retired = Responses::default();
                    assert_eq!(retired.slot(&own), 0);
                    assert_eq!(retired.slot(&other), 1);
                    retired.horizons.insert(4, state.clone());
                    let mut commitment = Commitment::default();
                    retired.retire(series, &other, &mut commitment);
                    let kept = &retired.horizons[&4];
                    assert_eq!(kept.pending.len(), 1);
                    assert!(kept.fits.contains_key(&0));
                    assert!(!kept.fits.contains_key(&1));
                    assert!(kept.pending.values().all(|trials| trials.contains_key(&0)));
                }
            }
            if i == 4 {
                assert!(state.fits[&0].due.is_none() && state.fits[&1].due.is_some());
                assert_eq!(state.pending.len(), 1);
            }
        }
        assert!(state.pending.is_empty());
        assert!(state.fits[&1].due.is_none());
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

    #[test]
    fn response_checkpoint_preserves_source_order_after_retirement() {
        let tape = rows();
        let series = Series {
            publisher: (b"kalshi".to_vec(), b"cfbenchmarks_value".to_vec()),
            id: b"BRTI".to_vec(),
        };
        // Delayed copies of the recorded path with distinct controlled
        // identities. Issue in reverse order to exercise reattachment.
        let sources: Vec<_> = (0..128)
            .rev()
            .map(|i| {
                Source::Book(
                    "kalshi".into(),
                    (b"BRTI".to_vec(), format!("delayed-{i:04}").into_bytes()),
                )
            })
            .collect();
        let now = |i: usize| {
            let cut = u64::try_from(i + 1).unwrap();
            Anchor {
                cut,
                stamp: Stamp {
                    wall_ns: cut * 1_000_000_000,
                    monotonic_ns: cut,
                },
                at_ms: i64::try_from(cut).unwrap() * SECOND,
                spot: q_f64(&tape[i].value),
            }
        };
        let run = |reattach| {
            let mut path = Path::default();
            let mut state = Responses::default();
            let mut commitment = Commitment::default();
            let mut nominations = 0;
            let mut digest = Sha256::new();
            for (i, row) in tape.iter().enumerate().skip(1).take(256) {
                let anchor = now(i);
                path.note(anchor.at_ms, &row.value);
                let previous = state.resolve(&series, anchor, &path, &mut commitment);
                if let Some(before) = previous {
                    state
                        .observe(
                            &Source::Publication,
                            Some(anchor.point()),
                            Some((before.point(), before)),
                            || allocate(0.01, &mut nominations),
                        )
                        .unwrap();
                    let delayed = now(i - 2).point();
                    for source in &sources {
                        let registered = state.slots.contains_key(source);
                        let issued = state
                            .observe(
                                source,
                                Some(before.point()),
                                Some((delayed, before)),
                                || allocate(0.01, &mut nominations),
                            )
                            .unwrap();
                        if let Some((_, reused)) = issued {
                            assert_eq!(reused, registered);
                        }
                    }
                }
                state.commit(&series, &mut commitment);
                if i == 121 {
                    state.retire(&series, &sources[1], &mut commitment);
                }
                digest.update(commitment.root());
                if matches!(i, 121 | 256) {
                    let mut bytes = Vec::new();
                    state.save(&mut bytes).unwrap();
                    digest.update(&bytes);
                    if reattach && i == 121 {
                        // The first attachment rebuilds slots in source order
                        // with one pending source retired. Compare the entire
                        // continuation including its renominated replacement.
                        let old_slot = state.slots[&sources[0]];
                        state = Responses::load(&mut bytes.as_slice()).unwrap();
                        assert_ne!(old_slot, state.slots[&sources[0]]);
                        assert!(!state.slots.contains_key(&sources[1]));
                    }
                }
            }
            digest.update(nominations.to_le_bytes());
            digest.finalize()
        };
        assert_eq!(run(false), run(true));
    }

    #[test]
    fn refuted_fits_evict_scores_and_compact_table_preserves_roundtrip_parity() {
        let mut state = Responses::default();
        let src_refuted = Source::Book(
            "kalshi".into(),
            (b"kalshi/market".to_vec(), b"REFUTED-BOOK-LONG-NAME".to_vec()),
        );
        let src_live = Source::Book(
            "kalshi".into(),
            (b"kalshi/market".to_vec(), b"LIVE-BOOK-LONG-NAME".to_vec()),
        );
        let s_ref = state.slot(&src_refuted);
        let s_live = state.slot(&src_live);
        for &h in &[1i64, 2, 4, 8, 16, 32] {
            let horizon = state.horizons.entry(h).or_default();
            horizon.refuted.insert(s_ref);
            horizon.fits.insert(
                s_live,
                Fit {
                    due: None,
                    alpha: 0.01,
                    xx: 1.0,
                    xy: 0.5,
                    evidence: None,
                },
            );
        }
        let mut bytes = Vec::new();
        state.save(&mut bytes).unwrap();
        let restored = Responses::load(&mut bytes.as_slice()).unwrap();
        let mut again = Vec::new();
        restored.save(&mut again).unwrap();
        assert_eq!(bytes, again, "compact Responses table must round-trip byte-identically");
        let r_ref = restored.slots[&src_refuted];
        for h in [1i64, 2, 4, 8, 16, 32] {
            let hz = &restored.horizons[&h];
            assert!(hz.refuted.contains(&r_ref));
            assert!(!hz.fits.contains_key(&r_ref));
        }
        // Attempting to issue on a refuted slot must stay a no-op and never re-allocate a Fit.
        let mut check = restored;
        let anchor = Anchor {
            cut: 10,
            stamp: Stamp { wall_ns: 10_000_000_000, monotonic_ns: 10 },
            at_ms: 10_000,
            spot: 100.0,
        };
        check
            .horizons
            .get_mut(&1)
            .unwrap()
            .issue((r_ref, &src_refuted), anchor.point(), 0.05, anchor, 12_000, &mut || Ok(0.01))
            .unwrap();
        assert!(!check.horizons[&1].fits.contains_key(&r_ref));
        assert!(check.horizons[&1].refuted.contains(&r_ref));
        // Retiring removes from both fits and refuted cleanly.
        let series = Series {
            publisher: (b"kalshi".to_vec(), b"cfbenchmarks_value".to_vec()),
            id: b"BRTI".to_vec(),
        };
        let mut commitment = Commitment::default();
        check.retire(&series, &src_refuted, &mut commitment);
        assert!(!check.slots.contains_key(&src_refuted));
        assert!(check.horizons.values().all(|hz| !hz.refuted.contains(&r_ref)));
    }
}
