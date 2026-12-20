//! Interpolate total variance in forward log-moneyness and time. Indicative IV
//! marks are predictors only. Never treat them as executable options or a
//! risk-neutral measure which certifies a physical payout probability.
use super::{instant_ns, q_f64, BTreeMap, GuardSource, Key, Law, QuoteGuard, YEAR};
use exact::{
    num::Q,
    schema::{Param, ParamValue},
    unit::{Denominator, Dimension, UnitSpec},
};
use std::collections::BTreeSet;
use view::{state::StreamTickKey, StreamTickState};
type Source = (Key, Key);
type Pair = (String, String);
type Slice = (Pair, u64);

#[derive(Clone, PartialEq, Eq)]
struct CachedTick {
    cut: u64,
    wall_ns: u64,
    value: Q,
    unit: UnitSpec,
    subject: Option<Key>,
}

impl CachedTick {
    fn matches(&self, tick: &StreamTickState) -> bool {
        self.cut == tick.cut
            && self.wall_ns == tick.stamp.wall_ns
            && self.value == tick.value
            && self.unit == tick.unit
    }

    fn of(tick: &StreamTickState, subject: Option<Key>) -> Self {
        Self {
            cut: tick.cut,
            wall_ns: tick.stamp.wall_ns,
            value: tick.value.clone(),
            unit: tick.unit.clone(),
            subject,
        }
    }
}

type StreamIndex = BTreeMap<Source, Vec<(StreamTickKey, CachedTick)>>;

#[derive(Clone)]
struct Reading {
    number: f64,
    stamp: u64,
    guard: QuoteGuard,
}

impl Reading {
    fn of(tick: &StreamTickState) -> Option<Self> {
        let value = tick.unit.quantity(&tick.value);
        let number = q_f64(&value);
        if !number.is_finite() || number <= 0.0 {
            return None;
        }
        Some(Self {
            number,
            stamp: tick.stamp.wall_ns,
            guard: QuoteGuard {
                source: GuardSource::Stream {
                    party: tick.party.clone(),
                    quantity: tick.quantity.clone(),
                },
                low: Some(value.clone()),
                high: Some(value),
            },
        })
    }
}

#[derive(Default)]
struct Instrument {
    forward: Option<Reading>,
    iv: BTreeMap<&'static str, Reading>,
}

fn field<'a>(params: &'a [Param], label: &[u8]) -> Option<&'a ParamValue> {
    let mut fields = params.iter().filter(|p| p.quantity.id().code() == label);
    let value = &fields.next()?.value;
    fields.all(|p| p.value == *value).then_some(value)
}

fn asset_code(params: &[Param], label: &[u8]) -> Option<String> {
    let ParamValue::Asset { asset } = field(params, label)? else {
        return None;
    };
    let Ok(text) = std::str::from_utf8(asset.id().code()) else {
        return None;
    };
    Some(text.to_ascii_uppercase())
}

#[derive(Default)]
pub(in crate::outcome::observation) struct Surfaces {
    streams: StreamIndex,
    labels: BTreeMap<Vec<u8>, BTreeSet<StreamTickKey>>,
    instruments: BTreeMap<Key, BTreeSet<StreamTickKey>>,
    locations: BTreeMap<Key, Slice>,
    slices: BTreeMap<Slice, BTreeMap<Key, Node>>,
    curves: BTreeMap<(String, String), BTreeMap<u64, Smile>>,
}

/// Within each slice the ordering is independent of the fixing's current
/// reference. Only the two strikes bracketing the requested move and their
/// tied observations have to be read for each CDF endpoint.
#[derive(Default)]
struct Smile {
    forwards: Vec<Node>,
    spot: Vec<Node>,
}

impl Smile {
    fn insert(&mut self, node: Node) {
        if node.forward.is_some() {
            self.forwards.push(node);
        } else {
            self.spot.push(node);
        }
    }

    fn index(&mut self) {
        for nodes in [&mut self.forwards, &mut self.spot] {
            nodes.sort_by(|a, b| a.x(1.0).total_cmp(&b.x(1.0)));
        }
    }

    fn at(&self, reference: f64, x: f64, guards: &mut Vec<QuoteGuard>) -> Option<(f64, f64)> {
        let slices = [self.forwards.as_slice(), self.spot.as_slice()];
        let mut left = None::<f64>;
        let mut right = None::<f64>;
        for nodes in slices {
            let i = nodes.partition_point(|n| n.x(reference) < x);
            if let Some(node) = nodes.get(i) {
                let m = node.x(reference);
                if m == x {
                    left = Some(x);
                }
                if right.is_none_or(|r| m < r) {
                    right = Some(m);
                }
            }
            if let Some(node) = nodes[..i].last() {
                let m = node.x(reference);
                if left.is_none_or(|l| m > l) {
                    left = Some(m);
                }
            }
        }
        let (a, b) = (left.or(right)?, right.or(left)?);
        let mut at = |point: f64| {
            let mut v = (f64::INFINITY, 0.0_f64);
            for nodes in slices {
                let i = nodes.partition_point(|n| n.x(reference) < point);
                for n in nodes[i..]
                    .iter()
                    .take_while(|node| node.x(reference) == point)
                {
                    v.0 = v.0.min(n.range.0.powi(2));
                    v.1 = v.1.max(n.range.1.powi(2));
                    guards.extend(n.guards.clone());
                }
            }
            v
        };
        let l = at(a);
        if a == b {
            return Some(l);
        }
        let r = at(b);
        let w = (x - a) / (b - a);
        Some((lerp(l.0, r.0, w), lerp(l.1, r.1, w)))
    }
}

#[derive(Clone)]
struct Node {
    strike: f64,
    forward: Option<Reading>,
    range: (f64, f64),
    guards: Vec<QuoteGuard>,
}

// classified(estimated_band): unquoted option mark IV spread stress (5% each side, matching live bid/ask IV spreads)
const MARK_IV_STRESS_LO: f64 = 0.95;
// classified(estimated_band): unquoted option mark IV spread stress (5% each side, matching live bid/ask IV spreads)
const MARK_IV_STRESS_HI: f64 = 1.05;
// classified(estimated_band): empirical physical-to-implied variance ratio lower bound
const VRP_LO: f64 = 0.80;
// classified(estimated_band): empirical physical-to-implied variance ratio upper bound
const VRP_HI: f64 = 1.25;

impl Node {
    fn of(instrument: Instrument, params: &[Param]) -> Option<Self> {
        let ParamValue::Scalar { value } = field(params, b"strike")? else {
            return None;
        };
        let strike = q_f64(value);
        if !strike.is_finite() || strike <= 0.0 {
            return None;
        }
        let bid = instrument.iv.get("bid");
        let ask = instrument.iv.get("ask");
        let mark = instrument.iv.get("mark");
        if bid.zip(ask).is_some_and(|(b, a)| b.number > a.number) {
            return None;
        }
        let mut range = match (bid, ask, mark) {
            (Some(b), Some(a), _) => (b.number, a.number),
            (_, _, Some(m)) => (m.number * MARK_IV_STRESS_LO, m.number * MARK_IV_STRESS_HI),
            _ => return None,
        };
        let mut guards = Vec::new();
        for reading in [bid, ask, mark].into_iter().flatten() {
            range.0 = range.0.min(reading.number);
            range.1 = range.1.max(reading.number);
            guards.push(reading.guard.clone());
        }
        if let Some(f) = &instrument.forward {
            guards.push(f.guard.clone());
        }
        Some(Self {
            strike,
            forward: instrument.forward,
            range,
            guards,
        })
    }

    fn x(&self, reference: f64) -> f64 {
        let forward = match &self.forward {
            Some(r) => r.number,
            None => reference,
        };
        self.strike.ln() - forward.ln()
    }
}

pub(super) struct Implied {
    pub variance: (f64, f64),
    pub guards: Vec<QuoteGuard>,
}

fn lerp(left: f64, right: f64, t: f64) -> f64 {
    left + (right - left) * t
}

impl Surfaces {
    /// Necessary `(party, quantity)`-level condition for [`Self::subject`]: only options
    /// forward (`"underlying price"`) and implied-volatility (`"implied volatility"`) series
    /// with a declared `subject` registry can enter [`Self::instrument`], skipping high-cardinality
    /// non-surface telemetry and ticker series (e.g. Kalshi `ticker`/game-stat streams) in `O(1)`.
    pub(super) fn has_series_meaning(party: &Key, quantity: &Key) -> bool {
        let (Ok(who), Ok(measure)) = (
            std::str::from_utf8(&party.1),
            std::str::from_utf8(&quantity.0),
        ) else {
            return false;
        };
        let Some(meaning) = intake::series_meaning(who, measure) else {
            return false;
        };
        meaning.subject.is_some()
            && matches!(
                meaning.role("kind"),
                Some("underlying price" | "implied volatility")
            )
    }

    pub(super) fn subject(tick: &StreamTickState) -> Option<Key> {
        if tick.quantity.id().code() != tick.stream_label.as_bytes() {
            return None;
        }
        let (Ok(who), Ok(measure)) = (
            std::str::from_utf8(tick.party.id().code()),
            std::str::from_utf8(tick.quantity.id().registry()),
        ) else {
            return None;
        };
        let meaning = intake::series_meaning(who, measure)?;
        if !matches!(
            meaning.role("kind"),
            Some("underlying price" | "implied volatility")
        ) {
            return None;
        }
        Some(view::scoped_key(
            meaning.subject_of(&tick.stream_label)?.id(),
        ))
    }

    pub(super) fn labeled(&self, label: &[u8]) -> impl Iterator<Item = &StreamTickKey> {
        self.labels.get(label).into_iter().flatten()
    }

    /// Incrementally diff the label set for each changed (publisher, quantity).
    /// Unchanged ticks keep their indexed labels, instruments and smiles intact;
    /// changed, added and vanished labels invalidate only their own subjects and quote relations.
    pub fn update(
        &mut self,
        view: &dyn crate::outcome::observation::Source,
        sources: &BTreeSet<Source>,
        listings: &BTreeSet<Key>,
    ) -> (BTreeSet<Pair>, BTreeSet<Vec<u8>>) {
        let ticks = view.stream_ticks();
        let mut dirty = BTreeSet::new();
        let mut labels = BTreeSet::new();
        for (party, quantity) in sources {
            let source = (party.clone(), quantity.clone());
            let has_meaning = Self::has_series_meaning(party, quantity);
            let has_quote_tag = super::transport::is_quote_stream_quantity(quantity);
            let mut previous = Vec::new();
            if let Some(entries) = self.streams.remove(&source) {
                previous = entries;
            }
            if !has_meaning && !has_quote_tag && previous.is_empty() {
                continue;
            }
            let mut next = Vec::with_capacity(previous.len());
            let mut prev_iter = previous.into_iter().peekable();
            let remove_vanished = |vanished_id: StreamTickKey,
                                   vanished_subject: Option<Key>,
                                   labels_map: &mut BTreeMap<Vec<u8>, BTreeSet<StreamTickKey>>,
                                   instruments: &mut BTreeMap<Key, BTreeSet<StreamTickKey>>,
                                   labels_out: &mut BTreeSet<Vec<u8>>,
                                   dirty_out: &mut BTreeSet<Key>| {
                if super::transport::is_quote_stream_key(&vanished_id) {
                    labels_out.insert(vanished_id.2.as_bytes().to_vec());
                    if let Some(set) = labels_map.get_mut(vanished_id.2.as_bytes()) {
                        set.remove(&vanished_id);
                        if set.is_empty() {
                            labels_map.remove(vanished_id.2.as_bytes());
                        }
                    }
                }
                if let Some(key) = vanished_subject {
                    if let Some(set) = instruments.get_mut(&key) {
                        set.remove(&vanished_id);
                        if set.is_empty() {
                            instruments.remove(&key);
                        }
                    }
                    dirty_out.insert(key);
                }
            };
            if has_meaning || has_quote_tag {
                let start = (party.clone(), quantity.clone(), String::new());
                for (id, tick) in ticks
                    .range(start..)
                    .take_while(|((p, q, _), _)| p == party && q == quantity)
                {
                    let is_quote = has_quote_tag && super::transport::is_quote_stream_key(id);
                    let subject = if has_meaning { Self::subject(tick) } else { None };
                    if !is_quote && subject.is_none() {
                        continue;
                    }
                    while let Some((old_id, _)) = prev_iter.peek() {
                        match old_id.cmp(id) {
                            std::cmp::Ordering::Less => {
                                let (vanished_id, vanished_tick) =
                                    prev_iter.next().expect("peeked stream tick");
                                remove_vanished(
                                    vanished_id,
                                    vanished_tick.subject,
                                    &mut self.labels,
                                    &mut self.instruments,
                                    &mut labels,
                                    &mut dirty,
                                );
                            }
                            std::cmp::Ordering::Equal | std::cmp::Ordering::Greater => break,
                        }
                    }
                    if prev_iter.peek().is_some_and(|(old_id, _)| old_id == id) {
                        let (old_id, old_tick) = prev_iter.next().expect("peeked stream tick");
                        if old_tick.matches(tick) {
                            next.push((old_id, old_tick));
                            continue;
                        }
                        if subject != old_tick.subject {
                            if let Some(old_key) = old_tick.subject {
                                if let Some(set) = self.instruments.get_mut(&old_key) {
                                    set.remove(&old_id);
                                    if set.is_empty() {
                                        self.instruments.remove(&old_key);
                                    }
                                }
                                dirty.insert(old_key);
                            }
                            if let Some(new_key) = &subject {
                                self.instruments
                                    .entry(new_key.clone())
                                    .or_default()
                                    .insert(old_id.clone());
                            }
                        }
                        if let Some(key) = &subject {
                            dirty.insert(key.clone());
                        }
                        if is_quote {
                            labels.insert(old_id.2.as_bytes().to_vec());
                        }
                        let cached = CachedTick::of(tick, subject);
                        next.push((old_id, cached));
                    } else {
                        if let Some(key) = &subject {
                            dirty.insert(key.clone());
                            self.instruments
                                .entry(key.clone())
                                .or_default()
                                .insert(id.clone());
                        }
                        if is_quote {
                            let label = id.2.as_bytes().to_vec();
                            labels.insert(label.clone());
                            self.labels.entry(label).or_default().insert(id.clone());
                        }
                        next.push((id.clone(), CachedTick::of(tick, subject)));
                    }
                }
            }
            for (vanished_id, vanished_tick) in prev_iter {
                remove_vanished(
                    vanished_id,
                    vanished_tick.subject,
                    &mut self.labels,
                    &mut self.instruments,
                    &mut labels,
                    &mut dirty,
                );
            }
            if !next.is_empty() {
                self.streams.insert(source, next);
            }
        }
        dirty.extend(
            listings
                .iter()
                .filter(|k| self.instruments.contains_key(*k))
                .cloned(),
        );
        let mut slices = BTreeSet::new();
        for key in dirty {
            if let Some(old) = self.locations.remove(&key) {
                if let Some(nodes) = self.slices.get_mut(&old) {
                    nodes.remove(&key);
                    if nodes.is_empty() {
                        self.slices.remove(&old);
                    }
                }
                slices.insert(old);
            }
            if let Some((slice, node)) = self.instrument(view, &key) {
                self.locations.insert(key.clone(), slice.clone());
                self.slices
                    .entry(slice.clone())
                    .or_default()
                    .insert(key, node);
                slices.insert(slice);
            }
        }
        let mut pairs = BTreeSet::new();
        for slice in slices {
            let (pair, expiry) = &slice;
            pairs.insert(pair.clone());
            let curve = self.curves.entry(pair.clone()).or_default();
            if let Some(nodes) = self.slices.get(&slice) {
                let mut smile = Smile::default();
                for node in nodes.values() {
                    smile.insert(node.clone());
                }
                smile.index();
                curve.insert(*expiry, smile);
            } else {
                curve.remove(expiry);
                if curve.is_empty() {
                    self.curves.remove(pair);
                }
            }
        }
        (pairs, labels)
    }

    fn instrument(&self, view: &dyn crate::outcome::observation::Source, key: &Key) -> Option<(Slice, Node)> {
        let mut instrument = Instrument::default();
        for id in self.instruments.get(key)? {
            let tick = view.stream_ticks().get(id)?;
            let (Ok(who), Ok(measure)) = (
                std::str::from_utf8(tick.party.id().code()),
                std::str::from_utf8(tick.quantity.id().registry()),
            ) else {
                continue;
            };
            let Some(meaning) = intake::series_meaning(who, measure) else {
                continue;
            };
            let Some(reading) = Reading::of(tick) else {
                continue;
            };
            if !matches!(tick.unit.denominator(), Denominator::One) {
                continue;
            }
            let target = match (
                tick.unit.numerator(),
                meaning.role("kind"),
                meaning.role("basis"),
                meaning.role("side"),
            ) {
                (Dimension::Asset { .. }, Some("underlying price"), _, _) => {
                    &mut instrument.forward
                }
                (Dimension::Ratio, Some("implied volatility"), Some("annual"), Some(side)) => {
                    let entry = instrument.iv.entry(side).or_insert_with(|| reading.clone());
                    if entry.stamp < reading.stamp {
                        *entry = reading;
                    }
                    continue;
                }
                _ => continue,
            };
            if target.as_ref().is_none_or(|old| old.stamp < reading.stamp) {
                *target = Some(reading);
            }
        }
        if instrument.iv.is_empty() {
            return None;
        }
        let subject = exact::name::Agreement::of(exact::name::Scoped::of(&key.0, &key.1));
        let listing = view.listing(&subject)?;
        let params = &listing.params;
        let Some(ParamValue::Instant { value }) = field(params, b"expiration") else {
            return None;
        };
        let Ok(expiry) =
            instant_ns(value).and_then(|n| u64::try_from(n).map_err(|_| "invalid expiry"))
        else {
            return None;
        };
        let (Some(base), Some(counter)) = (
            asset_code(params, b"base currency"),
            asset_code(params, b"counter currency"),
        ) else {
            return None;
        };
        let node = Node::of(instrument, params)?;
        Some((((base, counter), expiry), node))
    }

    pub(super) fn at(&self, base: &str, counter: &str, law: &Law, level: f64) -> Option<Implied> {
        // Match the required move in the fixing to the same relative move
        // from each option's own forward, then interpolate variance in time.
        let x = level.ln() - law.reference.ln();
        if !x.is_finite() {
            return None;
        }
        let curve = self
            .curves
            .get(&(base.to_ascii_uppercase(), counter.to_ascii_uppercase()))?;
        let (Ok(start_ms), Ok(end_ms)) = (
            u64::try_from(law.reference_ms),
            u64::try_from(law.program.last_second_ms()),
        ) else {
            return None;
        };
        // classified(wire_fact): nanoseconds in a millisecond
        let ns_per_ms = 1_000_000_u64;
        let now = start_ms.checked_mul(ns_per_ms)?;
        let end = end_ms.checked_mul(ns_per_ms)?;
        if end <= now {
            return None;
        }
        let mut guards = Vec::new();
        let near = curve.range((now + 1)..=end).next_back();
        let far = curve.range(end..).next();
        let (t0, nodes0) = near.or(far)?;
        let (t1, nodes1) = far.or(near)?;
        // classified(wire_fact): nanoseconds in a second
        let ns_per_sec = 1e9_f64;
        let y = |t: u64| super::f(t - now) / ns_per_sec / YEAR;
        let v0 = nodes0.at(law.reference, x, &mut guards)?;
        let annual = if t0 == t1 {
            v0
        } else {
            let v1 = nodes1.at(law.reference, x, &mut guards)?;
            let (t0, t1, t) = (y(*t0), y(*t1), y(end));
            // A decreasing total variance cannot define a calendar-consistent
            // curve. Retain the hull as model uncertainty in that case.
            if v0.0 * t0 > v1.1 * t1 {
                (v0.0.min(v1.0), v0.1.max(v1.1))
            } else {
                let w = (t - t0) / (t1 - t0);
                (
                    lerp(v0.0 * t0, v1.0 * t1, w) / t,
                    lerp(v0.1 * t0, v1.1 * t1, w) / t,
                )
            }
        };
        let time = law.exposure_seconds / YEAR;
        let variance = (
            (VRP_LO * annual.0 * time).ln_1p(),
            (VRP_HI * annual.1 * time).ln_1p(),
        );
        Some(Implied { variance, guards })
    }
}
