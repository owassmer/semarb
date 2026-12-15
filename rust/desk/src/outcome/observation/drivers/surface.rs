//! Interpolate total variance in forward log-moneyness and time. Indicative IV
//! marks are predictors only. Never treat them as executable options or a
//! risk-neutral measure which certifies a physical payout probability.
use super::{
    instant_ns, q_f64, BTreeMap, Exposure, Folded, GuardSource, Key, Law, QuoteGuard, YEAR,
};
use exact::{
    schema::{Param, ParamValue},
    unit::{Denominator, Dimension},
};
use view::StreamTickState;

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
                // Intake's cancellation guard observes the raw published value.
                low: Some(tick.value.clone()),
                high: Some(tick.value.clone()),
            },
        })
    }
}

#[derive(Default)]
struct Instrument {
    forward: Option<Reading>,
    iv: BTreeMap<&'static str, Reading>,
}

fn field<'a>(params: &'a [Param], name: &[u8]) -> Option<&'a ParamValue> {
    let mut fields = params.iter().filter(|p| p.quantity.id().code() == name);
    let value = &fields.next()?.value;
    fields.all(|p| p.value == *value).then_some(value)
}

fn asset(params: &[Param], name: &[u8]) -> Option<String> {
    let ParamValue::Asset { asset } = field(params, name)? else {
        return None;
    };
    let Ok(name) = std::str::from_utf8(asset.id().code()) else {
        return None;
    };
    Some(name.to_owned())
}

#[derive(Default)]
pub(super) struct Surfaces {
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
                    left = Some(x)
                }
                if right.is_none_or(|r| m < r) {
                    right = Some(m)
                }
            }
            if let Some(node) = nodes[..i].last() {
                let m = node.x(reference);
                if left.is_none_or(|l| m > l) {
                    left = Some(m)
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

struct Node {
    strike: f64,
    forward: Option<Reading>,
    range: (f64, f64),
    guards: Vec<QuoteGuard>,
}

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
            // classified(estimated_band): stress each unquoted side by 20% of mark IV.
            (_, _, Some(m)) => (m.number * 0.8, m.number * 1.2),
            _ => return None,
        };
        let mut guards = Vec::new();
        for reading in [bid, ask, mark].into_iter().flatten() {
            range.0 = range.0.min(reading.number);
            range.1 = range.1.max(reading.number);
            guards.push(reading.guard.clone());
        }
        if let Some(f) = &instrument.forward {
            guards.push(f.guard.clone())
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
    pub fn read(view: &Folded) -> Self {
        let mut by_instrument = BTreeMap::<Key, Instrument>::new();
        for tick in view.market.stream_ticks().values() {
            let (Ok(publisher), Ok(measure)) = (
                std::str::from_utf8(tick.party.id().code()),
                std::str::from_utf8(tick.quantity.id().registry()),
            ) else {
                continue;
            };
            let Some(role) = intake::series_meaning(publisher, measure) else {
                continue;
            };
            if tick.quantity.id().code() != tick.stream_label.as_bytes() {
                continue;
            }
            let Some(subject) = role.subject_of(&tick.stream_label) else {
                continue;
            };
            let Some(reading) = Reading::of(tick) else {
                continue;
            };
            let instrument = by_instrument
                .entry(view::scoped_key(subject.id()))
                .or_default();
            if !matches!(tick.unit.denominator(), Denominator::One) {
                continue;
            }
            let target = match (
                tick.unit.numerator(),
                role.role("kind"),
                role.role("basis"),
                role.role("side"),
            ) {
                (Dimension::Asset { .. }, Some("underlying price"), _, _) => {
                    &mut instrument.forward
                }
                (Dimension::Ratio, Some("implied volatility"), Some("annual"), Some(side)) => {
                    let entry = instrument.iv.entry(side).or_insert_with(|| reading.clone());
                    if entry.stamp < reading.stamp {
                        *entry = reading
                    }
                    continue;
                }
                _ => continue,
            };
            if target.as_ref().is_none_or(|old| old.stamp < reading.stamp) {
                *target = Some(reading)
            }
        }
        let mut result = Self::default();
        for ((registry, code), instrument) in by_instrument {
            if instrument.iv.is_empty() {
                continue;
            }
            let subject = exact::name::Agreement::of(exact::name::Scoped::of(&registry, &code));
            let Some(listing) = view.listing(&subject) else {
                continue;
            };
            let params = listing.params;
            let Some(ParamValue::Instant { value }) = field(&params, b"expiration") else {
                continue;
            };
            let Ok(expiry) =
                instant_ns(value).and_then(|n| u64::try_from(n).map_err(|_| "invalid expiry"))
            else {
                continue;
            };
            let (Some(base), Some(counter)) = (
                asset(&params, b"base currency"),
                asset(&params, b"counter currency"),
            ) else {
                continue;
            };
            let Some(node) = Node::of(instrument, &params) else {
                continue;
            };
            result
                .curves
                .entry((base, counter))
                .or_default()
                .entry(expiry)
                .or_default()
                .insert(node);
        }
        for smile in result
            .curves
            .values_mut()
            .flat_map(|curve| curve.values_mut())
        {
            smile.index();
        }
        result
    }

    pub fn at(&self, exposure: &Exposure, law: &Law, level: f64) -> Option<Implied> {
        // Match the required move in the fixing to the same relative move
        // from each option's own forward, then interpolate variance in time.
        let x = level.ln() - law.reference.ln();
        if !x.is_finite() {
            return None;
        }
        let curve = self
            .curves
            .get(&(exposure.base.clone(), exposure.counter.clone()))?;
        let (Ok(start_ms), Ok(end_ms)) = (
            u64::try_from(law.reference_ms),
            u64::try_from(law.program.last_second_ms()),
        ) else {
            return None;
        };
        let now = start_ms.checked_mul(1_000_000)?;
        let end = end_ms.checked_mul(1_000_000)?;
        if end <= now {
            return None;
        }
        let mut guards = Vec::new();
        let near = curve.range((now + 1)..=end).next_back();
        let far = curve.range(end..).next();
        let (t0, nodes0) = near.or(far)?;
        let (t1, nodes1) = far.or(near)?;
        let y = |t: u64| super::f(t - now) / 1e9 / YEAR;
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
        // classified(estimated_band): physical-to-implied variance ratio from 1/2 to 2;
        // empirical forecast residuals and realized variance further inform the law.
        let variance = (
            (0.5 * annual.0 * time).ln_1p(),
            (2.0 * annual.1 * time).ln_1p(),
        );
        Some(Implied { variance, guards })
    }
}
