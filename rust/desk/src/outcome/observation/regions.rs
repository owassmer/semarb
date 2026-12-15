//! Project the pricing partition onto the arithmetic mean of the still-unpublished
//! samples. These are payoff regions. The portfolio decision prices and authorizes them.
use super::{ten_pow, ClaimRegions, CredalSet, Law, Path, Refusal, Resolution, Series};
use exact::{
    name::{Party, Quantity, Scoped},
    num::{Cmp, PosMag, PosQ, Sign, Q},
};
use std::collections::BTreeMap;
use view::{GuardSource, Key, QuoteGuard};

pub struct ConditionalLaw {
    pub claims: Vec<(String, Key)>,
    pub guards: Vec<QuoteGuard>,
    pub valid_until_ns: u64,
    pub credal: CredalSet,
}

pub struct Forecast {
    pub credal: CredalSet,
    pub conditional: Vec<ConditionalLaw>,
    pub refusals: BTreeMap<String, u64>,
    pub regions: Fixings,
    pub dependencies: BTreeMap<(String, Key), Vec<QuoteGuard>>,
    pub by_engine: BTreeMap<String, u64>,
}

pub type Fixings = BTreeMap<(String, Key), Vec<FixingRegion>>;

pub struct FixingRegion {
    /// A branch of a disjunction. Select one branch per act, never require all at once.
    pub guard: QuoteGuard,
    pub resolution: Resolution,
    /// The existing sum changes at this UTC sample. Recompile before using it again.
    pub next_sample_ms: i64,
    /// Latest published number entering the conditional price.
    pub reference: Q,
}

impl FixingRegion {
    pub fn contains(&self, value: &Q) -> bool {
        self.guard
            .low
            .as_ref()
            .is_none_or(|lo| value.compare(lo) != Cmp::Less)
            && self
                .guard
                .high
                .as_ref()
                .is_none_or(|hi| value.compare(hi) != Cmp::Greater)
    }
}

// classified(wire_fact): Decimal64's finest supported grid is 10^-18.
pub const CELL_PLACES: u8 = 18;

/// When an arithmetic payoff partition cannot describe the path, bind
/// valuation to the exact publication in the guard reader's native unit.
pub(super) fn publication(
    market: &view::Market,
    series: &Series,
    path: &Path,
    law: &Law,
) -> Result<QuoteGuard, Refusal> {
    reference_tick(market, series, path, law).map(|(guard, _)| guard)
}

pub(super) fn reference_tick(
    market: &view::Market,
    series: &Series,
    path: &Path,
    law: &Law,
) -> Result<(QuoteGuard, PosQ), Refusal> {
    let q = (series.publisher.1.clone(), series.id.clone());
    let reference = path
        .value(law.reference_ms)
        .or_else(|| path.intermediate.get(&law.reference_ms))
        .ok_or("fixing reference missing")?;
    let start = (series.publisher.clone(), q.clone(), String::new());
    let mut matched = market
        .stream_ticks()
        .range(start..)
        .take_while(|((p, quantity, _), _)| *p == series.publisher && *quantity == q)
        .map(|(_, tick)| tick)
        .filter(|tick| {
            tick.valid_at.as_ref().is_some_and(|t| {
                super::instant_ns(t) == Ok(i128::from(law.reference_ms) * 1_000_000)
            }) && tick.unit.quantity(&tick.value) == *reference
        });
    let tick = matched
        .next()
        .ok_or("observation: absent or superseded guard publication")?;
    if matched.any(|other| other.value != tick.value || other.unit != tick.unit) {
        return Err("observation: conflicting native units for guard publication");
    }
    Ok((
        QuoteGuard {
            source: GuardSource::Stream {
                party: tick.party.clone(),
                quantity: tick.quantity.clone(),
            },
            low: Some(tick.value.clone()),
            high: Some(tick.value.clone()),
        },
        tick.unit.scale().clone(),
    ))
}

struct Remaining<'a> {
    law: &'a Law,
    sum: Q,
    count: PosQ,
    native_scale: &'a PosQ,
}

impl Remaining<'_> {
    /// Cut between cells i-1 and i. Odd i enters a knot; even i leaves it.
    /// An exact knot belongs to its own cell. At a nearest-rounding half-step
    /// either result is possible, so only the interior belongs to the branch.
    fn bound(&self, knots: &[Q], i: usize, lower: bool) -> Result<Option<Q>, Refusal> {
        if i == 0 {
            return Ok(None);
        }
        let Some(k) = knots.get((i - 1) / 2) else {
            return Ok(None);
        };
        let enters = !i.is_multiple_of(2);
        let boundary = self.law.boundary(k, enters)?;
        let value = boundary
            .mul(&Q::from_u64(self.law.n_window))
            .sub(&self.sum)
            .over(Sign::Pos, &self.count)
            .over(Sign::Pos, self.native_scale);
        if self.law.program.places.is_none() && lower == enters {
            return Ok(Some(value));
        }
        // An open lower edge is floor(x*scale)+1; an open upper edge is
        // ceil(x*scale)-1. This remains exact even for a non-decimal threshold.
        let scale = ten_pow(u32::from(CELL_PLACES))?;
        let outward = if lower { value } else { value.neg() };
        let adjacent = outward
            .mul(&scale.to_q())
            .floored()
            .floor
            .to_q()
            .add(&Q::one())
            .over(Sign::Pos, &scale);
        Ok(Some(if lower { adjacent } else { adjacent.neg() }))
    }
}

pub(super) fn compile(
    path: &Path,
    series: &Series,
    law: &Law,
    regions: &ClaimRegions,
    at_ms: i64,
    native_scale: &PosQ,
) -> Result<Vec<FixingRegion>, Refusal> {
    let Some(n) = PosMag::from_u64(law.n_window - law.n_observed) else {
        return Ok(Vec::new());
    };
    let first = law.program.window_bounds().0;
    // classified(wire_fact): this fixing samples at whole UTC seconds, 1000 milliseconds apart.
    let elapsed = i64::try_from(law.n_observed)
        .map_err(|_| "fixing observation count overflow")?
        .checked_mul(1000);
    let next = elapsed
        .and_then(|d| first.checked_add(d))
        .ok_or("fixing sample time overflow")?;
    if next <= at_ms {
        return Err("observation: missing past samples prevent a forward guard");
    }
    let sum = path
        .values
        .range(first..next)
        .fold(Q::zero(), |s, (_, p)| s.add(&p.value));
    let remaining = Remaining {
        law,
        sum,
        count: PosQ::whole(n),
        native_scale,
    };
    let reference = path
        .value(law.reference_ms)
        .or_else(|| path.intermediate.get(&law.reference_ms))
        .ok_or("fixing reference missing")?;
    let source = GuardSource::Stream {
        party: Party::of(Scoped::of(&series.publisher.0, &series.publisher.1)),
        quantity: Quantity::of(Scoped::of(&series.publisher.1, &series.id)),
    };
    let agreed = |cell: &[Option<Resolution>]| {
        let value = cell.first()?.as_ref()?;
        cell.iter()
            .all(|r| r.as_ref() == Some(value))
            .then(|| value.clone())
    };
    let mut out = Vec::new();
    let mut start = 0;
    while start < regions.cells.len() {
        let outcome = agreed(&regions.cells[start]);
        let mut end = start + 1;
        while end < regions.cells.len() && agreed(&regions.cells[end]) == outcome {
            end += 1;
        }
        if let Some(resolution) = outcome {
            let low = remaining.bound(&regions.knots, start, true)?;
            let high = remaining.bound(&regions.knots, end, false)?;
            if !matches!((&low, &high), (Some(a), Some(b)) if a.compare(b) == Cmp::Greater) {
                out.push(FixingRegion {
                    guard: QuoteGuard {
                        source: source.clone(),
                        low,
                        high,
                    },
                    resolution,
                    next_sample_ms: next,
                    reference: reference.over(Sign::Pos, native_scale),
                });
            }
        }
        start = end;
    }
    Ok(out)
}
