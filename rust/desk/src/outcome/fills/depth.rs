//! Marketable IOC orders before the first local or peer trial. Count
//! every change as potentially adverse, since the change feed does not
//! identify the volume removed behind the touch. The survival model and
//! measured median response horizon are predictive inputs only.
use super::{
    BookIndex, Key, RoundTrips,
    activity::{Activity, SeriesKey},
};
use crate::outcome::observation::{down_grid, grid_q};
use crate::outcome::sleeve::u64_to_f64;
use exact::{
    num::{Cmp, Q},
    schema::BookLevel,
};
use std::sync::Arc;

// classified(wire_fact): SI nanoseconds in one second
const NS_PER_SEC: f64 = 1_000_000_000.0;
// classified(estimated_band): ln(2000) rounded up, from source_risk(3), the fourth source
const LOG_INV_ALPHA: f64 = 7.600_902_459_542_083;
// classified(estimated_band): fixed binary subdivision of the Padé argument
const HALVINGS: u32 = 8;
// classified(wire_fact): binary64 rounding allowance through the eight squarings
const ROUNDING_MARGIN: f64 = 1.0 - 1.0e-12;
// classified(estimated_band): launch adverse-selection margin on winning contact before empirical fills calibrate it
pub(super) const ADVERSE_HAIR: f64 = 0.95;
// classified(estimated_band): launch adverse-selection margin on losing contact before empirical fills calibrate it
pub(super) const UNFAVORABLE_SHIFT: f64 = 1.01;

#[derive(PartialEq, Eq)]
struct Exposure {
    events: u64,
    duration_ns: u64,
    triggered: Option<(u64, u64)>,
    latency_ns: u64,
}

type Ladder = Arc<[BookLevel]>;

/// Only cold rows read this support. The level slices share ownership with
/// the compiled menu, so equality of an unchanged ladder is constant-time.
#[derive(PartialEq, Eq)]
pub(super) struct Read {
    levels: Option<(Ladder, Ladder)>,
    exposure: Option<Exposure>,
}

/// Exact output-equivalent support key for cold IOC segment caching: two reads with equal
/// displayed ladders and equal quantized `(lower, favorable, unfavorable)` grid floors yield
/// bit-for-bit identical fill laws for every order on the book, even as socket clocks tick.
#[derive(Eq)]
pub(super) struct ColdKey {
    levels: Option<(Ladder, Ladder)>,
    floors: Option<(u64, u64, u64)>,
}

impl PartialEq for ColdKey {
    fn eq(&self, other: &Self) -> bool {
        if self.floors != other.floors {
            return false;
        }
        match (&self.levels, &other.levels) {
            (None, None) => true,
            (Some((ab, aa)), Some((bb, ba))) => {
                (Arc::ptr_eq(ab, bb) && Arc::ptr_eq(aa, ba)) || (ab == bb && aa == ba)
            }
            (Some(_), None) | (None, Some(_)) => false,
        }
    }
}

fn floors_grid(inputs: &Exposure, conditions: bool) -> (u64, u64, u64) {
    let uncond = lambda_upper_bound(inputs.events, inputs.duration_ns);
    let rate = match inputs.triggered {
        Some((events, duration_ns)) => uncond.max(lambda_upper_bound(events, duration_ns)),
        None => uncond,
    };
    let marginal = depth_floor(rate, inputs.latency_ns);
    let lower = down_grid(marginal);
    if !conditions || lower == 0 {
        return (lower, 0, 0);
    }
    (
        lower,
        down_grid(marginal * ADVERSE_HAIR),
        down_grid((marginal * UNFAVORABLE_SHIFT).min(1.0)),
    )
}

impl ColdKey {
    pub(super) fn levels_match(&self, levels: Option<&(Ladder, Ladder)>) -> bool {
        match (&self.levels, levels) {
            (None, None) => true,
            (Some((ab, aa)), Some((bb, ba))) => {
                (Arc::ptr_eq(ab, bb) && Arc::ptr_eq(aa, ba)) || (ab == bb && aa == ba)
            }
            (Some(_), None) | (None, Some(_)) => false,
        }
    }

    pub(super) fn floors_match(&self, floors: Option<(u64, u64, u64)>) -> bool {
        self.floors == floors
    }

    pub(super) fn set_floors(&mut self, floors: Option<(u64, u64, u64)>) {
        self.floors = floors;
    }

    pub(super) fn matches(
        &self,
        levels: Option<&(Ladder, Ladder)>,
        floors: Option<(u64, u64, u64)>,
    ) -> bool {
        self.floors_match(floors) && self.levels_match(levels)
    }
}

pub(super) fn floors_of(
    span: Option<(u64, u64)>,
    triggered: Option<(u64, u64)>,
    observed_ns: Option<u64>,
    rtt_ns: Option<u64>,
    now: u64,
    conditions: bool,
) -> Option<(u64, u64, u64)> {
    let (events, duration_ns) = span?;
    let age = now.checked_sub(observed_ns?)?;
    let latency_ns = age.checked_add(rtt_ns?)?;
    Some(floors_grid(
        &Exposure { events, duration_ns, triggered, latency_ns },
        conditions,
    ))
}

impl Read {
    pub(super) fn cold_key(&self, conditions: bool) -> ColdKey {
        ColdKey {
            levels: self.levels.clone(),
            floors: self.exposure.as_ref().map(|inputs| floors_grid(inputs, conditions)),
        }
    }

    pub(super) fn at(
        books: &BookIndex,
        activity: &Activity,
        routes: &RoundTrips,
        name: &(String, Key),
        streams: &[SeriesKey],
        now: u64,
    ) -> Self {
        let (span, triggered, active_end) = activity.span_and_triggered(name, streams, books, now);
        let confirmed_ns = match (books.observed(name), active_end) {
            (Some(obs), Some(end)) if obs >= end => Some(obs),
            (Some(_) | None, Some(end)) => Some(end),
            (obs, None) => obs,
        };
        Self::of(
            books.displayed(name).cloned(),
            span,
            triggered,
            confirmed_ns,
            routes.measured(&name.0),
            now,
        )
    }

    /// The read from its parts: the displayed ladders, the window's events and observed time,
    /// optional trigger-conditioned post-jump exposure when a coupled series is actively triggered,
    /// the instant the book was last confirmed and the route's measured delay. The age the depletion
    /// law prices is `now` less that instant, plus the route.
    pub(super) fn of(
        levels: Option<(Ladder, Ladder)>,
        span: Option<(u64, u64)>,
        triggered: Option<(u64, u64)>,
        observed_ns: Option<u64>,
        rtt_ns: Option<u64>,
        now: u64,
    ) -> Self {
        let exposure = span.and_then(|(events, duration_ns)| {
            let age = now.checked_sub(observed_ns?)?;
            let latency_ns = age.checked_add(rtt_ns?)?;
            Some(Exposure { events, duration_ns, triggered, latency_ns })
        });
        Self { levels, exposure }
    }

    /// Add a parent leg's measured round-trip delay onto this book's exposure
    /// for a contingent sequential child IOC (`age(book) + RTT(parent) + RTT(child)`).
    /// Fails closed (`exposure: None`) whenever `extra_ns` is unmeasured or overflows.
    pub(super) fn with_extra_delay(mut self, extra_ns: Option<u64>) -> Self {
        self.exposure = self.exposure.and_then(|mut exp| {
            exp.latency_ns = exp.latency_ns.checked_add(extra_ns?)?;
            Some(exp)
        });
        self
    }

    /// Conservative survival factor `<= exp(-lambda_upper * extra_ns)` across an
    /// additional sequential wait `extra_ns` (used to discount warm fill priors).
    pub(super) fn delay_survival(&self, extra_ns: u64) -> Option<f64> {
        let exp = self.exposure.as_ref()?;
        let uncond = lambda_upper_bound(exp.events, exp.duration_ns);
        let rate = match exp.triggered {
            Some((events, duration_ns)) => uncond.max(lambda_upper_bound(events, duration_ns)),
            None => uncond,
        };
        Some(depth_floor(rate, extra_ns).clamp(0.0, 1.0))
    }
}

/// Select the worst-case (highest upper-envelope depletion rate) exposure among
/// actively triggered series for one book.
pub(super) fn worst_triggered(
    exposures: impl IntoIterator<Item = (u64, u64)>,
) -> Option<(u64, u64)> {
    let mut best: Option<((u64, u64), f64)> = None;
    for (events, duration_ns) in exposures {
        if duration_ns == 0 {
            continue;
        }
        let rate = lambda_upper_bound(events, duration_ns);
        if best.is_none_or(|(_, prev)| rate > prev) {
            best = Some(((events, duration_ns), rate));
        }
    }
    best.map(|(exp, _)| exp)
}

/// One selected book can support many order sizes and limits. Only the
/// coverage test changes. Materialize the three model values once per menu.
pub(super) struct Pricing {
    pub(super) read: Read,
    floors: Option<(Q, Q, Q)>,
}

impl Pricing {
    pub(super) fn new(read: Read) -> Self {
        Self { read, floors: None }
    }

    pub(super) fn covers(&self, buy: bool, limit: &Q, size: &Q) -> bool {
        self.read.levels.as_ref().is_some_and(|(bids, asks)| {
            covers(if buy { asks } else { bids }, buy, limit, size)
        })
    }

    pub(super) fn floors_grid_opt(&self, conditions: bool) -> Option<(u64, u64, u64)> {
        self.read
            .exposure
            .as_ref()
            .map(|inputs| floors_grid(inputs, conditions))
    }

    pub(super) fn bounds(
        &mut self,
        buy: bool,
        limit: &Q,
        size: &Q,
        conditions: bool,
    ) -> Result<(Q, Q, Q), &'static str> {
        let enough =
            self.read.levels.as_ref().is_some_and(|(bids, asks)| {
                covers(if buy { asks } else { bids }, buy, limit, size)
            });
        if !enough {
            return Err("fill law: displayed depth below size");
        }
        let inputs = self
            .read
            .exposure
            .as_ref()
            .ok_or("fill law: cold IOC missing latency or depletion rate")?;
        let (lower, favorable, unfavorable) = self.floors.get_or_insert_with(|| {
            let (lo, fav, unfav) = floors_grid(inputs, conditions);
            (grid_q(lo), grid_q(fav), grid_q(unfav))
        });
        if buy {
            Ok((lower.clone(), favorable.clone(), unfavorable.clone()))
        } else {
            Ok((lower.clone(), unfavorable.clone(), favorable.clone()))
        }
    }
}

fn covers(levels: &[BookLevel], buy: bool, limit: &Q, size: &Q) -> bool {
    if !size.is_positive() {
        return false;
    }
    let mut total = Q::zero();
    for level in levels {
        let within = if buy {
            level.price.compare(limit) != Cmp::Greater
        } else {
            level.price.compare(limit) != Cmp::Less
        };
        // Market ladders are ordered best first. No deeper level can help.
        if !within {
            break;
        }
        if level.qty.is_positive() {
            total = total.add(&level.qty);
            if total.compare(size) != Cmp::Less {
                return true;
            }
        }
    }
    false
}

/// Upper sub-gamma envelope for a fixed Poisson exposure. This does not
/// assume observation before the first book or add any pseudo-duration.
pub(super) fn lambda_upper_bound(events: u64, duration_ns: u64) -> f64 {
    let nu = u64_to_f64(events) + 1.0;
    // classified(estimated_band): sub-gamma upper tail at log(1/alpha)
    (nu + (2.0 * nu * LOG_INV_ALPHA).sqrt() + LOG_INV_ALPHA)
        / (u64_to_f64(duration_ns) / NS_PER_SEC)
}

/// (2-u)/(2+u) <= exp(-u) over 0..2. Subdivide once at a fixed scale,
/// then square back. This keeps the approximation monotone across scales.
/// Returns the unconditional survival lower bound `<= exp(-rate * latency)`;
/// adverse-selection margin [`ADVERSE_HAIR`] is applied once in [`floors_grid`].
fn depth_floor(rate: f64, latency_ns: u64) -> f64 {
    if !rate.is_finite() || rate < 0.0 {
        return 0.0;
    }
    if rate == 0.0 || latency_ns == 0 {
        return 1.0;
    }
    let x = rate * (u64_to_f64(latency_ns) / NS_PER_SEC);
    let u = x / f64::from(1_u32 << HALVINGS);
    // classified(estimated_band): Padé [1/1] numerator reaches zero here
    let two = 2.0;
    if u >= two {
        return 0.0;
    }
    let mut y = (two - u) / (two + u);
    for _ in 0..HALVINGS {
        y *= y;
    }
    y * ROUNDING_MARGIN
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::observation::{down, q_f64};
    fn floor(depth: &Q, size: &Q, rate: f64, ns: u64) -> Q {
        let level = BookLevel {
            price: Q::one(),
            qty: depth.clone(),
        };
        if covers(&[level], true, &Q::one(), size) {
            down(depth_floor(rate, ns))
        } else {
            Q::zero()
        }
    }

    #[test]
    fn depth_floor_respects_exact_exp_lower_bound_and_applies_adverse_hair_once() {
        let d = Q::from_u64(20);
        let q = Q::from_u64(10);

        let zero_lambda = floor(&d, &q, 0.0, 50_000_000);
        let zero_latency = floor(&d, &q, 10.0, 0);
        assert!(zero_lambda == Q::one());
        assert!(zero_lambda == zero_latency);

        for &(lambda, latency_ns) in &[
            (0.01, 1_000_000u64),
            (1.0, 10_000_000),
            (2.0, 50_000_000),
            (5.0, 50_000_000),
            (10.0, 100_000_000),
            (25.0, 200_000_000),
            (100.0, 100_000_000),
        ] {
            let x = lambda * (u64_to_f64(latency_ns) / NS_PER_SEC);
            let exact = (-x).exp();
            let floor = floor(&d, &q, lambda, latency_ns);
            let floor_f = q_f64(&floor);
            assert!(
                floor_f <= exact,
                "floor {floor_f} exceeded {exact} at x={x}"
            );
            assert!(floor.compare(&Q::one()) != Cmp::Greater);
            assert!(
                exact - floor_f < 1.0e-5,
                "floor {floor_f} too loose vs {exact} at x={x}"
            );
        }

        // Verify ADVERSE_HAIR applies strictly once (never squared) on winning contact and
        // `delay_survival` never exceeds `exp(-lambda_upper * extra_ns)`.
        let ladder: Ladder = Arc::from(vec![BookLevel {
            price: Q::one(),
            qty: d.clone(),
        }]);
        let observed = 1_000_000_000_000u64;
        let read = Read::of(
            Some((ladder.clone(), ladder)),
            Some((10, 60_000_000_000)),
            None,
            Some(observed),
            Some(25_000_000),
            observed + 225_000_000,
        );
        let rate = lambda_upper_bound(10, 60_000_000_000);
        let total_latency = 250_000_000u64;
        let exact_marginal = (-rate * (u64_to_f64(total_latency) / NS_PER_SEC)).exp();
        for extra_ns in [1_000_000u64, 15_000_000, 100_000_000, 500_000_000] {
            let surv = read.delay_survival(extra_ns).expect("delay survival");
            let exact_extra = (-rate * (u64_to_f64(extra_ns) / NS_PER_SEC)).exp();
            assert!(
                surv <= exact_extra,
                "delay_survival {surv} overstated exact exp(-lambda*extra)={exact_extra} at extra_ns={extra_ns}"
            );
            assert!(exact_extra - surv < 1.0e-5);
        }
        let (lower, favorable, adverse) = Pricing::new(read)
            .bounds(true, &Q::one(), &q, true)
            .expect("cold IOC bounds");
        let lower_f = q_f64(&lower);
        let fav_f = q_f64(&favorable);
        let adv_f = q_f64(&adverse);
        assert!(lower_f <= exact_marginal && exact_marginal - lower_f < 1.0e-4);
        assert!(fav_f <= exact_marginal * ADVERSE_HAIR);
        assert!(
            fav_f > exact_marginal * ADVERSE_HAIR * ADVERSE_HAIR + 0.01,
            "favorable floor {fav_f} must apply ADVERSE_HAIR once, not squared ({})",
            exact_marginal * ADVERSE_HAIR * ADVERSE_HAIR
        );
        assert!(fav_f < lower_f && lower_f < adv_f && adv_f <= 1.0);

        assert!(floor(&Q::from_u64(9), &q, 1.0, 1_000_000).is_zero());
        assert!(floor(&d, &Q::zero(), 1.0, 1_000_000).is_zero());
        assert!(floor(&d, &q, f64::NAN, 1_000_000).is_zero());
        assert!(floor(&d, &q, f64::INFINITY, 1_000_000).is_zero());
        assert!(floor(&d, &q, -1.0, 1_000_000).is_zero());
    }

    /// Age widens the law: the same book confirmed 0.5 s before the decision and 30 s before it
    /// states a strictly lower fill floor at 30 s, so K = [floor, 1] is strictly wider.
    #[test]
    fn an_older_confirmation_states_a_strictly_wider_law() {
        let level = |price: u64, qty: u64| BookLevel { price: Q::from_u64(price), qty: Q::from_u64(qty) };
        let ladder: Ladder = Arc::from(vec![level(1, 100)]);
        let levels = Some((ladder.clone(), ladder));
        let observed = 1_000_000_000_000;
        let floor = |age_ns: u64| {
            let read = Read::of(levels.clone(), Some((3, 60_000_000_000)), None, Some(observed), Some(13_000_000), observed + age_ns);
            Pricing::new(read).bounds(true, &Q::from_u64(1), &Q::from_u64(10), false).expect("a law").0
        };
        let young = floor(500_000_000);
        let old = floor(30_000_000_000);
        assert!(young.is_positive());
        assert!(old.compare(&young) == Cmp::Less, "30 s states a strictly lower floor than 0.5 s");
    }

    #[test]
    fn triggered_post_jump_exposure_never_understates_unconditional_rate_and_tightens_floor() {
        let level = |price: u64, qty: u64| BookLevel { price: Q::from_u64(price), qty: Q::from_u64(qty) };
        let ladder: Ladder = Arc::from(vec![level(1, 100)]);
        let levels = Some((ladder.clone(), ladder));
        let observed = 1_000_000_000_000;
        let eval = |triggered| {
            let read = Read::of(
                levels.clone(),
                Some((2, 60_000_000_000)),
                triggered,
                Some(observed),
                Some(25_000_000),
                observed + 100_000_000,
            );
            Pricing::new(read).bounds(true, &Q::from_u64(1), &Q::from_u64(10), false).expect("a law").0
        };
        let calm = eval(None);
        // Active race window: 6 book changes in 2 seconds -> much higher lambda_U^cond.
        let raced = eval(Some((6, 2_000_000_000)));
        // Even if conditional window observed quieter depletion than unconditional,
        // max(uncond, cond) never weakens the unconditional floor.
        let quieter = eval(Some((0, 600_000_000_000)));
        assert!(raced.compare(&calm) == Cmp::Less);
        assert!(quieter == calm);
    }

    #[test]
    fn depth_floor_is_monotone_in_lambda_and_latency() {
        let d = Q::from_u64(20);
        let q = Q::from_u64(10);
        let lambdas = [0.0, 1.0e-6, 0.1, 0.5, 1.0, 2.5, 5.0, 10.0, 50.0, 500.0];
        let latencies = [
            0u64,
            1_000,
            1_000_000,
            25_000_000,
            50_000_000,
            100_000_000,
            250_000_000,
            1_000_000_000,
        ];
        for &lat in &latencies {
            for pair in lambdas.windows(2) {
                let lo = floor(&d, &q, pair[0], lat);
                let hi = floor(&d, &q, pair[1], lat);
                assert!(hi.compare(&lo) != Cmp::Greater);
            }
        }
        for &lam in &lambdas {
            for pair in latencies.windows(2) {
                let lo = floor(&d, &q, lam, pair[0]);
                let hi = floor(&d, &q, lam, pair[1]);
                assert!(hi.compare(&lo) != Cmp::Greater);
            }
        }
        let a = floor(&d, &q, 1.0, 10_000_000);
        let b = floor(&d, &q, 5.0, 10_000_000);
        let c = floor(&d, &q, 1.0, 100_000_000);
        assert!(b.compare(&a) == Cmp::Less);
        assert!(c.compare(&a) == Cmp::Less);
    }

    #[test]
    fn envelope_matches_the_fill_source_and_strengthens_with_evidence() {
        assert!((-LOG_INV_ALPHA).exp() <= q_f64(&crate::outcome::credal::source_risk(3)));
        let quiet = lambda_upper_bound(0, 10_000_000_000);
        assert!(quiet > 0.0 && quiet < lambda_upper_bound(0, 1_000_000_000));
        assert!(lambda_upper_bound(50, 1_000_000_000) > 50.0);
    }

    #[test]
    fn recorded_depth_respects_side_limit_and_exact_size() {
        let frame: serde_json::Value = serde_json::from_slice(include_bytes!(
            "../../../../../rows/evidence/fixtures/okx/ws_book_snapshot.json"
        ))
        .unwrap();
        for (buy, side) in [(true, "asks"), (false, "bids")] {
            let book = &frame["payload"]["data"][0][side];
            let levels = [0, 1].map(|i: usize| BookLevel {
                price: intake::forecast::number(book[i][0].as_str().unwrap()).unwrap(),
                qty: intake::forecast::number(book[i][1].as_str().unwrap()).unwrap(),
            });
            let [first, next] = &levels;
            let size = first.qty.add(&next.qty);
            assert!(covers(&levels, buy, &first.price, &first.qty));
            assert!(!covers(&levels, buy, &first.price, &size));
            assert!(covers(&levels, buy, &next.price, &size));
            assert!(!covers(&levels, buy, &next.price, &size.add(&Q::one())));
        }
    }
}
