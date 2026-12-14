//! Controls of the observation head on recorded CF Benchmarks frames.
//!
//! The fixture is every `cfbenchmarks_value` frame Kalshi sent for BRTI on
//! tape-20261214T0436Z (3,383 seconds, none missing), as recorded: the value at its instant, and
//! Kalshi's own trailing average over `[T - 60 s, T)` with the count of ticks it averaged. The
//! events are stated under the keys the codec states a relayed value by (`codec::relay`): party
//! `("publisher", "cf benchmarks")` on series `("cf benchmarks", "BRTI")`, and Kalshi's average
//! as party `("party", "kalshi")` labelled `trailing_mean 60 start_closed_end_open`. The fixing
//! is the one PMUS declares for its BRTI markets (`polymarket-us.brti_above_below`): the trailing
//! mean over `[T - 60 s, T)`, rounded to two places, to the nearest.

use super::*;
use exact::{
    instant::{Precision, UtcInstant},
    name::{Clock, Party, Quantity, Scoped},
    num::{Cmp, Int, Mag, PosMag, PosQ, Q, Sign},
    schema::ParamValue,
    unit::{Denominator, Dimension, UnitSpec},
};
use view::terms::{Fixing, Operator, PublishedSeries};

const FIXTURE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../rows/evidence/fixtures/kalshi/cfbenchmarks_brti_0436Z.csv"
);

struct Row {
    ms: i64,
    value: Q,
    average: Option<Q>,
    ticks: u32,
}

fn rows() -> Vec<Row> {
    let text = std::fs::read_to_string(FIXTURE).expect("the fixture is in the repository");
    let mut out = Vec::new();
    for line in text.lines() {
        let fields: Vec<&str> = line.split(',').collect();
        if fields.len() != 6 || fields[0].bytes().any(|b| !b.is_ascii_digit()) {
            continue;
        }
        let ms: i64 = fields[0].parse().expect("an instant");
        let value = intake::forecast::number(fields[1]).expect("a decimal");
        let average = if fields[2].is_empty() {
            None
        } else {
            Some(intake::forecast::number(fields[2]).expect("a ratio"))
        };
        let ticks: u32 = fields[3].parse().expect("a count");
        out.push(Row {
            ms,
            value,
            average,
            ticks,
        });
    }
    out
}

fn instant(ms: i64) -> UtcInstant {
    let sign = if ms < 0 { Sign::Neg } else { Sign::Pos };
    UtcInstant::on(
        Clock::of(Scoped::of(b"clock", b"cfbenchmarks")),
        Int::of(sign, Mag::from_u128(u128::from(ms.unsigned_abs()) * 1_000_000)),
        Precision::of(PosMag::from_u64(1_000_000).expect("positive")),
    )
}

fn usd() -> UnitSpec {
    UnitSpec::of(
        Dimension::Asset {
            asset: exact::name::Asset::of(Scoped::of(b"asset", b"USD")),
        },
        Denominator::One,
        PosQ::one(),
    )
}

fn spot(ms: i64, value: &Q) -> Event {
    Event::StreamTick {
        party: Party::of(Scoped::of(b"publisher", b"cf benchmarks")),
        quantity: Quantity::of(Scoped::of(b"cf benchmarks", b"BRTI")),
        stream_label: "BRTI".to_owned(),
        value: value.clone(),
        unit: usd(),
        valid_at: Some(instant(ms)),
    }
}

fn kalshi_average(ms: i64, value: &Q) -> Event {
    Event::StreamTick {
        party: Party::of(Scoped::of(b"party", b"kalshi")),
        quantity: Quantity::of(Scoped::of(b"cf benchmarks", b"BRTI")),
        stream_label: "trailing_mean 60 start_closed_end_open round 8".to_owned(),
        value: value.clone(),
        unit: usd(),
        valid_at: Some(instant(ms)),
    }
}

fn name(code: &[u8]) -> ParamValue {
    ParamValue::Quantity {
        quantity: Quantity::of(Scoped::of(b"observation value", code)),
    }
}

fn whole_number(n: u64) -> ParamValue {
    ParamValue::Scalar {
        value: Q::from_u64(n),
    }
}

/// PMUS's BRTI fixing for a window ending at `end_ms`.
fn fixing(end_ms: i64) -> Fixing {
    let p = |n: &[u8]| (b"parameter".to_vec(), n.to_vec());
    Fixing {
        series: PublishedSeries {
            publisher: (b"publisher".to_vec(), b"cf benchmarks".to_vec()),
            id: "BRTI".to_owned(),
        },
        operators: vec![
            Operator {
                op: (b"operator".to_vec(), b"trailing_mean".to_vec()),
                params: [
                    (p(b"end"), ParamValue::Instant { value: instant(end_ms) }),
                    (p(b"seconds"), whole_number(60)),
                    (p(b"interval"), name(b"start_closed_end_open")),
                ]
                .into_iter()
                .collect(),
            },
            Operator {
                op: (b"operator".to_vec(), b"round".to_vec()),
                params: [(p(b"places"), whole_number(2)), (p(b"mode"), name(b"nearest"))]
                    .into_iter()
                    .collect(),
            },
        ],
    }
}

fn risk() -> Q {
    crate::outcome::credal::total_risk()
}

fn fed(rows: &[Row], skip: Option<i64>, bump: Option<i64>) -> Head {
    let mut head = Head::new(&risk());
    let cent = Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(100).expect("positive"));
    for row in rows {
        if Some(row.ms) != skip {
            let value = if Some(row.ms) == bump {
                row.value.add(&cent)
            } else {
                row.value.clone()
            };
            head.observe(&spot(row.ms, &value)).expect("a tick");
        }
        if let Some(average) = &row.average {
            head.observe(&kalshi_average(row.ms, average)).expect("a tick");
        }
    }
    head
}

fn brti() -> Series {
    Series {
        publisher: (b"publisher".to_vec(), b"cf benchmarks".to_vec()),
        id: b"BRTI".to_vec(),
    }
}

/// Positive control: the program reads PMUS's declared fixing, and every recorded 60-second
/// window's exact mean equals the average Kalshi stated for it, to Kalshi's precision.
#[test]
fn every_recorded_window_mean_equals_kalshis_average() {
    let rows = rows();
    assert_eq!(rows.len(), 3383, "every second of BRTI on the tape");
    let program = Program::of(&fixing(rows[100].ms)).expect("PMUS's BRTI fixing");
    assert_eq!(program.seconds, 60);
    assert_eq!(program.closure, Closure::StartClosedEndOpen);
    assert_eq!(program.places, Some(2));
    let window = program.window();
    assert_eq!(window.len(), 60);
    assert_eq!(window[0], rows[100].ms - 60_000);
    assert_eq!(window[59], rows[100].ms - 1000);

    let head = fed(&rows, None, None);
    let path = head.paths.get(&brti()).expect("BRTI's path");
    assert_eq!(path.len(), 3383);
    assert_eq!(path.conflicts, 0);
    let full: Vec<&Row> = rows.iter().filter(|r| r.ticks == 60).collect();
    let agreement = head.agreement.get(&brti()).expect("compared");
    assert_eq!(agreement.disagreed, 0);
    assert_eq!(agreement.compared, u64::try_from(full.len()).expect("count"));
    assert!(agreement.compared > 3300);
    for row in full {
        let program = Program::of(&fixing(row.ms)).expect("program");
        let law = Law::at(&program, path, row.ms).expect("a law");
        let mean = law.exact_mean().expect("every second of the window is published");
        assert!(agrees(&mean, row.average.as_ref().expect("stated"), 8));
    }
}

/// Adversarial control: a second missing from the tape leaves the windows that hold it
/// unresolved, with a band that is no point; a second recorded a cent off is caught by every
/// Kalshi average whose window holds it, however round the average happens to be; and a
/// statement that states no rounding is never compared.
#[test]
fn a_missing_or_altered_second_is_seen() {
    let rows = rows();
    let gone = rows[2000].ms;
    let head = fed(&rows, Some(gone), None);
    let path = head.paths.get(&brti()).expect("path");
    let end = gone + 30_000;
    let law = Law::at(&Program::of(&fixing(end)).expect("program"), path, end).expect("a law");
    assert!(law.exact_mean().is_none());
    assert_eq!(law.n_observed, 59);
    let realized: f64 = Program::of(&fixing(end))
        .expect("program")
        .window()
        .iter()
        .map(|s| q_f64(&rows.iter().find(|r| r.ms == *s).expect("recorded").value))
        .sum::<f64>()
        / 60.0;
    let (lo, hi) = law.band(realized);
    assert!(lo > 0.0 && hi < 1.0 && lo <= hi, "a band, not a point: {lo} {hi}");

    let bumped = rows[2000].ms;
    let head = fed(&rows, None, Some(bumped));
    let agreement = head.agreement.get(&brti()).expect("compared");
    assert_eq!(agreement.disagreed, 60, "each window holding the second, and only those");

    let mut head = Head::new(&risk());
    for row in &rows {
        head.observe(&spot(row.ms, &row.value)).expect("a tick");
        if let Some(average) = &row.average {
            let mut event = kalshi_average(row.ms, average);
            if let Event::StreamTick { stream_label, .. } = &mut event {
                *stream_label = "trailing_mean 60 start_closed_end_open".to_owned();
            }
            head.observe(&event).expect("a tick");
        }
    }
    let agreement = head.agreement.get(&brti()).expect("held");
    assert_eq!(agreement.compared, 0);
    assert!(agreement.unstated > 3300);
}

/// Positive control on rounding: for every recorded window, the fixing's own value is its knot,
/// and the head states it is not below it and is at or below it, to its measurement bound.
#[test]
fn the_realized_fixing_is_exactly_on_its_own_knot() {
    let rows = rows();
    let mut head = fed(&rows, None, None);
    let hundred = PosQ::whole(PosMag::from_u64(100).expect("positive"));
    let mut checked = 0;
    for row in rows.iter().filter(|r| r.ticks == 60).step_by(37) {
        let calibrated = head.law(&fixing(row.ms), &instant(row.ms)).expect("a law");
        let mean = calibrated.law.exact_mean().expect("whole");
        let floored = mean.mul(&hundred.to_q()).floored();
        let cents = match floored.part {
            exact::num::Part::Whole | exact::num::Part::UnderHalf => floored.floor.to_q(),
            exact::num::Part::OverHalf => floored.floor.to_q().add(&Q::one()),
            // A tie: nearest leaves it to the text, and the head states both.
            exact::num::Part::Half => continue,
        };
        let fixing_value = cents.over(Sign::Pos, &hundred);
        let m = calibrated.measurement();
        assert!(m < 0.01, "measured on thousands of agreements: {m}");
        let (lo, hi) = calibrated.below(&fixing_value, true).expect("bounds");
        assert!(lo.is_zero() && q_f64(&hi) <= m + 1e-9);
        let (lo, hi) = calibrated.below(&fixing_value, false).expect("bounds");
        assert!(q_f64(&lo) >= 1.0 - m - 1e-9 && hi == Q::one());
        assert!(
            calibrated.law.boundary(&fixing_value, true).expect("boundary").compare(&mean)
                == Cmp::Less
        );
        checked += 1;
    }
    assert!(checked > 80);
}

/// The boundary of a knot on the two-place grid is half a cent below it for `<` and half a
/// cent above it for `<=`; a knot between grid values turns at the boundary above the grid value
/// below it, either way.
#[test]
fn rounding_turns_half_a_unit_from_the_knot() {
    let rows = rows();
    let head = fed(&rows, None, None);
    let path = head.paths.get(&brti()).expect("path");
    let end = rows[500].ms;
    let law = Law::at(&Program::of(&fixing(end)).expect("program"), path, end - 30_000).expect("law");
    let q = |s: &str| intake::forecast::number(s).expect("decimal");
    assert!(law.boundary(&q("47282.72"), true).expect("b") == q("47282.715"));
    assert!(law.boundary(&q("47282.72"), false).expect("b") == q("47282.725"));
    assert!(law.boundary(&q("47282.725"), true).expect("b") == q("47282.725"));
    assert!(law.boundary(&q("47282.725"), false).expect("b") == q("47282.725"));
}

/// The calibration's counts are a function of the path: trials run one after another, every
/// level's count is monotone in the level, and the upper distribution function's quantile is
/// never above the lower one's.
#[test]
fn calibration_counts_are_ordered_and_bounded() {
    let rows = rows();
    let mut head = fed(&rows, None, None);
    let last = rows.last().expect("rows").ms;
    for k in 0..9u32 {
        let lead = octave_lead_ms(k);
        let calibrated = head
            .law(&fixing(last + lead), &instant(last))
            .expect("a law at every octave the tape holds");
        let s = &calibrated.stratum;
        assert_eq!(octave(lead), k);
        assert!(s.trials > 0, "octave {k} ran trials");
        for j in 1..s.upper_hits.len() {
            assert!(s.upper_hits[j - 1] <= s.upper_hits[j]);
            assert!(s.lower_hits[j - 1] <= s.lower_hits[j]);
        }
        for j in 0..s.upper_hits.len() {
            assert!(s.upper_hits[j] <= s.lower_hits[j]);
            assert!(s.lower_hits[j] <= s.trials);
        }
    }
}
