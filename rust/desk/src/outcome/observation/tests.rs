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
    num::{Cmp, Int, Mag, PosMag, PosQ, Sign, Q},
    schema::ParamValue,
    unit::{Denominator, Dimension, UnitSpec},
};
use view::terms::{Fixing, Operator, PublishedSeries};

const FIXTURE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../rows/evidence/fixtures/kalshi/cfbenchmarks_brti_0436Z.csv"
);

pub(super) struct Row {
    ms: i64,
    pub(super) value: Q,
    average: Option<Q>,
    ticks: u32,
}

pub(super) fn rows() -> Vec<Row> {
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

#[test]
fn scale_revisions_and_unit_conflicts_on_recorded_window() {
    let rows = rows();
    let mut head = fed(&rows[..100], None, None);
    let sample = &rows[88];
    let mut same = spot(sample.ms, &sample.value.mul(&Q::from_u64(100)));
    let Event::StreamTick { unit, .. } = &mut same else {panic!()};
    *unit = UnitSpec::of(usd().numerator().clone(),Denominator::One,
        PosQ::of(PosMag::one(),PosMag::from_u64(100).expect("cent")));
    head.observe(&same).expect("equivalent units");
    let end = rows[99].ms;
    let law = |h:&mut Head| h.law(&fixing(end),&instant(end));
    let mut fork=head.snapshot();
    let mut wrong=spot(sample.ms,&sample.value);
    let Event::StreamTick {unit,..}=&mut wrong else {panic!()};
    *unit=UnitSpec::of(Dimension::Ratio,Denominator::One,PosQ::one());
    fork.observe(&wrong).expect("unit change");
    assert!(law(&mut fork).is_err());
    assert!(law(&mut head).is_ok());
    head.observe(&spot(sample.ms,&sample.value.add(&Q::one()))).expect("conflict");
    assert!(law(&mut head).is_err());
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
    assert_eq!(program.rounding.map(|r| r.places), Some(2));
    let window = program.window();
    assert_eq!(window.len(), 60);
    assert_eq!(window[0], rows[100].ms - 60_000);
    assert_eq!(window[59], rows[100].ms - 1000);

    let head = fed(&rows, None, None);
    let path = head.paths.get(&brti()).expect("BRTI's path");
    assert_eq!(path.len(), 3383);
    assert_eq!(path.conflicts, 0);
    let amended = fed(&rows, None, Some(rows[100].ms));
    assert_ne!(head.digest(),amended.digest());
    assert_eq!(head.digest(),head.snapshot().digest());
    for observed in [&head,&amended] {
        let mut rebuilt = observed.snapshot();
        rebuilt.commitment = commitment::Commitment::default();
        for (key, agreement) in rebuilt.agreement.iter().rev() {
            rebuilt.commitment.agreement(key,agreement);
        }
        for (series,path) in rebuilt.paths.iter().rev() {
            rebuilt.commitment.path(series,path);
        }
        assert_eq!(rebuilt.digest(),observed.digest());
    }
    let full: Vec<&Row> = rows.iter().filter(|r| r.ticks == 60).collect();
    let key = (brti(), program.seconds, program.closure);
    let agreement = head.agreement.get(&key).expect("compared");
    assert_eq!(agreement.disagreed, 0);
    assert_eq!(agreement.compared, u64::try_from(full.len()).expect("count"));
    assert!(agreement.compared > 3300);
    assert_eq!(agreement.trials, agreement.compared.div_ceil(60));
    assert_eq!(agreement.misses, 0);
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
    let key = (brti(), 60, Closure::StartClosedEndOpen);
    let agreement = head.agreement.get(&key).expect("compared");
    assert_eq!(agreement.disagreed, 60, "each window holding the second, and only those");
    assert_eq!(agreement.misses, 1);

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
    let agreement = head.agreement.get(&key).expect("held");
    assert_eq!(agreement.compared, 0);
    assert!(agreement.unstated > 3300);
}

#[test]
fn partial_quarter_and_rolling_comparisons_have_separate_evidence() {
    let rows = rows();
    let t = 1_797_223_441_000;
    let end = rows.iter().position(|r| r.ms == t).expect("recorded quarter");
    let mut head = fed(&rows[end - 60..=end], None, None);
    let rolling = (brti(), 60, Closure::StartClosedEndOpen);
    let before = head.agreement[&rolling].compared;
    let mut partial = kalshi_average(t, &rows[end].value);
    if let Event::StreamTick { stream_label, .. } = &mut partial {
        *stream_label = "trailing_mean 1 start_open_end_closed quarter_hour round 8".into();
    }
    head.observe(&partial).unwrap();
    head.observe(&partial).unwrap();
    let one = &head.agreement[&(brti(), 1, Closure::StartOpenEndClosed)];
    assert_eq!((one.compared, one.trials, one.misses), (2, 1, 0));
    if let Event::StreamTick { stream_label, .. } = &mut partial {
        *stream_label = "trailing_mean 60 start_open_end_closed quarter_hour round 8".into();
    }
    head.observe(&partial).unwrap();
    assert_eq!(head.agreement[&(brti(), 60, Closure::StartOpenEndClosed)].misses, 1);
    assert_eq!(head.agreement[&rolling].compared, before);
    assert_eq!(head.agreement[&rolling].disagreed, 0);
}

/// For every recorded window the measured interval includes the fixing on its own knot.
#[test]
fn the_realized_fixing_is_exactly_on_its_own_knot() {
    let rows = rows();
    let mut head = fed(&rows, None, None);
    let hundred = PosQ::whole(PosMag::from_u64(100).expect("positive"));
    let mut checked = 0;
    for row in rows.iter().filter(|r| r.ticks == 60).step_by(37) {
        let calibrated = head.law(&fixing(row.ms), &instant(row.ms)).expect("a law");
        let mean = calibrated.law.exact_mean().expect("whole");
        let mut raw = fixing(row.ms);
        raw.operators.pop();
        let raw = head.law(&raw, &instant(row.ms)).expect("unrounded");
        let (strict_lo, strict_hi) = raw.below(&mean,true).expect("strict");
        let (inclusive_lo, inclusive_hi) = raw.below(&mean,false).expect("inclusive");
        assert!(strict_lo.is_zero() && strict_hi.compare(&inclusive_lo)==Cmp::Less && inclusive_hi == Q::one());
        let floored = mean.mul(&hundred.to_q()).floored();
        let cents = match floored.part {
            exact::num::Part::Whole | exact::num::Part::UnderHalf => floored.floor.to_q(),
            exact::num::Part::OverHalf => floored.floor.to_q().add(&Q::one()),
            // A tie: nearest leaves it to the text, and the head states both.
            exact::num::Part::Half => continue,
        };
        let fixing_value = cents.over(Sign::Pos, &hundred);
        let m = calibrated.measurement();
        assert!(m > 0.0 && m < drivers::measurement_error(0, 0));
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
fn intermediate_publications_reprice_only_unobserved_seconds() {
    // SBE template 33 on tape-20261214T0436Z, receipt order in the same ledgers as
    // the template 32 fixture. The following whole seconds resolve these two trials.
    let leads = [(1_797_223_100_800, "47233.30"), (1_797_223_101_800, "47233.83")];
    let file = rows();
    let start = file.iter().position(|r| r.ms + 800 == leads[0].0).unwrap();
    let mut head = fed(&file[..=start], None, None);
    for (index, (ms, raw)) in leads.into_iter().enumerate() {
        let end = ms + 1200;
        let before = head.law(&fixing(end), &instant(ms - 1)).unwrap();
        let update = intake::forecast::number(raw).unwrap();
        head.observe(&spot(ms, &update)).unwrap();
        let after = head.law(&fixing(end), &instant(ms)).unwrap();
        assert_eq!(after.law.n_observed, 59);
        assert_eq!(before.law.observed_sum_f64, after.law.observed_sum_f64);
        assert_eq!(after.law.reference_ms, ms);
        assert_eq!(after.law.reference, q_f64(&update));
        assert!(after.law.s2_hi < before.law.s2_hi);
        assert_eq!(after.stratum.trials, u64::try_from(index).unwrap());
        let future = &file[start + index + 1];
        assert!(after.law.reference != q_f64(&future.value));
        head.observe(&spot(future.ms, &future.value)).unwrap();
        let closed = head.law(&fixing(end), &instant(future.ms)).unwrap();
        let mean = closed.law.exact_mean().unwrap();
        assert!(agrees(&mean, file[start + index + 2].average.as_ref().unwrap(), 8));
    }
    let mut late = fed(&file[..=start+1], None, None);
    late.observe(&spot(leads[0].0, &intake::forecast::number(leads[0].1).unwrap())).unwrap();
    assert!(late.paths[&brti()].intermediate.is_empty());
}

fn kalshi_listing(market: &serde_json::Value) -> view::Listing {
    let codecs = intake::declared_codecs().unwrap();
    let payload = serde_json::to_vec(&serde_json::json!({"markets":[market]})).unwrap();
    let mut view = view::Folded::default();
    for event in codecs.decode("kalshi", "rest/markets", "", 1, &payload).unwrap() {
        view.apply(1, view::Stamp { wall_ns: 1, monotonic_ns: 1 }, &event);
    }
    view.resolved_listing_by_code("kalshi", market["ticker"].as_str().unwrap()).unwrap()
}

fn declare_brti_alias(head: &mut Head) {
    let markets: serde_json::Value =
        serde_json::from_str(include_str!("tests/settlement.json")).unwrap();
    let payload = serde_json::json!({"events":[{"markets":[markets[0].clone()]}]});
    let events = intake::declared_codecs()
        .unwrap()
        .decode(
            "polymarket-us",
            "rest/events",
            "",
            1,
            &serde_json::to_vec(&payload).unwrap(),
        )
        .unwrap();
    let product: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../../rows/evidence/fixtures/coinbase/rest_product_spot.json"
    ))
    .unwrap();
    let instruments = intake::declared_codecs()
        .unwrap()
        .decode(
            "coinbase",
            "rest/product",
            "",
            1,
            &serde_json::to_vec(&product["payload"]).unwrap(),
        )
        .unwrap();
    for event in events.iter().chain(&instruments) {
        if let Event::ListingDeclared {
            listing,
            params,
            legs,
            ..
        } = event
        {
            head.public
                .declare_listing(listing, params, !legs.is_empty());
        }
    }
}

#[test]
fn a_series_mention_does_not_determine_a_sampling_rule() {
    let markets: Vec<serde_json::Value> =
        serde_json::from_str(include_str!("tests/crypto_average.json")).unwrap();
    for market in markets {
        let listing = kalshi_listing(&market);
        let key = scoped_key(listing.agreement.id());
        assert!(pricing::bind(&key, None, &[]).is_err());
    }
}

#[test]
fn fx_award_needs_a_bound_fixing_before_it_can_be_priced() {
    let raw: serde_json::Value = serde_json::from_str(include_str!("tests/pyth_fx.json")).unwrap();
    let listing = kalshi_listing(&raw);
    let binary = include_bytes!("../../../../codec/tests/fixtures/pyth_cad.sbe");
    let ticks = intake::declared_codecs()
        .unwrap()
        .decode("kalshi", "ws/v2", "", 1, binary)
        .unwrap();
    let mut head = Head::new(&risk());
    for tick in &ticks {
        head.observe(tick).unwrap();
    }
    let terms = intake::terms::declared_terms().unwrap();
    let spec = terms
        .iter()
        .find_map(|event| {
            let Event::VenueTermDeclared(term) = event else {
                return None;
            };
            let view::terms::VenueTermRule::ContractSpec(spec) = &term.rule else {
                return None;
            };
            (term.id == "kalshi.strike_greater").then_some(spec)
        })
        .unwrap();
    let award = spec.award(&listing).unwrap().unwrap();
    let key = scoped_key(listing.agreement.id());
    assert!(pricing::bind(&key, Some(&award), &[]).is_err());
    let mut measured = award;
    let mut term = fixing(1_801_233_000_000);
    term.operators.truncate(1);
    term.operators[0]
        .params
        .insert(super::key(b"parameter", b"seconds"), whole_number(1));
    term.operators[0].params.insert(
        super::key(b"parameter", b"interval"),
        name(b"start_open_end_closed"),
    );
    term.series.publisher.1 = b"pyth".to_vec();
    term.series.id = "FX.USD/CAD".into();
    measured.pays_on = view::terms::PaysOn::Observation(term);
    let bound = pricing::bind(&key, Some(&measured), &[]).unwrap();
    assert!(bound.regions.knots == vec![intake::forecast::number("1.4125").unwrap()]);
    assert!(bound.regions.cells[1][0] == Some(Resolution::Determined(Q::zero())));
    assert!(bound.regions.cells[2][0] == Some(Resolution::Determined(Q::one())));
    let Event::StreamTick {
        valid_at: Some(at), ..
    } = &ticks[0]
    else {
        panic!()
    };
    let law = head.law(bound.fixing, at).unwrap();
    assert_eq!(law.law.reference, 1.44304);
    assert_eq!(law.law.n_observed, 0);
}

#[test]
fn first_publication_prices_and_leads_are_conditional_on_the_recorded_book() {
    let file = rows();
    let first = &file[0];
    let mut head = fed(&file[..1], None, None);
    declare_brti_alias(&mut head);
    let end = first.ms + 61_000;
    let calibrated = head.law(&fixing(end), &instant(first.ms)).unwrap();
    assert_eq!(
        (calibrated.agreement.trials, calibrated.stratum.trials),
        (0, 0)
    );
    let (lo, hi) = calibrated.below(&first.value, true).unwrap();
    assert!(lo.is_positive() && hi.compare(&Q::one()) == exact::num::Cmp::Less);
    assert!(drivers::measurement_error(1, 1) > drivers::measurement_error(0, 0));
    let mut folded = view::Folded::default();
    let data =
        include_bytes!("../../../../../rows/evidence/fixtures/coinbase/ws_l2_snapshot_spot.json");
    let mut events = intake::declared_codecs()
        .unwrap()
        .decode("coinbase", "ws/advanced", "", 1, data)
        .unwrap();
    let t = view::Stamp {
        wall_ns: u64::try_from(first.ms).unwrap() * 1_000_000,
        monotonic_ns: 7,
    };
    for event in &events {
        folded.apply(1, t, event)
    }
    head.public
        .record(
            &folded,
            &[spot(first.ms, &first.value)],
            2,
            t,
            &head.paths,
            &head.units,
        )
        .unwrap();
    let market = head.public.at(&folded, &head.units);
    let levels = (calibrated.law.reference, calibrated.law.reference);
    assert!(market
        .price(&brti(), &calibrated.law, levels)
        .guards
        .is_empty());
    let derive = |book: &view::Folded| {
        head.public
            .at(book, &head.units)
            .price(&brti(), &calibrated.law, levels)
    };
    // The same public BTC-USD ladder after a parallel move. The counterfactual
    // movement is measured relative to its own book at publisher receipt.
    for event in &mut events {
        if let Event::BookSnapshot { bids, asks, .. } = event {
            for level in bids.iter_mut().chain(asks) {
                level.price = level.price.add(&Q::from_u64(50));
            }
        }
        folded.apply(3, t, event);
    }
    let price = derive(&folded);
    head.public.check_commitment();
    assert!(price.engines.contains("coinbase lead"));
    assert_eq!(price.guards.len(), 1);
    let strike = calibrated.law.reference;
    assert!(price.model.unwrap().cdf(strike).0 < calibrated.law.band(strike).0);
    let mut closed = calibrated.law.clone();
    closed.n_observed = closed.n_window;
    assert!(head
        .public
        .at(&folded, &head.units)
        .price(&brti(), &closed, levels)
        .guards
        .is_empty());
}

#[test]
fn names_alone_never_establish_a_book_to_publisher_link() {
    // 0501Z ledger 0 CF value and segment 0 OKX spot fields, in source units.
    let codecs = intake::declared_codecs().unwrap();
    let ms = 1_797_310_898_000_i64;
    let raw = br#"{"type":"cfbenchmarks_value_5hz","sid":2,"msg":{"data":"{\"type\":\"value\",\"time\":1797310898000,\"id\":\"AAVEUSD_RTI\",\"value\":\"85.3978\"}"}}"#;
    let events = codecs.decode("kalshi", "ws/v2", "k", 1, raw).unwrap();
    let mut head = Head::new(&risk());
    for event in &events {
        head.observe(event).unwrap();
    }
    let mut program = fixing(ms + 61_000);
    program.series.id = "AAVEUSD_RTI".into();
    let series = Series::of_fixing(&program);
    let law = head.law(&program, &instant(ms)).unwrap().law;
    let mut folded = view::Folded::default();
    let apply = |state: &mut view::Folded, seq, time: u64, bid: &str, ask: &str| {
        let frame = serde_json::json!({"code":"0","data":[{
            "instType":"SPOT","instId":"AAVE-USDT","last":"85.52",
            "askPx":"85.46","askSz":ask,"bidPx":"85.44","bidSz":bid,"ts":time.to_string()
        }]});
        let bytes = serde_json::to_vec(&frame).unwrap();
        let ticks = codecs
            .decode("okx", "rest/tickers_spot", "", 1, &bytes)
            .unwrap();
        for tick in &ticks {
            state.apply(
                seq,
                view::Stamp {
                    wall_ns: time * 1_000_000,
                    monotonic_ns: seq,
                },
                tick,
            );
        }
    };
    apply(&mut folded, 1, 1_797_310_897_075, "0.515", "0.643144");
    let stamp = view::Stamp {
        wall_ns: 1_797_310_898_000_000_000,
        monotonic_ns: 2,
    };
    head.public
        .record(&folded, &events, 2, stamp, &head.paths, &head.units)
        .unwrap();
    let levels = (law.reference, law.reference);
    assert!(head
        .public
        .at(&folded, &head.units)
        .price(&series, &law, levels)
        .model
        .is_none());
    apply(&mut folded, 3, 1_797_310_902_869, "2.487968", "0.641907");
    let market = head.public.at(&folded, &head.units);
    let price = market.price(&series, &law, levels);
    assert!(price.model.is_none() && price.guards.is_empty());
    let mut other = series;
    other.publisher.1 = b"pyth".to_vec();
    assert!(market.price(&other, &law, levels).model.is_none());
}

#[test]
fn each_spot_publication_updates_the_lead_from_the_benchmark_instant() {
    use intake::markets::Markets;
    use tape::shm::{
        cells::{CellBook, Cells, SeriesValue},
        changes::{Change, Level, Made, Value},
    };
    let ring = std::env::temp_dir().join(format!("semarb-anchor-{}.ring", std::process::id()));
    let cells = Cells::create(&ring.with_extension("cells"), 7).unwrap();
    let mut stream = Markets::open_oldest(&ring).unwrap();
    let mut bytes = Vec::new();
    usd().encode(&mut bytes);
    let stream_slot = cells
        .series(
            (b"publisher", b"cf benchmarks"),
            (b"cf benchmarks", b"BRTI"),
            b"BRTI",
            &bytes,
        )
        .unwrap();
    let slot = cells
        .slot("coinbase", b"coinbase product", b"BTC-USD")
        .unwrap();
    let data =
        include_bytes!("../../../../../rows/evidence/fixtures/coinbase/ws_l2_snapshot_spot.json");
    let events = intake::declared_codecs()
        .unwrap()
        .decode("coinbase", "ws/advanced", "", 1, data)
        .unwrap();
    let (bids, asks) = events
        .iter()
        .find_map(|e| {
            if let Event::BookSnapshot { bids, asks, .. } = e {
                Some((bids, asks))
            } else {
                None
            }
        })
        .unwrap();
    let file = rows();
    let sample = &file[0];
    let ns = u64::try_from(sample.ms).unwrap() * 1_000_000;
    let made = |receipt| Made {
        receipt,
        wall_ns: ns + receipt,
        monotonic_ns: receipt,
        stream_id: 1,
    };
    let book = |receipt, shift| {
        let top_level = |price: &Q, quantity: &Q| {
            let (price, price_scale) =
                view::decimal_units(&price.add(&Q::from_u64(shift))).unwrap();
            let (quantity, quantity_scale) = view::decimal_units(quantity).unwrap();
            Level {
                price,
                price_scale,
                quantity,
                quantity_scale,
            }
        };
        let bid = top_level(&bids[0].price, &bids[0].qty);
        let ask = top_level(&asks[0].price, &asks[0].qty);
        let book = CellBook {
            receipt,
            book_sequence: receipt,
            epoch: 1,
            stream_id: 1,
            wall_ns: made(receipt).wall_ns,
            monotonic_ns: receipt,
            flags: 0,
            bid_scales: (bid.price_scale, bid.quantity_scale),
            ask_scales: (ask.price_scale, ask.quantity_scale),
            bids: &[(bid.price, bid.quantity)],
            asks: &[(ask.price, ask.quantity)],
        };
        let cell_seq = cells.write(slot, &book).unwrap();
        cells.changes().publish_book(made(receipt), slot, cell_seq, &book).unwrap();
    };
    let mut head = Head::new(&risk());
    declare_brti_alias(&mut head);
    let mut folded = view::Folded::default();
    book(1, 0);
    let applied = head
        .overlay(&mut folded.market, &mut stream, |_| {})
        .unwrap();
    assert_eq!((applied.runs.len(), applied.books), (1, 1));
    let (units, scale) = view::decimal_units(&sample.value).unwrap();
    let cell_seq = cells.write_series(
        stream_slot,
        &SeriesValue {
            value: units,
            scale,
            receipt: 2,
            wall_ns: ns + 2,
            monotonic_ns: 2,
            stream_id: 1,
            valid_ns: ns,
            flags: 0,
            seq: 0,
        },
    );
    let value = Value {
        units,
        scale,
        valid_ns: ns,
        flags: 0,
    };
    cells
        .changes()
        .publish(
            made(2),
            &[Change::Series {
                slot: stream_slot,
                cell_seq,
                value,
            }],
        )
        .unwrap();
    let applied = head
        .overlay(&mut folded.market, &mut stream, |_| {})
        .unwrap();
    assert_eq!((applied.runs.len(), applied.books), (1, 0));
    let law = head
        .law(&fixing(sample.ms + 61_000), &instant(sample.ms))
        .unwrap()
        .law;
    let at = (law.reference, law.reference);
    book(3, 50);
    let applied = head
        .overlay(&mut folded.market, &mut stream, |_| {})
        .unwrap();
    assert_eq!((applied.runs.len(), applied.books), (1, 1));
    let change = head
        .public
        .at(&folded, &head.units)
        .price(&brti(), &law, at);
    assert!(change.engines.contains("coinbase lead"));
    assert!(change.model.unwrap().cdf(law.reference).0 < law.band(law.reference).0);
}

#[test]
fn real_market_overlay_values_each_benchmark_publication_on_arrival() {
    use intake::markets::Markets;
    use tape::shm::{
        cells::{Cells, SeriesValue},
        changes::{Change, Made, Value},
    };
    let ring = std::env::temp_dir().join(format!("semarb-observation-{}.ring", std::process::id()));
    let cells = Cells::create(&ring.with_extension("cells"), 7).unwrap();
    let mut bytes = Vec::new();
    usd().encode(&mut bytes);
    let slot = cells
        .series(
            (b"publisher", b"cf benchmarks"),
            (b"cf benchmarks", b"BRTI"),
            b"BRTI",
            &bytes,
        )
        .unwrap();
    let file = rows();
    let mut burst_source = Markets::open_oldest(&ring).unwrap();
    let mut observed = Markets::open_oldest(&ring).unwrap();
    let mut head = Head::new(&risk());
    let mut view = view::Market::default();
    for (seq, row) in file.iter().enumerate() {
        let receipt = u64::try_from(seq).unwrap();
        let wall_ns = u64::try_from(row.ms).unwrap() * 1_000_000;
        let (value, scale) = view::decimal_units(&row.value).unwrap();
        let made = Made {
            receipt,
            wall_ns,
            monotonic_ns: receipt + 1,
            stream_id: 10,
        };
        let cell_seq = cells.write_series(
            slot,
            &SeriesValue {
                receipt,
                wall_ns,
                monotonic_ns: made.monotonic_ns,
                stream_id: made.stream_id,
                value,
                scale,
                valid_ns: wall_ns,
                flags: 0,
                seq: 0,
            },
        );
        if seq == 0 {
            let empty = head.overlay(&mut view, &mut observed, |_| {}).unwrap();
            assert!(empty.reread && empty.runs.is_empty());
            assert!(view.stream_ticks().is_empty());
            assert!(!head.paths.contains_key(&brti()));
            assert_eq!(observed.position(), 0);
        }
        cells
            .changes()
            .publish(
                made,
                &[Change::Series {
                    slot,
                    cell_seq,
                    value: Value {
                        units: value,
                        scale,
                        valid_ns: wall_ns,
                        flags: 0,
                    },
                }],
            )
            .unwrap();
        let summary = head.overlay(&mut view, &mut observed, |_| {}).unwrap();
        assert_eq!(summary.runs.len(), 1);
        let current = view.stream_ticks().values().next().unwrap();
        assert!(current.value == row.value && current.unit == usd());
        assert_eq!(current.cut, receipt);
        assert!(head.paths[&brti()].value(row.ms) == Some(&row.value));
    }
    let path = &head.paths[&brti()];
    assert_eq!(path.len(), file.len());
    for row in &file {
        assert!(path.value(row.ms) == Some(&row.value));
    }
    let latest = file.last().unwrap();
    let current = view.stream_ticks().values().next().unwrap();
    assert!(current.value == latest.value && current.unit == usd());
    assert_eq!(
        current.stamp.monotonic_ns,
        u64::try_from(file.len()).unwrap()
    );
    // A single burst runs the ordered fold on its worker. Every receipt,
    // carried clock and unresolved study must match the inline reader,
    // even though the series cell already holds the very last tick.
    let mut burst = Head::new(&risk());
    let mut market = view::Market::default();
    let mut delivered = 0;
    let result = burst.overlay(&mut market, &mut burst_source, |change| {
        if let intake::markets::Observed::Series(tick) = change {
            assert_eq!(tick.made.receipt, delivered);
            delivered += 1;
        }
    }).unwrap();
    assert_eq!(result.runs.len(), file.len());
    assert_eq!(delivered, observed.position());
    let mut expected = Vec::new();
    let mut actual = Vec::new();
    head.write_checkpoint(&mut expected).unwrap();
    burst.write_checkpoint(&mut actual).unwrap();
    assert!(expected == actual);
    let quiet = burst.overlay(&mut market, &mut burst_source, |_| panic!("duplicate")).unwrap();
    assert!(quiet.runs.is_empty());
    assert_eq!(head.digest(), burst.digest());
    let closed = fixing(latest.ms + 1000);
    assert!(head
        .law(&closed, &instant(latest.ms))
        .unwrap()
        .law
        .exact_mean()
        .is_some());
}

#[test]
fn four_publications_before_the_first_whole_second_price_without_settling() {
    // 0343Z, receipts 18956, 23213, 27084, 31978, decision 35903, then 37496.
    let start=1_797_306_200_000_i64;
    let mut head=Head::new(&risk());
    let program=fixing(start+60_000);
    for (millis,raw) in [(200,"45156.03"),(400,"45156.42"),(600,"45157.03"),(800,"45157.71")] {
        head.observe(&spot(start+millis,&intake::forecast::number(raw).unwrap())).unwrap();
        assert!(head.law(&program,&instant(start+199)).is_err());
        let law=head.law(&program,&instant(start+millis)).unwrap().law;
        assert_eq!(law.reference_ms,start+millis);
        assert_eq!(law.n_observed,0);
        assert!(law.exact_mean().is_none());
    }
    head.observe(&spot(start+1000,&intake::forecast::number("45152.78").unwrap())).unwrap();
    let cut=head.law(&program,&instant(start+1009)).unwrap().law;
    assert_eq!((cut.reference_ms,cut.n_observed),(start+1000,1));
}

#[test]
fn asset_tags_do_not_substitute_for_a_governing_program() {
    for body in [
        include_str!("tests/one_touch.json"),
        include_str!("tests/settlement.json"),
    ] {
        let markets: serde_json::Value = serde_json::from_str(body).unwrap();
        let payload = serde_json::json!({"events":[{"markets":markets}]});
        let events = intake::declared_codecs()
            .unwrap()
            .decode(
                "polymarket-us",
                "rest/events",
                "",
                1,
                &serde_json::to_vec(&payload).unwrap(),
            )
            .unwrap();
        let mut folded = view::Folded::default();
        for event in &events {
            folded.apply(
                1,
                view::Stamp {
                    wall_ns: 1,
                    monotonic_ns: 1,
                },
                event,
            );
        }
        let listings = folded.resolved_listings();
        assert_eq!(listings.len(), markets.as_array().unwrap().len());
        for listing in listings {
            let key = scoped_key(listing.agreement.id());
            assert!(pricing::bind(&key, None, &[]).is_err());
        }
    }
}

#[test]
fn recorded_excursions_survive_reversals_only_inside_complete_eligible_windows() {
    let file = rows();
    let mut head = fed(&file[..574], None, None);
    let first = file[0].ms;
    let at = file[573].ms;
    let horizon = fixing(at + 60_000);
    let mut forecast = head.law(&horizon, &instant(at)).unwrap();
    let path = &head.paths[&brti()];
    let high = Q::from_u64(47_257);
    let low = Q::from_u64(47_156);
    // Independently sorted middle 36 average 47257.03638... at [168,228),
    // 47155.22611... at [374,434), and 47179.76305... at [514,574).
    for (up, strike, expected) in [(true, &high, Q::zero()), (false, &low, Q::one())] {
        forecast.statistic =
            statistic::Statistic::at(path, &forecast.law, at, [12, 12], Some((up, first))).unwrap();
        let (lo, hi) = forecast.recorded_below(strike, true).unwrap();
        assert!(lo == expected && hi == expected);
        let late =
            statistic::Statistic::at(path, &forecast.law, at, [12, 12], Some((up, file[514].ms)))
                .unwrap();
        assert!(late.crossed(strike, None).is_none());
        let early = statistic::Statistic::at(
            path,
            &forecast.law,
            file[100].ms,
            [12, 12],
            Some((up, first)),
        )
        .unwrap();
        assert!(early.crossed(strike, None).is_none());
    }
    let end = Program::of(&fixing(at + 1000)).unwrap();
    let completed = Law::at(&end, path, at).unwrap();
    let full =
        statistic::Statistic::at(path, &completed, at, [12, 12], Some((true, first))).unwrap();
    let maximum = full.exact(&completed).unwrap().unwrap();
    assert!(maximum.mul(&Q::from_u64(3600)) == Q::from_u64(170_125_331));
    assert_eq!(full.crossed(&maximum, Some(true)), Some(false));
    assert_eq!(full.crossed(&maximum, Some(false)), None);
    assert_eq!(full.crossed(&maximum, None), None);
    let mut gap = fed(&file[168..228], Some(file[190].ms), None);
    let path = gap.paths.get_mut(&brti()).unwrap();
    let absent =
        statistic::Statistic::at(path, &forecast.law, at, [12, 12], Some((true, first))).unwrap();
    assert!(absent.crossed(&high, None).is_none());
    path.note(file[190].ms, &file[190].value);
    let repaired =
        statistic::Statistic::at(path, &forecast.law, at, [12, 12], Some((true, first))).unwrap();
    assert_eq!(repaired.crossed(&high, None), Some(false));

    // Same publication times, different suffixes from a shared decision snapshot.
    let original = fed(&file[..100], None, None);
    let mut fork = original.snapshot();
    let mut original = original;
    for row in &file[100..228] {
        original.observe(&spot(row.ms, &row.value)).unwrap();
        fork.observe(&spot(row.ms, &file[0].value)).unwrap();
    }
    for (branch, hit) in [
        (&original, Some(false)),
        (&fork, None),
        (&original, Some(false)),
    ] {
        let stat = statistic::Statistic::at(
            &branch.paths[&brti()],
            &forecast.law,
            at,
            [12, 12],
            Some((true, first)),
        )
        .unwrap();
        assert_eq!(stat.crossed(&high, None), hit);
    }
}

#[test]
fn typed_rolling_window_uses_every_sample_before_the_first_evaluation() {
    let file = rows();
    let end = file[573].ms;
    let mut term = fixing(end);
    let mean = &mut term.operators[0].params;
    mean.insert(
        key(b"parameter", b"interval"),
        name(b"start_open_end_closed"),
    );
    for label in [b"trim_lower", b"trim_upper"] {
        mean.insert(
            key(b"parameter", label),
            ParamValue::Scalar {
                value: intake::forecast::number("0.20").unwrap(),
            },
        );
    }
    term.operators.push(Operator {
        op: key(b"operator", b"running_max"),
        params: BTreeMap::from([
            (
                key(b"parameter", b"start"),
                ParamValue::Instant {
                    value: instant(file[226].ms),
                },
            ),
            (
                key(b"parameter", b"end"),
                ParamValue::Instant {
                    value: instant(end),
                },
            ),
            (
                key(b"parameter", b"interval"),
                name(b"start_open_end_closed"),
            ),
        ]),
    });
    let mut recorded = fed(&file[..=573], None, None);
    let forecast = recorded.law(&term, &instant(end)).unwrap();
    let maximum = forecast.statistic.exact(&forecast.law).unwrap().unwrap();
    assert!(maximum.mul(&Q::from_u64(3600)) == Q::from_u64(170_125_331));
    let mut broken = fed(&file[..=573], Some(file[168].ms), None);
    let with_gap = broken.law(&term, &instant(end)).unwrap();
    assert!(with_gap.statistic.exact(&with_gap.law).unwrap().is_none());
    term.operators[0].params.insert(
        key(b"parameter", b"trim_lower"),
        ParamValue::Scalar {
            value: intake::forecast::number("0.01").unwrap(),
        },
    );
    assert!(recorded.law(&term, &instant(end)).is_err());
}

#[test]
fn declared_trim_is_applied_to_the_recorded_window() {
    let file = rows();
    let at = file[100].ms;
    let mut head = fed(&file[..=100], None, None);
    let mut term = fixing(at);
    for label in [b"trim_lower", b"trim_upper"] {
        term.operators[0].params.insert(
            key(b"parameter", label),
            ParamValue::Scalar {
                value: intake::forecast::number("0.20").unwrap(),
            },
        );
    }
    let priced = head.law(&term, &instant(at)).unwrap();
    term.operators[0]
        .params
        .insert(key(b"parameter", b"unrecognized"), whole_number(1));
    assert!(head.law(&term, &instant(at)).is_err());
    let path = &head.paths[&brti()];
    let end = Program::of(&fixing(at)).unwrap();
    let mut sorted: Vec<_> = end
        .window()
        .iter()
        .map(|ms| path.value(*ms).unwrap())
        .collect();
    sorted.sort_by(|a, b| q_f64(a).total_cmp(&q_f64(b)));
    let expected = sorted[12..48]
        .iter()
        .fold(Q::zero(), |sum, v| sum.add(v))
        .over(Sign::Pos, &PosQ::whole(PosMag::from_u64(36).unwrap()));
    assert!(priced.statistic.exact(&priced.law).unwrap() == Some(expected));
    let earlier = at - 30_000;
    let partial = Law::at(&end, path, earlier).unwrap();
    let map = statistic::Statistic::at(path, &partial, earlier, [12, 12], None).unwrap();
    let mut prev = 0.0;
    for value in sorted {
        let (low, high) = map.forecast(&partial, None, q_f64(value)).unwrap();
        assert!(prev <= low && low <= high && high <= 1.0);
        prev = low;
    }
}

#[test]
fn publication_guard_tracks_the_cell_quantity_and_the_actual_clock() {
    let file = rows();
    let row = &file[80];
    let mut head = fed(&file[..=80], None, None);
    let law = head
        .law(&fixing(row.ms + 61_000), &instant(row.ms))
        .unwrap()
        .law;
    let path = &head.paths[&brti()];
    let mut folded = view::Folded::default();
    assert!(regions::publication(&folded, &brti(), path, &law).is_err());
    let cents = row.value.mul(&Q::from_u64(100));
    let mut tick = spot(row.ms, &cents);
    let Event::StreamTick { unit, .. } = &mut tick else {
        panic!()
    };
    *unit = UnitSpec::of(
        usd().numerator().clone(),
        Denominator::One,
        PosQ::of(PosMag::one(), PosMag::from_u64(100).unwrap()),
    );
    folded.apply(
        1,
        view::Stamp {
            wall_ns: 1,
            monotonic_ns: 1,
        },
        &tick,
    );
    let guard = regions::publication(&folded, &brti(), path, &law).unwrap();
    let Event::StreamTick { unit, valid_at, .. } = &tick else { panic!() };
    let cell = intake::book_cells::series_value(
        &cents, unit, valid_at.as_ref(), 1, tape::clock::Stamp { wall_ns: 1, monotonic_ns: 1 }, 1,
    );
    let normalized = intake::book_cells::series_quantity(cell.value, cell.scale, cell.flags);
    assert!(guard.low == normalized && normalized.as_ref() == Some(&row.value));
    assert!(guard.high == guard.low);
    folded.apply(
        2,
        view::Stamp {
            wall_ns: 2,
            monotonic_ns: 2,
        },
        &spot(file[81].ms, &file[81].value),
    );
    assert!(regions::publication(&folded, &brti(), path, &law).is_err());
}

#[test]
fn fixing_boundaries_select_different_wings_and_share_the_interpolated_expiry() {
    // 0043Z, mark and forward fields from options receipt 235, instrument
    // fields from 5486, first BRTI from 1763. Independent term interpolation.
    let mut folded = view::Folded::default();
    let mut marks = Vec::new();
    let mut instruments = Vec::new();
    let at = 1_797_295_392_800_i64;
    let t0 = 1_797_321_600_000_i64;
    let t1 = 1_797_408_000_000_i64;
    for (name, strike, iv, forward, ms, expiry) in [
        (
            "BTC-15DEC26-45000-C",
            45000,
            84.01,
            45678.17,
            1797295391155_i64,
            t0,
        ),
        (
            "BTC-15DEC26-48000-C",
            48000,
            86.69,
            45682.60,
            1797295391140_i64,
            t0,
        ),
        (
            "BTC-16DEC26-45000-C",
            45000,
            75.67,
            45672.06,
            1797295391144_i64,
            t1,
        ),
        (
            "BTC-16DEC26-48000-C",
            48000,
            61.74,
            45672.06,
            1797295391142_i64,
            t1,
        ),
    ] {
        marks.push(serde_json::json!({"instrument_name":name,"mark_iv":iv,
            "creation_timestamp":ms,"underlying_price":forward,"base_currency":"BTC","quote_currency":"BTC"}));
        instruments.push(serde_json::json!({"state":"open","price_index":"btc_usd","kind":"option",
            "instrument_name":name,"expiration_timestamp":expiry,"strike":strike,"option_type":"call",
            "base_currency":"BTC","counter_currency":"USD","quote_currency":"BTC","contract_size":1,
            "min_trade_amount":0.1,"tick_size":0.0001,"settlement_currency":"BTC"}));
    }
    let codecs = intake::declared_codecs().unwrap();
    for (seq, channel, data) in [
        (235, "rest/options_btc", marks),
        (5486, "rest/instruments_btc", instruments),
    ] {
        let body = serde_json::json!({"jsonrpc":"2.0","id":1,"result":data});
        let events = codecs
            .decode(
                "deribit",
                channel,
                "",
                1,
                &serde_json::to_vec(&body).unwrap(),
            )
            .unwrap();
        for event in &events {
            folded.apply(
                seq,
                view::Stamp {
                    wall_ns: 1797295393230603553,
                    monotonic_ns: seq,
                },
                event,
            );
        }
    }
    let mut head = Head::new(&risk());
    declare_brti_alias(&mut head);
    head.observe(&spot(at, &intake::forecast::number("45699.35").unwrap()))
        .unwrap();
    let mid = (t0 + t1) / 2;
    let mut forecast = head.law(&fixing(mid + 1000), &instant(at)).unwrap();
    let market = head.public.at(&folded, &head.units);
    let knots = [
        Q::from_u64(44_900),
        Q::from_u64(46_000),
        Q::from_u64(48_100),
    ];
    let (engines, guards) = market.condition(&brti(), &mut forecast, &knots).unwrap();
    assert!(engines.contains("options surface"));
    assert_eq!(forecast.market.len(), 6);
    assert!(!forecast.time_weighted);
    let mut mixed = forecast.clone();
    mixed.market.clear();
    mixed.law.realized_variance = true;
    market.condition(&brti(), &mut mixed, &knots).unwrap();
    assert!(mixed.time_weighted);
    assert_eq!(guards.len(), 8);
    let law = &forecast.law;
    for (k, left, right) in [
        (&knots[0], 0.8401_f64, 0.7567_f64),
        (&knots[2], 0.8669, 0.6174),
    ] {
        let c = q_f64(&law.boundary(k, true).unwrap());
        let v = (left * left * fi(t0 - at) + right * right * fi(t1 - at)) / (2.0 * fi(mid - at));
        let t = law.exposure_seconds / 31_536_000.0;
        let expected = super::super::upstream::Lognormal::new(
            (law.reference, law.reference),
            (
                (v * 0.95 * 0.95 * 0.80 * t).ln_1p(),
                (v * 1.05 * 1.05 * 1.25 * t).ln_1p(),
            ),
        )
        .unwrap()
        .cdf(c);
        let observed = forecast.market[&c.to_bits()].cdf(c);
        assert!((expected.0 - observed.0).abs() < 1e-12 && (expected.1 - observed.1).abs() < 1e-12);
    }
    let c = q_f64(&law.boundary(&knots[1], true).unwrap());
    let interior = forecast.market[&c.to_bits()].cdf(c);
    assert_ne!(
        interior,
        forecast.market[&q_f64(&law.boundary(&knots[0], true).unwrap()).to_bits()].cdf(c)
    );
    assert_ne!(
        interior,
        forecast.market[&q_f64(&law.boundary(&knots[2], true).unwrap()).to_bits()].cdf(c)
    );
}

#[test]
fn real_deribit_ticker_joins_its_declared_instrument_once() {
    let tick: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../../../rows/evidence/fixtures/deribit/ws_ticker_option.json"
    ))
    .unwrap();
    let data = &tick["payload"]["params"]["data"];
    // Fields of BTC-15DEC26-46500-C on tape-0043Z, receipt 5486, instrument 750278.
    let listed = serde_json::json!({"jsonrpc":"2.0","id":1,"result":[{
        "state":"open","price_index":"btc_usd","kind":"option",
        "instrument_name":"BTC-15DEC26-46500-C","expiration_timestamp":1797321600000_u64,
        "strike":46500,"option_type":"call","base_currency":"BTC","counter_currency":"USD",
        "quote_currency":"BTC","contract_size":1,"min_trade_amount":0.1,"tick_size":0.0001,
        "settlement_currency":"BTC"
    }]});
    let mut folded = view::Folded::default();
    let mut head = Head::new(&risk());
    declare_brti_alias(&mut head);
    let ms = data["timestamp"].as_i64().unwrap();
    let file = rows();
    for row in &file[..4] {
        head.observe(&spot(row.ms, &row.value)).unwrap();
    }
    let stamp = view::Stamp {
        wall_ns: u64::try_from(ms).unwrap() * 1_000_000,
        monotonic_ns: 15,
    };
    for (seq, channel, frame) in [
        (1, "ws/api/v2", &tick["payload"]),
        (2, "rest/instruments_btc", &listed),
    ] {
        let records = intake::declared_codecs()
            .unwrap()
            .decode(
                "deribit",
                channel,
                "",
                1,
                &serde_json::to_vec(frame).unwrap(),
            )
            .unwrap();
        for event in &records {
            folded.apply(seq, stamp, event);
        }
        let law = head.law(&fixing(ms + 60_000), &instant(ms)).unwrap();
        let price =
            head.public
                .at(&folded, &head.units)
                .price(&brti(), &law.law, (46_500.0, 46_500.0));
        if seq == 1 {
            assert!(price.model.is_none(), "a contract code is no listing");
        } else {
            assert!(price.model.is_some());
            assert_eq!(price.guards.len(), 4);
            let mark=price.guards.iter().find(|guard|matches!(&guard.source,
                view::GuardSource::Stream{quantity,..} if quantity.id().registry()==b"deribit mark iv"
            )).expect("IV guard");
            assert!(mark.low == Some(intake::forecast::number("0.5737").unwrap()));
            let raw = folded
                .market
                .stream_ticks()
                .values()
                .find(|t| t.quantity.id().registry() == b"deribit mark iv")
                .unwrap();
            assert!(raw.unit.quantity(&raw.value) == intake::forecast::number("0.5737").unwrap());
            assert!(mark.low == mark.high);
        }
    }
}

#[test]
fn calibration_counts_are_ordered_and_bounded() {
    let rows = rows();
    let mut head = fed(&rows, None, None);
    let last = rows.last().expect("rows").ms;
    for k in 0..9u32 {
        let lead = octave_lead_ms(k);
        // StartClosedEndOpen window `[end - 60s, end)` has last second at `end - 1s`, so adding
        // 1,000 ms places the final unpublished second `lead` ms after `last`.
        let calibrated = head
            .law(&fixing(last + lead + 1000), &instant(last))
            .expect("a law at every octave the tape holds");
        let s = &calibrated.stratum;
        assert_eq!(octave(lead), k);
        assert!(s.trials > 0, "octave {k} ran trials");
        assert!(
            calibrated.law.exact_mean().is_none(),
            "octave {k} must have at least one unpublished second"
        );
        if k == 0 {
            // Regression control for the octave-0 exact-mean ULP bug: tails must not collapse to a
            // flat 0.35 across all levels.
            assert!(
                s.upper_hits[0] * 10 < s.trials,
                "octave 0 lower tail collapsed: {}/{}",
                s.upper_hits[0],
                s.trials
            );
            assert!(
                *s.lower_hits.last().unwrap() * 10 > s.trials * 9,
                "octave 0 upper tail collapsed: {}/{}",
                s.lower_hits.last().unwrap(),
                s.trials
            );
        }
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

/// General 1D `Graph` lowering via `cells::distinguish`: verifies both a binary threshold
/// (`stated >= strike`) and a two-knot Kalshi range bucket (`k_lo <= stated < k_hi`) over the
/// real recorded `0436Z` BRTI path.
#[test]
fn general_1d_graph_lowering_bounds_binary_thresholds_and_range_buckets_on_real_brti() {
    use exact::amount::ScalarExpr as E;
    use reading::formula::{Clock as FClock, Flow, FlowKey as FKey, Graph, Program};
    use reading::semantic::egraph::{ClaimKey, ClauseId, CoordSpan, LoweredReading};
    use reading::semantic::model::ByteSpan;

    let rows = rows();
    let mut head = fed(&rows, None, None);
    let end = rows[2000].ms;
    let calibrated = head
        .law(&fixing(end), &instant(end - 12_000))
        .expect("calibrated 12s lead");
    let spot_here = &rows[2000].value;
    let hundred = Q::from_u64(100);
    let k_lo = spot_here.sub(&hundred);
    let k_hi = spot_here.add(&hundred);
    let flow_key = FKey {
        obligation: "pay".into(),
        asset: (b"asset".to_vec(), b"USD".to_vec()),
        observation: FClock::Event("close".into()),
        due: FClock::Event("settle".into()),
    };
    let stated_in = E::Input {
        name: port_name(Port::Stated),
    };
    let s0 = E::Input {
        name: port_name(Port::Slot(0)),
    };
    let s1 = E::Input {
        name: port_name(Port::Slot(1)),
    };
    let one_e = || E::Const { value: Q::one() };
    let zero_e = || E::Const { value: Q::zero() };
    let le_e = |a: ValueExpr, b: ValueExpr| E::IfLe {
        a: Box::new(a),
        b: Box::new(b),
        when_le: Box::new(one_e()),
        otherwise: Box::new(zero_e()),
    };
    let lt_e = |a: ValueExpr, b: ValueExpr| E::IfLe {
        a: Box::new(b),
        b: Box::new(a),
        when_le: Box::new(zero_e()),
        otherwise: Box::new(one_e()),
    };
    // 1. Binary threshold: pays 1 iff stated >= slot0 (`k_lo <= stated`).
    let bin_graph = Graph {
        requirements: Vec::new(),
        flows: vec![Flow {
            key: flow_key.clone(),
            when: le_e(s0.clone(), stated_in.clone()),
            amount: one_e(),
            evidence: Vec::new(),
        }],
    };
    let mut bin_fixed = Bindings::new();
    bin_fixed.insert(port_name(Port::Slot(0)), k_lo.clone());
    let span = CoordSpan::new("test", ByteSpan { start: 0, end: 1 }).unwrap();
    let mut bin_claim = LoweredClaim {
        claim: ClaimKey {
            registry: "kalshi market".into(),
            code: "KXBTCD-TEST-BIN".into(),
        },
        clause: ClauseId::new("test", ByteSpan { start: 0, end: 1 }).unwrap(),
        edge: "e".into(),
        construction: None,
        basis: None,
        observation: span.clone(),
        fixed: bin_fixed,
        slots: 1,
        programs: vec![Program::new(bin_graph.clone())],
        reading: LoweredReading::Collapsed {
            program: Program::new(bin_graph),
        },
        observation_term: None,
        depends: Default::default(),
    };
    let bin_regions = evaluate_claim_regions(&bin_claim)
        .expect("eval binary")
        .expect("piecewise constant");
    assert_eq!(bin_regions.knots.len(), 1);
    let bin_bounds = region_resolution_bounds(&bin_regions, &calibrated, 0.0).expect("bounds");
    let yes_bin = bin_bounds
        .iter()
        .find(|(r, _)| *r == Resolution::Determined(Q::one()))
        .expect("yes");
    // Spot is $100 above k_lo with 12 s left -> P(YES) must be strongly positive.
    assert!(
        q_f64(&yes_bin.1 .0) > 0.5,
        "binary deep-ITM lower bound too low: {}",
        q_f64(&yes_bin.1 .0)
    );

    // 2. Range bucket: pays 1 iff k_lo <= stated < k_hi (`s0 <= stated` AND `stated < s1`).
    let ge_lo = le_e(s0, stated_in.clone());
    let lt_hi = lt_e(stated_in, s1);
    let in_range = E::IfLe {
        a: Box::new(ge_lo),
        b: Box::new(zero_e()),
        when_le: Box::new(zero_e()),
        otherwise: Box::new(lt_hi),
    };
    let range_graph = Graph {
        requirements: Vec::new(),
        flows: vec![Flow {
            key: flow_key,
            when: in_range,
            amount: one_e(),
            evidence: Vec::new(),
        }],
    };
    let mut range_fixed = Bindings::new();
    range_fixed.insert(port_name(Port::Slot(0)), k_lo);
    range_fixed.insert(port_name(Port::Slot(1)), k_hi);
    let range_claim = LoweredClaim {
        claim: ClaimKey {
            registry: "kalshi market".into(),
            code: "KXBTC-TEST-RANGE".into(),
        },
        clause: ClauseId::new("test", ByteSpan { start: 0, end: 1 }).unwrap(),
        edge: "e".into(),
        construction: None,
        basis: None,
        observation: span,
        fixed: range_fixed,
        slots: 2,
        programs: vec![Program::new(range_graph.clone())],
        reading: LoweredReading::Collapsed {
            program: Program::new(range_graph),
        },
        observation_term: None,
        depends: Default::default(),
    };
    let range_regions = evaluate_claim_regions(&range_claim)
        .expect("eval range")
        .expect("piecewise constant");
    assert_eq!(range_regions.knots.len(), 2);
    let at_ms = end - 12_000;
    let mut tape_view = view::Folded::default();
    let stamp = view::Stamp {wall_ns: u64::try_from(at_ms).unwrap()*1_000_000, monotonic_ns: 1_000_000};
    let sample = rows.iter().find(|row| row.ms == at_ms).unwrap();
    tape_view.apply(1, stamp, &spot(at_ms, &sample.value));
    tape_view.apply(2, stamp, &Event::ClockReading {
        authority: Party::of(Scoped::of(b"publisher", b"cf benchmarks")),
        server_utc: instant(at_ms), offset_ns: Some(0), uncertainty_ns: Some(123),
    });
    let causal = fed(&rows[..rows.partition_point(|row| row.ms <= at_ms)], None, None);
    maintenance::check_replay(
        &causal,
        &tape_view,
        stamp,
        fixing(end),
        [
            (claim_key(&range_claim.claim), range_regions.clone()),
            (
                claim_key(&bin_claim.claim),
                evaluate_claim_regions(&bin_claim).unwrap().unwrap(),
            ),
        ],
    );
    let path = &head.paths[&brti()];
    let branches = regions::compile(
        path,
        &brti(),
        &calibrated.law,
        &range_regions,
        at_ms,
    )
    .unwrap();
    assert_eq!(branches.len(), 3);
    assert_eq!(branches[1].next_sample_ms, at_ms + 1000);
    let paid = &branches[1];
    assert!(paid.contains(&paid.reference));
    assert!(paid.resolution == Resolution::Determined(Q::one()));
    let sum = calibrated
        .law
        .program
        .window()
        .into_iter()
        .filter(|s| *s <= at_ms)
        .fold(Q::zero(), |s, t| s.add(path.value(t).unwrap()));
    let left = calibrated.law.n_window - calibrated.law.n_observed;
    let edge = |k: &Q| {
        calibrated
            .law
            .boundary(k, true)
            .unwrap()
            .mul(&Q::from_u64(calibrated.law.n_window))
            .sub(&sum)
            .over(Sign::Pos, &PosQ::whole(PosMag::from_u64(left).unwrap()))
    };
    // A tie in nearest rounding could settle either way. Neither authorization owns it.
    for cut in range_regions.knots.iter().map(edge) {
        assert!(branches.iter().all(|b| !b.contains(&cut)));
        let tick = intake::forecast::number("0.00000001").unwrap();
        for x in [cut.add(&tick), cut.sub(&tick)] {
            assert_eq!(branches.iter().filter(|b| b.contains(&x)).count(), 1);
        }
    }
    // Price the inactive tails together with every sibling on this recorded path.
    let key = (b"recorded".to_vec(), b"range".to_vec());
    let origin = String::from("venue");
    let mut joint = Joint::default();
    joint.add(
        brti(),
        calibrated.clone(),
        std::slice::from_ref(&origin),
        key.clone(),
        evaluate_claim_regions(&range_claim).unwrap().unwrap(),
        0.0,
    ).unwrap();
    let other = (key.0.clone(), b"threshold".to_vec());
    // The sibling observes the same raw sample without the range's rounding.
    let mut sibling = calibrated.clone();
    sibling.law.program.rounding = None;
    joint.add(
        brti(),
        sibling,
        std::slice::from_ref(&origin),
        other.clone(),
        evaluate_claim_regions(&bin_claim).unwrap().unwrap(),
        0.0,
    ).unwrap();
    let issued = view::Stamp {
        wall_ns: u64::try_from(at_ms).unwrap() * 1_000_000,
        monotonic_ns: 1234,
    };
    let fixings = Fixings::from([((origin.clone(), key.clone()), branches)]);
    let issue = |bound| joint.conditional(&fixings, issued, bound, |_| {});
    assert!(issue(None).is_empty());
    assert!(issue(Some(1_000_000_000)).is_empty());
    let future = issue(Some(123));
    assert_eq!(future.len(), 2);
    check_output_deltas(&future, &fixings);
    for branch in future {
        assert_eq!(
            branch.valid_until_ns,
            issued.monotonic_ns + 1_000_000_000 - 124
        );
        assert_eq!(
            branch.claims.as_slice(),
            [
                (origin.clone(), key.clone()),
                (origin.clone(), other.clone())
            ]
        );
        assert!(branch
            .credal
            .laws
            .iter()
            .any(|law| matches!(law, CredalLaw::World {at, ..} if at.len()==2)));
        assert!(fixings
            .values()
            .flatten()
            .any(|r| r.guard == branch.guards[0] && !r.contains(&r.reference)));
    }
    let mut unrounded = calibrated.law.clone();
    unrounded.program.rounding = None;
    let raw = regions::compile(
        path,
        &brti(),
        &unrounded,
        &range_regions,
        at_ms,
    )
    .unwrap();
    assert!(raw[1].contains(raw[1].guard.low.as_ref().unwrap()));
    assert!(!raw[0].contains(raw[1].guard.low.as_ref().unwrap()));
    assert!(!raw[1].contains(raw[2].guard.low.as_ref().unwrap()));
    assert!(raw[2].contains(raw[2].guard.low.as_ref().unwrap()));
    let range_bounds = region_resolution_bounds(&range_regions, &calibrated, 0.0).expect("bounds");
    let yes_range = range_bounds
        .iter()
        .find(|(r, _)| *r == Resolution::Determined(Q::one()))
        .expect("yes range");
    let (_, left_hi) = calibrated
        .recorded_below(&range_regions.knots[0], true)
        .unwrap();
    let (right_lo, _) = calibrated
        .recorded_below(&range_regions.knots[1], true)
        .unwrap();
    let measured = up(calibrated.measurement());
    let one_sided = Q::one().sub(&left_hi).sub(&measured).max(&Q::zero());
    assert!(yes_bin.1 .0 == one_sided);
    let arbitrary = calibrated.arbitrary_mass();
    assert!(arbitrary.is_positive());
    let independent = right_lo.sub(&left_hi).sub(&measured);
    assert!(yes_range.1 .0 == independent.add(&arbitrary));
    assert!(yes_range.1 .0.compare(&yes_bin.1 .0) != Cmp::Greater);
    assert!(
        q_f64(&yes_range.1 .0) > 0.5 && q_f64(&yes_range.1 .1) <= 1.0,
        "range bucket around spot should have strong lower bound: [{}, {}]",
        q_f64(&yes_range.1 .0),
        q_f64(&yes_range.1 .1)
    );
    // Same measured window through both compiled programs. Only a common draw can
    // satisfy both; drawing separately would manufacture the impossible (0,1) pair.
    let binary = claim_key(&bin_claim.claim);
    let range = claim_key(&range_claim.claim);
    let build = |error| {
        let mut joint = Joint::default();
        for (key, regions) in [(&binary, &bin_regions), (&range, &range_regions)] {
            joint.add(
                brti(),
                calibrated.clone(),
                &["kalshi".into()],
                key.clone(),
                regions.clone(),
                error,
            ).unwrap();
        }
        joint
    };
    let original = build(0.0);
    original.prepare(&Joint::default());
    let joint = build(0.0);
    joint.prepare(&original);
    assert!(original.shares_partition(&joint));
    let revised = build(0.01);
    revised.prepare(&original);
    assert!(!original.shares_partition(&revised));
    let mut laws = Vec::new();
    joint.extend(&mut laws, |reason| panic!("{reason}"));
    let one = Resolution::Determined(Q::one());
    let mut found = false;
    for law in laws {
        let CredalLaw::World { at, lower, upper } = law else {
            panic!("world law")
        };
        assert_eq!(at.len(), 2);
        assert!(at[0].1 == binary && at[1].1 == range);
        assert!(lower.compare(&upper) != Cmp::Greater);
        if at[1].2 == one {
            assert!(at[0].2 == one);
            assert!(lower == yes_range.1 .0);
            found = true;
        }
    }
    assert!(found);
    // A different end time is NOT a common draw, even on the same publisher's series.
    let other = head
        .law(&fixing(end + 1000), &instant(end - 12_000))
        .expect("next window");
    let mut separate = Joint::default();
    separate.add(
        brti(),
        calibrated.clone(),
        &["kalshi".into()],
        binary,
        evaluate_claim_regions(&bin_claim).unwrap().unwrap(),
        0.0,
    ).unwrap();
    separate.add(
        brti(),
        other,
        &["kalshi".into()],
        range,
        evaluate_claim_regions(&range_claim).unwrap().unwrap(),
        0.0,
    ).unwrap();
    let mut laws = Vec::new();
    separate.extend(&mut laws, |reason| panic!("{reason}"));
    assert!(laws.is_empty());

    // Two venues on one fixing: Kalshi's "above g - 0.01" (strict) and PMUS's "at or above g",
    // both on BRTI's 60-second mean rounded to two places, are one event. Their regions cut the
    // raw mean at the same half-step, so every joint world of the common draw resolves them
    // alike, whichever venue states the claim. Adversarial: PMUS's next strike up, g + 0.01, is
    // another event, and some world pays Kalshi's claim and not that one.
    let cent = Q::from_u64(1).over(Sign::Pos, &PosQ::whole(PosMag::from_u64(100).unwrap()));
    let g = spot_here.mul(&Q::from_u64(100)).floored().floor.to_q().mul(&cent);
    let digital = |knot: Q, at: u64| ClaimRegions {
        knots: vec![knot],
        cells: [0, at, 1].iter().map(|&v| vec![Some(Resolution::Determined(Q::from_u64(v)))]).collect(),
        linear: None,
    };
    let kalshi_key = (b"kalshi market".to_vec(), b"KXBTCD-TEST-T.99".to_vec());
    let pmus_key = (b"polymarket-us market".to_vec(), b"cpc-btc-above-hr-test".to_vec());
    let worlds = |pmus_knot: Q| {
        let mut joint = Joint::default();
        joint.add(brti(), calibrated.clone(), &["kalshi".into()], kalshi_key.clone(), digital(g.sub(&cent), 0), 0.0).unwrap();
        joint.add(brti(), calibrated.clone(), &["polymarket-us".into()], pmus_key.clone(), digital(pmus_knot, 1), 0.0).unwrap();
        let mut laws = Vec::new();
        joint.extend(&mut laws, |reason| panic!("{reason}"));
        laws.into_iter().map(|law| {
            let CredalLaw::World { at, .. } = law else { panic!("world law") };
            assert_eq!(at.len(), 2);
            assert!(at[0].0 == "kalshi" && at[0].1 == kalshi_key && at[1].0 == "polymarket-us" && at[1].1 == pmus_key);
            (at[0].2.clone(), at[1].2.clone())
        }).collect::<Vec<_>>()
    };
    let same = worlds(g.clone());
    assert!(!same.is_empty());
    assert!(same.iter().all(|(kalshi, pmus)| kalshi == pmus), "one event across venues");
    assert!(same.iter().any(|(kalshi, _)| *kalshi == one) && same.iter().any(|(kalshi, _)| *kalshi != one));
    let next = worlds(g.add(&cent));
    assert!(next.iter().any(|(kalshi, pmus)| kalshi != pmus), "the next strike is another event");
    // A listing naming an index no publisher states on the tape prices nothing, and says why.
    let mut unstated = fixing(end);
    unstated.series.id = "TONUSD_RTI".into();
    assert!(matches!(
        head.law(&unstated, &instant(end - 12_000)),
        Err("no recorded series under the fixing's publisher and id")
    ));
    check_declared_strike(&mut bin_claim);
}

/// A captured listing and its actual strike declaration. The filing supplies the three
/// award cells, including equality. It does not itself establish a publisher.
fn check_declared_strike(claim: &mut LoweredClaim) {
    use reading::semantic::observed::ReadFixing;
    use view::terms::VenueTermRule;

    let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../../../rows/evidence/fixtures/kalshi/catalog/rest_market_binary_strike.json"
    ))
    .unwrap();
    let payload = &fixture["payload"];
    let market = &payload["markets"][0];
    let mut view = view::Folded::default();
    for (i, event) in intake::declared_codecs()
        .unwrap()
        .decode(
            "kalshi",
            "rest/markets",
            "",
            1,
            &serde_json::to_vec(payload).unwrap(),
        )
        .unwrap()
        .iter()
        .enumerate()
    {
        let seq = u64::try_from(i).unwrap();
        view.apply(
            seq,
            view::Stamp {
                wall_ns: seq,
                monotonic_ns: seq,
            },
            event,
        );
    }
    let listing = view
        .resolved_listing_by_code("kalshi", market["ticker"].as_str().unwrap())
        .unwrap();
    let key = scoped_key(listing.agreement.id());
    let spec = intake::terms::declared_terms()
        .unwrap()
        .iter()
        .find_map(|event| {
            let Event::VenueTermDeclared(term) = event else {
                return None;
            };
            let VenueTermRule::ContractSpec(spec) = &term.rule else {
                return None;
            };
            (term.id == "kalshi.strike_greater_or_equal").then_some(spec)
        })
        .unwrap();
    let mut award = spec.award(&listing).unwrap().unwrap();
    let k = intake::forecast::number(&market["floor_strike"].to_string()).unwrap();
    claim.claim.registry = String::from_utf8(key.0.clone()).unwrap();
    claim.claim.code = String::from_utf8(key.1.clone()).unwrap();
    claim.programs.clear();
    assert!(pricing::bind(&key, Some(&award), &[claim]).is_err());
    let file = rows();
    let read = ReadFixing {
        fixing: fixing(file[2000].ms),
        basis: Some(WallAuthority::VenueEnforced {
            source: market["rules_primary"].as_str().unwrap().into(),
        }),
    };
    claim.observation_term = Some(read);
    let price = pricing::bind(&key, Some(&award), &[claim]).unwrap();
    assert!(price.regions.knots == vec![k.clone()]);
    for (i, value) in [k.sub(&Q::one()), k.clone(), k.add(&Q::one())]
        .iter()
        .enumerate()
    {
        let actual = award.normal.amount(value);
        assert!(price.regions.cells[i] == vec![Some(Resolution::Determined(actual))]);
    }
    assert!(price.regions.cells[1] == vec![Some(Resolution::Determined(Q::one()))]);
    assert!(pricing::bind(&(key.0.clone(), Vec::new()), Some(&award), &[claim]).is_err());
    // The two recorded dates differ. Use the recorded path as a stress of this payoff,
    // never as the Dec 7 outcome.
    let calibrated = fed(&file, None, None)
        .law(price.fixing, &instant(file[2000].ms))
        .unwrap();
    let lower = |r: &ClaimRegions| {
        region_resolution_bounds(r, &calibrated, 0.0)
            .unwrap()
            .into_iter()
            .find(|(r, _)| *r == Resolution::Determined(Q::zero()))
            .unwrap()
            .1
             .0
    };
    assert!(lower(&price.regions).is_positive());
    // Use the recorded award to exercise removal, same-cut revisions,
    // skipped parents and withdrawal of the governing reading.
    let cache = plans::Plans::default();
    let origin = String::from("kalshi");
    let name = (origin.clone(), key.clone());
    let names = std::collections::BTreeSet::from([name.clone()]);
    let empty = std::collections::BTreeSet::new();
    let slots = Default::default();
    let streams = Default::default();
    let declarations = Default::default();
    let menu_delta = Default::default();
    let mut semantic = reading::semantic::publication::Delta::default();
    semantic.changed_claims.insert(claim.claim.clone());
    let change = |menu, semantics, changed| plans::Changes {
        menu: &menu_delta, semantic: &semantic,
        slots: &slots, streams: &streams, declarations: &declarations,
        current: plans::Revision { cut: 7, menu, semantics },
        parent_cut: Some(7),
        parent_semantics: semantics.checked_sub(1),
        names: if changed { &names } else { &empty },
    };
    let input = |award| Some(Ok(plans::Input { exchange: false, origin: &origin, listing: &key, award: Some(award) }));
    let original = cache.update(7, std::slice::from_ref(claim), input(&award), Some(&change(1, 1, true))).unwrap();
    let reused = cache.update(7, &[], std::iter::once_with(|| panic!("unchanged menu scanned")), Some(&change(2, 1, false))).unwrap();
    assert!(std::sync::Arc::ptr_eq(&original.active, &reused.active));
    let withdrawn = cache.update(7, &[], input(&award), Some(&change(2, 2, false))).unwrap();
    assert!(withdrawn.active.is_empty());
    assert_eq!(withdrawn.refusals.values().sum::<u64>(), 1);
    let removed = cache.update(7, &[], None, Some(&change(3, 2, true))).unwrap();
    assert!(removed.active.is_empty() && removed.refusals.is_empty());
    let mut revised = award.clone();
    revised.determination = Some((Q::zero(), Q::one()));
    let jumped = cache.update(7, std::slice::from_ref(claim), input(&revised), Some(&change(5, 2, false))).unwrap();
    assert!(lower(&original.active[&name].regions).is_positive());
    assert!(lower(&jumped.active[&name].regions).is_zero());
    award.determination = Some((Q::zero(), Q::one()));
    let open = pricing::bind(&key, Some(&award), &[claim]).unwrap();
    assert!(lower(&open.regions).is_zero());
}

/// Positive control: inline O(log N) prefix `variance_band` and closed-form `shared_sum_contiguous`
/// match direct brute-force evaluation across real recorded `0436Z` BRTI (including out-of-order
/// inserts and gaps).
#[test]
fn fast_prefix_variance_and_closed_form_shared_sum_match_reference() {
    let rows = rows();
    // Feed in-order with a missing second, plus verify out-of-order rebuild matches identically.
    let gone = rows[1500].ms;
    let head = fed(&rows, Some(gone), None);
    let path = head.paths.get(&brti()).expect("path");
    let mut rev_path = Path::default();
    for row in rows.iter().rev() {
        if row.ms != gone {
            rev_path.note(row.ms, &row.value);
        }
    }
    for &idx in &[200usize, 1505, 2500, rows.len() - 1] {
        let at_ms = rows[idx].ms;
        let fast = path.variance_band(at_ms, 60_000).expect("fast band");
        let rebuilt = rev_path.variance_band(at_ms, 60_000).expect("rebuilt band");
        // Direct O(N) brute-force reference over the same octaves.
        let first = path.first_ms().expect("first");
        let mut lookback = 60_000i64;
        let mut ref_band: Option<(f64, f64)> = None;
        loop {
            let from = at_ms - lookback;
            let mut sum = 0.0;
            let mut cnt = 0u64;
            let mut prev: Option<(i64, f64)> = None;
            for (&t, p) in path.values.range(from..=at_ms) {
                if let Some((pt, pf)) = prev {
                    if t - pt == 1000 && p.f > 0.0 && pf > 0.0 {
                        let r = p.f.ln() - pf.ln();
                        sum += r * r;
                        cnt += 1;
                    }
                }
                prev = Some((t, p.f));
            }
            if cnt > 1 {
                let v = sum / f(cnt);
                ref_band = Some(match ref_band {
                    None => (v, v),
                    Some((lo, hi)) => (lo.min(v), hi.max(v)),
                });
            }
            if from <= first {
                break;
            }
            lookback *= 2;
        }
        let ref_band = ref_band.expect("ref band");
        assert!(
            (fast.0 - ref_band.0).abs() <= 1e-12 * ref_band.0.abs().max(1.0)
                && (fast.1 - ref_band.1).abs() <= 1e-12 * ref_band.1.abs().max(1.0),
            "fast {fast:?} vs ref {ref_band:?} at idx {idx}"
        );
        assert!(
            (rebuilt.0 - ref_band.0).abs() <= 1e-12 * ref_band.0.abs().max(1.0)
                && (rebuilt.1 - ref_band.1).abs() <= 1e-12 * ref_band.1.abs().max(1.0),
            "rebuilt {rebuilt:?} vs ref {ref_band:?} at idx {idx}"
        );
    }
    for start in [1.0, 2.5, 17.0] {
        for m in 1..=60u64 {
            let mut d: Vec<f64> = (0..m).map(|k| start + f(k)).collect();
            let brute = shared_sum(&mut d);
            let closed = shared_sum_contiguous(start, m);
            assert!(
                (brute - closed).abs() <= 1e-9 * brute.abs().max(1.0),
                "start={start} m={m} brute={brute} closed={closed}"
            );
        }
    }
}

#[test]
fn declared_series_identity_survives_opaque_instrument_names() {
    let codecs = intake::declared_codecs().unwrap();
    let mut head = Head::new(&risk());
    let mut folded = view::Folded::default();
    let ms = 1_797_310_898_000_i64;
    let stamp = |seq: u64| view::Stamp {
        wall_ns: u64::try_from(ms).unwrap() * 1_000_000 + seq,
        monotonic_ns: seq,
    };
    // Perturb the declared identifier while preserving the relay schema.
    for (sym, val) in [
        ("Equity.US.AAPL/USD", "240.00"),
        ("Metal.AL3M/USD", "2600.00"),
        ("Metal.XAU/USD", "3720.00"),
    ] {
        let frame = serde_json::json!({
            "type": "pyth_value",
            "msg": { "underlying_ticker": sym, "value_usd": val, "source_ts_ms": ms }
        });
        let events = codecs
            .decode(
                "kalshi",
                "ws/v2",
                "",
                1,
                &serde_json::to_vec(&frame).unwrap(),
            )
            .unwrap();
        for ev in &events {
            head.observe(ev).unwrap();
        }
    }
    // Only one declaration supplies the full series identity.
    let km = serde_json::json!({"markets": [
        {"ticker":"KXAAPLPERP","title":"AAPL","asset_class":"Equities","underlying_ticker":"AAPL","contract_size":"0.02","tick_size":"0.0001","minimum_quantity":"0.01","bid":"4.8000","bid_size_fp":"100","ask":"4.8010","ask_size_fp":"100","status":"active"},
        {"ticker":"KXALUMINUMPERP","title":"Aluminum","asset_class":"Metals","underlying_ticker":"Metal.AL3M/USD","contract_size":"0.001","tick_size":"0.0001","minimum_quantity":"1","bid":"2.6000","bid_size_fp":"100","ask":"2.6020","ask_size_fp":"100","status":"active"}
    ]});
    let km_events = codecs
        .decode(
            "kalshi-margin",
            "rest/margin_markets",
            "",
            1,
            &serde_json::to_vec(&km).unwrap(),
        )
        .unwrap();
    for ev in &km_events {
        folded.apply(4, stamp(4), ev);
    }
    let okx = serde_json::json!({"code":"0","data":[{
        "instType":"SWAP","instId":"XAU-USDT-SWAP","last":"3720.5",
        "askPx":"3721.0","askSz":"10","bidPx":"3720.0","bidSz":"10","ts":ms.to_string()
    }]});
    let okx_events = codecs
        .decode(
            "okx",
            "rest/tickers_swap",
            "",
            1,
            &serde_json::to_vec(&okx).unwrap(),
        )
        .unwrap();
    for ev in &okx_events {
        folded.apply(5, stamp(5), ev);
    }
    // Anchor all three Pyth series at receipt 6.
    for (seq, sym, val) in [
        (6u64, "Equity.US.AAPL/USD", "240.00"),
        (7, "Metal.AL3M/USD", "2600.00"),
        (8, "Metal.XAU/USD", "3720.00"),
    ] {
        let frame = serde_json::json!({
            "type": "pyth_value",
            "msg": { "underlying_ticker": sym, "value_usd": val, "source_ts_ms": ms }
        });
        let events = codecs
            .decode(
                "kalshi",
                "ws/v2",
                "",
                1,
                &serde_json::to_vec(&frame).unwrap(),
            )
            .unwrap();
        head.public
            .record(&folded, &events, seq, stamp(seq), &head.paths, &head.units)
            .unwrap();
    }
    // Only the explicitly linked book may reprice after these moves.
    let km_up = serde_json::json!({"markets": [
        {"ticker":"KXAAPLPERP","title":"AAPL","asset_class":"Equities","underlying_ticker":"AAPL","contract_size":"0.02","tick_size":"0.0001","minimum_quantity":"0.01","bid":"4.9500","bid_size_fp":"100","ask":"4.9510","ask_size_fp":"100","status":"active"},
        {"ticker":"KXALUMINUMPERP","title":"Aluminum","asset_class":"Metals","underlying_ticker":"Metal.AL3M/USD","contract_size":"0.001","tick_size":"0.0001","minimum_quantity":"1","bid":"2.7000","bid_size_fp":"100","ask":"2.7020","ask_size_fp":"100","status":"active"}
    ]});
    for ev in &codecs
        .decode(
            "kalshi-margin",
            "rest/margin_markets",
            "",
            1,
            &serde_json::to_vec(&km_up).unwrap(),
        )
        .unwrap()
    {
        folded.apply(9, stamp(9), ev);
    }
    let okx_up = serde_json::json!({"code":"0","data":[{
        "instType":"SWAP","instId":"XAU-USDT-SWAP","last":"3780.5",
        "askPx":"3781.0","askSz":"10","bidPx":"3780.0","bidSz":"10","ts":(ms + 500).to_string()
    }]});
    for ev in &codecs
        .decode(
            "okx",
            "rest/tickers_swap",
            "",
            1,
            &serde_json::to_vec(&okx_up).unwrap(),
        )
        .unwrap()
    {
        folded.apply(10, stamp(10), ev);
    }
    for (sym, linked) in [
        ("Equity.US.AAPL/USD", false),
        ("Metal.AL3M/USD", true),
        ("Metal.XAU/USD", false),
    ] {
        let mut f_spec = fixing(ms + 60_000);
        f_spec.series.publisher = (b"publisher".to_vec(), b"pyth".to_vec());
        f_spec.series.id = sym.into();
        let s = Series::of_fixing(&f_spec);
        let law = head.law(&f_spec, &instant(ms)).unwrap().law;
        let market = head.public.at(&folded, &head.units);
        let price = market.price(&s, &law, (law.reference, law.reference));
        assert_eq!(price.model.is_some(), linked, "{sym}");
        if let Some(model) = price.model {
            assert!(model.cdf(law.reference).0 < law.band(law.reference).0);
        }
    }
}

#[test]
fn empirical_return_coherence_discovers_cde_futures_and_rejects_distinct_assets() {
    let codecs = intake::declared_codecs().unwrap();
    let mut head = Head::new(&risk());
    let mut folded = view::Folded::default();
    let base_ms = 1_797_310_800_000_i64;
    let stamp = |ms: i64, seq: u64| view::Stamp {
        wall_ns: u64::try_from(ms).unwrap() * 1_000_000,
        monotonic_ns: seq,
    };
    // Declare opaque expiring CDE future (no base_currency_id, matching live rest/products)
    // plus an unrelated ETH-USD spot book and a binary prediction-market claim book.
    let cde_decl = serde_json::json!({"products": [
        {"product_id":"GOL-27JAN27-CDE","product_type":"FUTURE","base_currency_id":"","quote_currency_id":"USD","price_increment":"0.1","base_increment":"1","quote_increment":"0.01","future_product_details":{"contract_size":"1","contract_expiry":"2027-01-27T16:00:00Z"}},
        {"product_id":"FAKE-27JAN27-CDE","product_type":"FUTURE","base_currency_id":"","quote_currency_id":"USD","price_increment":"0.1","base_increment":"1","quote_increment":"0.01","future_product_details":{"contract_size":"1","contract_expiry":"2027-01-27T16:00:00Z"}}
    ]});
    for ev in &codecs
        .decode(
            "coinbase",
            "rest/products",
            "",
            1,
            &serde_json::to_vec(&cde_decl).unwrap(),
        )
        .unwrap()
    {
        folded.apply(1, stamp(base_ms, 1), ev);
    }
    let claim_listing = exact::name::Agreement::of(Scoped::of(b"kalshi market", b"KXGOLD15M-TEST"));
    let claim_ev = Event::ListingDeclared {
        listing: claim_listing.clone(),
        constituting_source: exact::name::Source::of(Scoped::of(b"kalshi", b"KXGOLD15M-TEST")),
        params: vec![exact::schema::Param {
            quantity: exact::name::Quantity::of(Scoped::of(b"term", b"strike type")),
            value: exact::schema::ParamValue::Quantity {
                quantity: exact::name::Quantity::of(Scoped::of(b"kalshi strike type", b"greater")),
            },
        }],
        legs: Vec::new(),
    };
    folded.apply(2, stamp(base_ms, 2), &claim_ev);
    let cde_id = exact::name::Agreement::of(Scoped::of(b"coinbase product", b"GOL-27JAN27-CDE"));
    let fake_id = exact::name::Agreement::of(Scoped::of(b"coinbase product", b"FAKE-27JAN27-CDE"));
    // Counterfactual synchronized return steps: GOL tracks Metal.Index.1OZGOLD/USD 1:1 with +0.25% carry basis;
    // FAKE is an opaque future moving with an unrelated return series (must be rejected/evicted);
    // the binary claim stays in (0, 1).
    let moves: [f64; 12] = [
        0.0, 0.0012, -0.0008, 0.0015, 0.0009, -0.0018, 0.0021, -0.0011, 0.0014, -0.0007, 0.0016,
        -0.0013,
    ];
    let fake_moves: [f64; 12] = [
        0.0, 0.0011, 0.0040, -0.0032, -0.0025, 0.0050, -0.0010, 0.0035, -0.0040, 0.0020, -0.0030,
        0.0045,
    ];
    let mut gold = 3720.0_f64;
    let mut fake = 1400.0_f64;
    let mut seq = 10u64;
    let steps = moves.len() * 4;
    for (k, (&dr, &de)) in moves
        .iter()
        .zip(&fake_moves)
        .cycle()
        .take(steps)
        .enumerate()
    {
        let ms = base_ms + i64::try_from(k).unwrap() * 2_000;
        gold *= dr.exp();
        fake *= de.exp();
        let gol_px = gold * 1.0025;
        for (origin, id, bid, ask) in [
            ("coinbase", &cde_id, gol_px - 0.1, gol_px + 0.1),
            ("coinbase", &fake_id, fake - 0.1, fake + 0.1),
            ("kalshi", &claim_listing, 0.48, 0.52),
        ] {
            seq += 1;
            let b = Event::BookSnapshot {
                origin: origin.to_owned(),
                stream_id: 1,
                listing: id.clone(),
                extent: exact::schema::BookExtent::Top,
                bids: vec![exact::schema::BookLevel {
                    price: intake::forecast::number(&format!("{bid:.4}")).unwrap(),
                    qty: Q::from_u64(10),
                }],
                asks: vec![exact::schema::BookLevel {
                    price: intake::forecast::number(&format!("{ask:.4}")).unwrap(),
                    qty: Q::from_u64(10),
                }],
                sequence: None,
            };
            folded.apply(seq, stamp(ms, seq), &b);
            head.public
                .record(&folded, &[b], seq, stamp(ms, seq), &head.paths, &head.units)
                .unwrap();
        }
        seq += 1;
        let frame = serde_json::json!({
            "type": "pyth_value",
            "msg": { "underlying_ticker": "Metal.Index.1OZGOLD/USD", "value_usd": format!("{gold:.4}"), "source_ts_ms": ms }
        });
        let ticks = codecs
            .decode(
                "kalshi",
                "ws/v2",
                "",
                1,
                &serde_json::to_vec(&frame).unwrap(),
            )
            .unwrap();
        for ev in &ticks {
            head.observe(ev).unwrap();
        }
        head.public
            .record(
                &folded,
                &ticks,
                seq,
                stamp(ms, seq),
                &head.paths,
                &head.units,
            )
            .unwrap();
    }
    let last_ms = base_ms + i64::try_from(steps - 1).unwrap() * 2_000;
    // Now move GOL-27JAN27-CDE sharply UP while ETH moves DOWN -> only GOL should lead Gold!
    seq += 1;
    let gol_jump = gold * 1.0025 * 1.015;
    let b_gol = Event::BookSnapshot {
        origin: "coinbase".into(),
        stream_id: 1,
        listing: cde_id.clone(),
        extent: exact::schema::BookExtent::Top,
        bids: vec![exact::schema::BookLevel {
            price: intake::forecast::number(&format!("{:.4}", gol_jump - 0.1)).unwrap(),
            qty: Q::from_u64(10),
        }],
        asks: vec![exact::schema::BookLevel {
            price: intake::forecast::number(&format!("{:.4}", gol_jump + 0.1)).unwrap(),
            qty: Q::from_u64(10),
        }],
        sequence: None,
    };
    folded.apply(seq, stamp(last_ms + 500, seq), &b_gol);
    let mut f_spec = fixing(last_ms + 60_000);
    f_spec.series.publisher = (b"publisher".to_vec(), b"pyth".to_vec());
    f_spec.series.id = "Metal.Index.1OZGOLD/USD".into();
    let s = Series::of_fixing(&f_spec);
    let law = head.law(&f_spec, &instant(last_ms)).unwrap().law;
    let price =
        head.public
            .at(&folded, &head.units)
            .price(&s, &law, (law.reference, law.reference));
    head.public.check_commitment();
    let retained = head.snapshot();
    let mut revised = head.public.clone();
    revised.retire(&mut drivers::Anchors::default(),"coinbase",Some(&cde_id));
    revised.check_commitment();
    assert_ne!(revised.digest(),retained.public.digest());
    revised.reset_basis();
    revised.check_commitment();
    assert_eq!(retained.digest(),head.digest());
    assert!(price.engines.contains("coinbase empirical lead"));
    assert_eq!(price.guards.len(), 1);
    assert!(matches!(
        &price.guards[0].source,
        view::GuardSource::Book { listing, .. } if listing == &cde_id
    ));
    assert!(price.model.unwrap().cdf(law.reference).0 < law.band(law.reference).0);
    let correction = Event::StreamTick {
        party: Party::of(Scoped::of(&s.publisher.0, &s.publisher.1)),
        quantity: Quantity::of(Scoped::of(&s.publisher.1, &s.id)),
        stream_label: f_spec.series.id.clone(),
        valid_at: Some(instant(last_ms)),
        unit: head.units[&s].clone(),
        value: Q::one(),
    };
    head.observe(&correction).unwrap();
    seq += 1;
    head.public.record(&folded, &[correction], seq, stamp(last_ms + 501, seq), &head.paths, &head.units).unwrap();
    head.public.check_commitment();
    assert!(!head.public.at(&folded, &head.units).lead_inputs(&s)
        .contains(&(String::from("coinbase"), scoped_key(cde_id.id()))));
}

#[test]
fn empirical_calibration_narrows_when_calibrated_and_widens_on_breach() {
    let file = rows();
    let mut head = fed(&file, None, None);
    let last = file.last().unwrap().ms;
    // Short-horizon (15m) contract: deadband floor must be sharp (< 3c, not 13c!).
    let cal_15m = head.law(&fixing(last + 900_000), &instant(last)).unwrap();
    let floor_15m = q_f64(&cal_15m.arbitrary_mass()) + cal_15m.measurement();
    assert!(
        floor_15m < 0.025,
        "15m total prior floor too wide: {floor_15m}"
    );
    // Perfect calibration at n=100 must narrow vs n=0 (never inflate to 43c!).
    let s0 = Stratum::new(0, 3, 0);
    let (lo0, hi0) = s0.calibrated(0.45, 0.55, 900.0, 0.001);
    let mut s100 = Stratum::new(0, 3, 0);
    s100.trials = 100;
    for (j, &p) in levels().iter().enumerate() {
        let h = u64::try_from((0..100u64).take_while(|&k| f(k) < p * 100.0).count()).unwrap();
        s100.upper_hits[j] = h;
        s100.lower_hits[j] = h;
    }
    let (lo100, hi100) = s100.calibrated(0.45, 0.55, 900.0, 0.001);
    assert!(
        (hi100 - lo100) < (hi0 - lo0),
        "calibrated trials must narrow band: n0={} vs n100={}",
        hi0 - lo0,
        hi100 - lo100
    );
    // Adversarial control: empirical breach (realized upper_hits = 75% when model claims hi = 55%)
    // must immediately widen the calibrated upper bound above 0.70!
    let mut breached = Stratum::new(0, 3, 0);
    breached.trials = 100;
    for j in 0..levels().len() {
        breached.upper_hits[j] = 75;
        breached.lower_hits[j] = 25;
    }
    let (b_lo, b_hi) = breached.calibrated(0.45, 0.55, 900.0, 0.001);
    assert!(
        b_hi > 0.70 && b_lo < 0.30,
        "empirical breach did not widen band: [{b_lo}, {b_hi}]"
    );
}

#[test]
fn non_linear_options_and_cross_numeraire_pairs_excluded_and_precision_weights_leads() {
    let codecs = intake::declared_codecs().unwrap();
    let mut head = Head::new(&risk());
    declare_brti_alias(&mut head);
    let mut folded = view::Folded::default();
    let ms = 1_797_310_800_000_i64;
    let stamp = |seq: u64| view::Stamp {
        wall_ns: u64::try_from(ms).unwrap() * 1_000_000 + seq * 1_000,
        monotonic_ns: seq,
    };
    // 1. Declare Deribit option (must be EXCLUDED from linear lead), Deribit BTC-PERPETUAL
    //    (linear future, ADMITTED), Coinbase BTC-EUR (non-parity quote, REJECTED), and
    //    Coinbase BTC-USD (tight 2 bp book, ADMITTED and dominates a wide 300 bp perp).
    let deribit = serde_json::json!({"jsonrpc":"2.0","id":1,"result":[
        {"state":"open","price_index":"btc_usd","kind":"option","instrument_name":"BTC-15DEC26-46500-C",
         "expiration_timestamp":1797321600000_u64,"strike":46500,"option_type":"call",
         "base_currency":"BTC","counter_currency":"USD","quote_currency":"BTC","contract_size":1,
         "min_trade_amount":0.1,"tick_size":0.0001,"settlement_currency":"BTC"},
        {"state":"open","price_index":"btc_usd","kind":"future","instrument_name":"BTC-PERPETUAL",
         "expiration_timestamp":32503708800000_u64,"base_currency":"BTC","counter_currency":"USD",
         "quote_currency":"USD","contract_size":10,"min_trade_amount":10,"tick_size":0.5,
         "settlement_currency":"BTC"}
    ]});
    let coinbase = serde_json::json!({"products":[
        {"product_id":"BTC-USD","product_type":"SPOT","base_currency_id":"BTC","quote_currency_id":"USD","price_increment":"0.01","base_increment":"0.00000001","quote_increment":"0.01"},
        {"product_id":"BTC-EUR","product_type":"SPOT","base_currency_id":"BTC","quote_currency_id":"EUR","price_increment":"0.01","base_increment":"0.00000001","quote_increment":"0.01"}
    ]});
    let mut seq = 1u64;
    for (origin, chan, body) in [
        ("deribit", "rest/instruments_btc", &deribit),
        ("coinbase", "rest/products", &coinbase),
    ] {
        let evs = codecs
            .decode(origin, chan, "", 1, &serde_json::to_vec(body).unwrap())
            .unwrap();
        for ev in &evs {
            folded.apply(seq, stamp(seq), ev);
        }
        head.public
            .record(&folded, &evs, seq, stamp(seq), &head.paths, &head.units)
            .unwrap();
        seq += 1;
    }
    let opt_id =
        exact::name::Agreement::of(Scoped::of(b"deribit instrument", b"BTC-15DEC26-46500-C"));
    let perp_id = exact::name::Agreement::of(Scoped::of(b"deribit instrument", b"BTC-PERPETUAL"));
    let usd_id = exact::name::Agreement::of(Scoped::of(b"coinbase product", b"BTC-USD"));
    let eur_id = exact::name::Agreement::of(Scoped::of(b"coinbase product", b"BTC-EUR"));
    let push_book = |folded: &mut view::Folded,
                     head: &mut Head,
                     seq: &mut u64,
                     origin: &str,
                     id: &exact::name::Agreement,
                     bid: &str,
                     ask: &str| {
        *seq += 1;
        let b = Event::BookSnapshot {
            origin: origin.to_owned(),
            stream_id: 1,
            listing: id.clone(),
            extent: exact::schema::BookExtent::Top,
            bids: vec![exact::schema::BookLevel {
                price: intake::forecast::number(bid).unwrap(),
                qty: Q::from_u64(5),
            }],
            asks: vec![exact::schema::BookLevel {
                price: intake::forecast::number(ask).unwrap(),
                qty: Q::from_u64(5),
            }],
            sequence: None,
        };
        folded.apply(*seq, stamp(*seq), &b);
        head.public
            .record(folded, &[b], *seq, stamp(*seq), &head.paths, &head.units)
            .unwrap();
    };
    // Anchor at BRTI = 45000. Option trades at 0.025 BTC (must never enter lead);
    // BTC-EUR trades at 41000 EUR (outside [0.95, 1.05] parity, must never enter lead);
    // BTC-PERPETUAL trades with wide 300 bp spread; BTC-USD trades tight at 2 bp spread.
    push_book(
        &mut folded,
        &mut head,
        &mut seq,
        "deribit",
        &opt_id,
        "0.024",
        "0.026",
    );
    push_book(
        &mut folded,
        &mut head,
        &mut seq,
        "deribit",
        &perp_id,
        "44325",
        "45675",
    );
    push_book(
        &mut folded,
        &mut head,
        &mut seq,
        "coinbase",
        &eur_id,
        "40990",
        "41010",
    );
    push_book(
        &mut folded,
        &mut head,
        &mut seq,
        "coinbase",
        &usd_id,
        "44995",
        "45005",
    );
    seq += 1;
    let tick = spot(ms, &Q::from_u64(45_000));
    head.observe(&tick).unwrap();
    head.public
        .record(&folded, &[tick], seq, stamp(seq), &head.paths, &head.units)
        .unwrap();
    // Move all books after anchor: option jumps 2x, BTC-EUR jumps 10%, wide perp jumps 2%, tight USD stays near 45050.
    push_book(
        &mut folded,
        &mut head,
        &mut seq,
        "deribit",
        &opt_id,
        "0.050",
        "0.052",
    );
    push_book(
        &mut folded,
        &mut head,
        &mut seq,
        "coinbase",
        &eur_id,
        "45000",
        "45020",
    );
    push_book(
        &mut folded,
        &mut head,
        &mut seq,
        "deribit",
        &perp_id,
        "45200",
        "46600",
    );
    push_book(
        &mut folded,
        &mut head,
        &mut seq,
        "coinbase",
        &usd_id,
        "45045",
        "45055",
    );
    let law = head.law(&fixing(ms + 60_000), &instant(ms)).unwrap().law;
    let price = head
        .public
        .at(&folded, &head.units)
        .price(&brti(), &law, (45_000.0, 45_000.0));
    // Tight BTC-USD must be included; option, BTC-EUR, and 300 bp wide perp must all be excluded from guards!
    head.public.check_commitment();
    assert!(price.engines.contains("coinbase lead"));
    assert!(!price.engines.contains("deribit lead"));
    assert_eq!(price.guards.len(), 1);
    assert!(matches!(
        &price.guards[0].source,
        view::GuardSource::Book { listing, .. } if listing == &usd_id
    ));
}

#[test]
fn decision_snapshots_share_only_causally_equal_law_nodes() {
    use std::sync::Arc;
    let tape = rows();
    let at = tape[1100].ms;
    let horizon = fixing(at + 2000);
    let strike = &tape[1100].value;
    let mut writer = fed(&tape[..=1100], None, None);
    let mut frozen = writer.snapshot();
    let initial = frozen.law(&horizon, &instant(at + 1)).unwrap();
    assert!(initial.stratum.trials > 512);
    let bounds = initial.below(strike, true).unwrap();
    let again = writer.snapshot().law(&horizon, &instant(at + 999)).unwrap();
    assert!(Arc::ptr_eq(&initial.node, &again.node));
    assert!(bounds == again.below(strike, true).unwrap());
    assert!(initial.law.history_seconds < again.law.history_seconds);
    let expired = frozen.law(&horizon, &instant(at + 1000)).unwrap();
    assert!(!Arc::ptr_eq(&initial.node, &expired.node));
    writer.observe(&spot(at + 800, &tape[1099].value)).unwrap();
    let revised = writer.law(&horizon, &instant(at + 999)).unwrap();
    assert_eq!(revised.law.reference_ms, at + 800);
    assert_eq!(frozen.law(&horizon, &instant(at + 999)).unwrap().law.reference_ms, at);
    let next = &tape[1101];
    writer.observe(&spot(next.ms, &next.value)).unwrap();
    let open = fixing(next.ms + 2000);
    for t in [next.ms, at - 1000, at + 800, next.ms + 1] {
        let incremental = writer.snapshot().law(&open, &instant(t)).unwrap();
        let mut cold = writer.snapshot();
        cold.paths.get_mut(&brti()).unwrap().graph = graph::Graph::default();
        let rebuilt = cold.law(&open, &instant(t)).unwrap();
        assert_eq!(incremental.stratum.trials, rebuilt.stratum.trials);
        assert_eq!(incremental.stratum.upper_hits, rebuilt.stratum.upper_hits);
        assert_eq!(incremental.stratum.lower_hits, rebuilt.stratum.lower_hits);
        for strict in [false, true] {
            assert!(incremental.below(strike, strict).unwrap() == rebuilt.below(strike, strict).unwrap());
        }
    }
    writer.observe(&spot(at, &Q::one())).unwrap();
    assert!(writer.law(&open, &instant(next.ms)).is_err());
    assert!(frozen.law(&horizon, &instant(at)).is_ok());
}

/// Replay the actual BRTI branch rows through successive publications.
fn check_output_deltas(branches: &[ConditionalLaw], fixings: &Fixings) {
    let mut publisher = delta::Publisher::default();
    let mut publish = |reset, rows:&[CredalLaw], branches:&[ConditionalLaw], guards:&BTreeMap<_,_>, cells:&Fixings| {
        let mut updates = BTreeMap::new();
        updates.insert(SegmentId::Marginal(branches.first().map(|b| b.claims[0].clone()).or_else(|| cells.keys().next().cloned()).unwrap()),
            Some(delta::Block { laws: rows.to_vec(), guards:guards.clone(),regions:cells.clone(),..Default::default() }));
        updates.insert(SegmentId::Triggers(brti()), Some(delta::Block {branches:branches.to_vec(),..Default::default()}));
        if reset { publisher.reset(); }
        let forecast = publisher.publish(updates,reset,BTreeMap::new(),(None,None)).unwrap();
        assert_eq!(forecast.conditional.len(),branches.len());
        assert_eq!(forecast.delta.law_count(), rows.len());
        let ordered = forecast.delta.segments().values().flat_map(|segment| segment.iter());
        assert!(ordered.zip(rows).all(|(left,right)| delta::same_world(left,right)));
        use crate::outcome::{fills::FillLaws, joint::LawBook};
        let fills = FillLaws::default();
        let prefix = &rows[..rows.len().min(1)];
        let active = &rows[rows.len() - prefix.len()..];
        let indexed = LawBook::with_forecast(prefix, &forecast.delta, &fills, active);
        let dense = LawBook::new(prefix.iter().chain(rows), active);
        let compare = |left: &LawBook<'_>, right: &LawBook<'_>| {
            assert_eq!(left.settlement().count(), right.settlement().count());
            assert!(left.settlement().zip(right.settlement())
                .all(|(a, b)| delta::same_world(a, b)));
        };
        compare(&indexed, &dense);
        assert_eq!(indexed.settlement().count(), prefix.len() + rows.len() + active.len());
        for branch in branches {
            let replacement = indexed.replace(branch).unwrap();
            compare(&replacement, &dense.replace(branch).unwrap());
            let retained = prefix.iter().chain(rows).filter(|law| {
                let CredalLaw::World { at, .. } = law else { panic!() };
                !at.iter().any(|(o, k, _)| branch.claims.contains(&(o.clone(), k.clone())))
            }).count();
            assert_eq!(replacement.settlement().count(), retained + branch.credal.laws.len());
        }
        forecast.delta
    };
    let mut laws = branches[0].credal.laws.clone();
    let claim = branches[0].claims[0].clone();
    let sibling = branches[0].claims[1].clone();
    let guards = BTreeMap::from([(claim.clone(), branches[0].guards.to_vec())]);
    let first = publish(true, &laws, branches, &guards, fixings);
    assert!(first.parent.is_none() && &first.changed == first.incidence());
    let same = publish(false, &laws, branches, &guards, fixings);
    assert_eq!(same.parent, Some(first.revision));
    assert!(same.changed.is_empty() && same.withdrawn.is_empty());
    let mut different = branches.to_vec();
    different[0].valid_until_ns -= 1;
    let renewed = publish(false, &laws, &different, &guards, fixings);
    assert_eq!(renewed.changed.len(), 2);
    let empty = BTreeMap::new();
    let cleared = publish(false, &laws, &different, &empty, fixings);
    assert_eq!(cleared.changed.len(), 1);
    assert!(cleared.changed[&claim].dependencies_changed);
    assert!(!cleared.changed[&claim].regions_changed);
    let joint = laws.iter().find(|law| matches!(law, CredalLaw::World {at, ..} if at.len() == 2)).unwrap().clone();
    laws.insert(0, joint);
    let shifted = publish(false, &laws, &different, &empty, fixings);
    assert!(shifted.changed[&claim].laws[&SegmentId::Marginal(claim.clone())].contains(&0));
    assert!(shifted.changed[&sibling].laws[&SegmentId::Marginal(claim.clone())].contains(&0));
    let CredalLaw::World { lower, upper, .. } = &mut laws[0] else { panic!() };
    *lower = Q::zero();
    *upper = Q::one();
    let repriced = publish(false, &laws, &different, &empty, fixings);
    assert_eq!(repriced.changed.len(), 2);
    let reduced = publish(false, &[], &[], &empty, fixings);
    assert!(reduced.withdrawn.contains(&sibling));
    assert!(reduced.changed[&claim].laws.is_empty());
    assert!(reduced.changed[&claim].conditional.is_empty());
    let missed = publish(true, &laws, branches, &guards, fixings);
    assert!(missed.parent.is_none() && &missed.changed == missed.incidence());
    let replay = publish(true, &laws, branches, &guards, fixings);
    assert!(replay.parent.is_none() && replay.incidence() == missed.incidence());
}

/// The reciprocal of a published rolling average adds no information
/// to that same average. Use the recorded next average to score both.
#[test]
fn recorded_averages_reject_redundant_inverse_quote() {
    check_response(false);
}

/// Delaying a copy of the recorded publisher by one receipt interval
/// creates a known lead without reading beyond the control's source cut.
#[test]
fn inverse_signal_scores_only_later_publications_and_withdraws() {
    check_response(true);
}

fn samples(end_ms: i64, seconds: u64) -> Fixing {
    let mut target = fixing(end_ms);
    target.operators[0].params.insert(
        (b"parameter".to_vec(), b"seconds".to_vec()),
        whole_number(seconds),
    );
    target
}

fn check_response(delayed: bool) {
    let file = rows();
    let mut head = Head::new(&risk());
    let mut late = Head::new(&risk());
    let mut view = view::Folded::default();
    let id = exact::name::Agreement::of(Scoped::of(b"response control", b"reciprocal"));
    // A composite book can lead a fixing without a declared linear basis.
    for observer in [&mut head, &mut late] {
        observer.public.declare_listing(&id, &[], true);
    }
    let mut seq = 0;
    let mut issued = 0;
    let mut frozen: Option<(f64, f64, f64)> = None;
    let mut baseline = 0.0;
    let mut loss = 0.0;
    let mut current = None;
    let mut scored = 0;
    let mut later = 0;
    for pair in file.windows(2) {
        let row = &pair[1];
        if row.ticks != 60 {
            continue;
        }
        let (input, value) = if delayed {
            (&row.value, &pair[0].value)
        } else {
            let mean = row.average.as_ref().unwrap();
            (mean, mean)
        };
        let Q::Of { size, .. } = input else {
            panic!("positive observed average")
        };
        let quote = exact::schema::BookLevel {
            price: Q::one().over(Sign::Pos, size),
            qty: Q::one(),
        };
        let book = Event::BookSnapshot {
            origin: "control".to_owned(),
            stream_id: 1,
            listing: id.clone(),
            extent: exact::schema::BookExtent::Top,
            bids: vec![quote.clone()],
            asks: vec![quote],
            sequence: None,
        };
        let wall_ns = u64::try_from(row.ms).unwrap() * 1_000_000;
        seq += 1;
        let receipt = view::Stamp {
            wall_ns,
            monotonic_ns: seq,
        };
        view.apply(seq, receipt, &book);
        for observer in [&mut head, &mut late] {
            observer
                .public
                .record(
                    &view,
                    std::slice::from_ref(&book),
                    seq,
                    receipt,
                    &observer.paths,
                    &observer.units,
                )
                .unwrap();
        }
        if let Some((reference, lower, upper)) = frozen.take() {
            scored += 1;
            let realized = q_f64(value);
            let center = (lower + upper) * 0.5;
            baseline += (realized - reference) * (realized - reference);
            loss += (realized - center) * (realized - center);
        }
        let tick = spot(row.ms, value);
        seq += 1;
        let stamp = view::Stamp {
            wall_ns,
            monotonic_ns: seq,
        };
        view.apply(seq, stamp, &tick);
        for (observer, delay) in [(&mut head, 0), (&mut late, 1_000_000_000)] {
            observer.observe(&tick).unwrap();
            observer
                .public
                .record(
                    &view,
                    std::slice::from_ref(&tick),
                    seq,
                    view::Stamp {
                        wall_ns: wall_ns + delay,
                        ..stamp
                    },
                    &observer.paths,
                    &observer.units,
                )
                .unwrap();
        }
        let law = head
            .law(&samples(row.ms + 2_000, 1), &instant(row.ms))
            .unwrap()
            .law;
        if !delayed {
            let block = head.law(&samples(row.ms + 5000, 2), &instant(row.ms)).unwrap();
            let market = head.public.at(&view, &head.units);
            if market.response_bounds(&brti(), &block.law).is_some() {
                let partial = head.law(&samples(row.ms + 5000, 1), &instant(row.ms)).unwrap();
                assert!(head.public.at(&view, &head.units).response_bounds(&brti(), &partial.law).is_none());
                later += 1;
            }
        }
        let market = head.public.at(&view, &head.units);
        let late_market = late.public.at(&view, &late.units);
        assert!(late_market.response_bounds(&brti(), &law).is_none());
        let price = market.price(&brti(), &law, (law.reference, law.reference));
        if !delayed {
            assert!(!price.engines.contains("control prospective response"));
        }
        if (delayed && price.engines.contains("control prospective response"))
            || (!delayed && price.engines.contains("publisher response"))
        {
            assert!(price.model.is_some());
            assert_eq!(price.guards.len(), usize::from(delayed));
            assert_eq!(
                price.engines.contains("control prospective response"),
                delayed
            );
            let (lo, hi) = market.response_bounds(&brti(), &law).unwrap();
            frozen = Some((law.reference, lo, hi));
            issued += 1;
            if current.is_none() {
                current = Some((head.snapshot(), view.clone(), law));
            }
        }
    }
    assert!(issued > 0 && loss < baseline);
    if !delayed {
        assert!(later > 0);
        eprintln!("whole third-to-fourth second block forecasts {later}");
    }
    eprintln!("response control delayed={delayed}: {issued} forecasts, {scored} scores, squared loss {loss}, persistence {baseline}");
    let (mut head, view, law) = current.unwrap();
    head.public.check_commitment();
    let at = law.reference_ms;
    let mut priced = head.law(&samples(at + 2_000, 1), &instant(at)).unwrap();
    let strike = head.paths[&brti()].value(at).unwrap();
    let unconditioned = priced.below(strike, true).unwrap();
    head.public
        .at(&view, &head.units)
        .condition(&brti(), &mut priced, std::slice::from_ref(strike))
        .unwrap();
    assert!(!priced.market.is_empty());
    assert!(priced.below(strike, true).unwrap() != unconditioned);

    let projected = head.pricing_snapshot();
    assert_eq!(projected.digest(), head.digest());
    assert!(projected.write_checkpoint(std::io::sink()).is_err());
    let bounds = |state: &Head| {
        state
            .public
            .at(&view, &state.units)
            .response_bounds(&brti(), &law)
    };
    assert_eq!(bounds(&projected), bounds(&head));

    // At the first promoted forecast there are unresolved longer trials.
    // Resolve them after attachment and compare *all* subsequent state,
    // including dormant scores that the visible prediction digest omits.
    let bytes = |state: &Head| {
        let mut data = Vec::new();
        state.write_checkpoint(&mut data).unwrap();
        data
    };
    let mut initial = bytes(&head);
    let mut resumed = Head::read_checkpoint(initial.as_slice()).unwrap();
    assert_eq!(bounds(&resumed), bounds(&head));
    assert_eq!(bytes(&resumed), initial);
    assert!(Head::read_checkpoint(&initial[..initial.len() - 1]).is_err());
    initial[0] ^= 1;
    assert!(Head::read_checkpoint(initial.as_slice()).is_err());
    let mut uninterrupted = head.snapshot();
    let mut successor_view = view.clone();
    let mut next = seq;
    for row in file.iter().filter(|row| row.ms > at).take(16) {
        next += 1;
        let successor = spot(row.ms, &row.value);
        let receipt = view::Stamp {
            wall_ns: u64::try_from(row.ms).unwrap() * 1_000_000,
            monotonic_ns: next,
        };
        successor_view.apply(next, receipt, &successor);
        for state in [&mut resumed, &mut uninterrupted] {
            state.observe(&successor).unwrap();
            state
                .public
                .record(
                    &successor_view,
                    std::slice::from_ref(&successor),
                    next,
                    receipt,
                    &state.paths,
                    &state.units,
                )
                .unwrap();
        }
        assert_eq!(resumed.digest(), uninterrupted.digest());
    }
    assert!(next > seq);
    assert_eq!(bytes(&resumed), bytes(&uninterrupted));

    initial[0] ^= 1;
    let mut corrected = Head::read_checkpoint(initial.as_slice()).unwrap();
    let correction = spot(at, &strike.add(&Q::one()));
    corrected.observe(&correction).unwrap();
    corrected
        .public
        .record(
            &view,
            &[correction],
            seq + 1,
            view::Stamp {
                wall_ns: u64::try_from(at).unwrap() * 1_000_000 + 1,
                monotonic_ns: seq + 1,
            },
            &corrected.paths,
            &corrected.units,
        )
        .unwrap();
    corrected.public.check_commitment();
    assert!(corrected
        .public
        .at(&view, &corrected.units)
        .response_bounds(&brti(), &law)
        .is_none());
    assert!(head
        .public
        .at(&view, &head.units)
        .response_bounds(&brti(), &law)
        .is_some());
    if !delayed {
        head.public.reset_basis();
        head.public.check_commitment();
        assert!(head
            .public
            .at(&view, &head.units)
            .response_bounds(&brti(), &law)
            .is_none());
        return;
    }
    let before = head.digest();
    head.public
        .retire(&mut drivers::Anchors::default(), "control", Some(&id));
    head.public.check_commitment();
    assert_ne!(head.digest(), before);
    let market = head.public.at(&view, &head.units);
    assert!(!market
        .lead_inputs(&brti())
        .contains(&(String::from("control"), scoped_key(id.id()))));
    assert!(!market
        .price(&brti(), &law, (law.reference, law.reference))
        .engines
        .contains("control prospective response"));
}

#[test]
fn independent_publisher_lead_is_guarded_window_specific_and_revocable() {
    let mut head = Head::new(&risk());
    let mut view = view::Folded::default();
    let mut seq = 0;
    let input = |ms, value: &Q| Event::StreamTick {
        party: Party::of(Scoped::of(b"publisher", b"control")),
        quantity: Quantity::of(Scoped::of(b"control", b"opaque")),
        stream_label: "opaque".to_owned(),
        value: value.clone(),
        unit: usd(),
        valid_at: Some(instant(ms)),
    };
    let mut feed = |head: &mut Head, view: &mut view::Folded, event: Event, wall_ns| {
        seq += 1;
        let stamp = view::Stamp {
            wall_ns,
            monotonic_ns: seq,
        };
        view.apply(seq, stamp, &event);
        head.observe(&event).unwrap();
        head.public
            .record(view, &[event], seq, stamp, &head.paths, &head.units)
            .unwrap();
    };
    // Controlled delay of one recorded sample. The second publisher
    // arrives after this target, before its next fixing observation.
    for pair in rows().windows(2) {
        let row = &pair[1];
        let at = row.ms;
        let wall = u64::try_from(at).unwrap() * 1_000_000;
        feed(&mut head, &mut view, spot(at, &pair[0].value), wall);
        feed(&mut head, &mut view, input(at, &row.value), wall + 1);
        let mut next = head.law(&samples(at + 2000, 1), &instant(at)).unwrap();
        let far = head.law(&samples(at + 1_025_000, 1), &instant(at)).unwrap();
        let market = head.public.at(&view, &head.units);
        let price = market.price(&brti(), &next.law, (next.law.reference, next.law.reference));
        if !price.engines.contains("publisher lead") {
            continue;
        }
        assert!(price.guards.iter().any(|guard| matches!(&guard.source,
            view::GuardSource::Stream{party,..} if party.id().code()==b"control")
            && guard.low.as_ref() == Some(&row.value)
            && guard.low == guard.high));
        assert!(!market
            .price(&brti(), &far.law, (far.law.reference, far.law.reference))
            .engines
            .contains("publisher lead"));
        let strike = &pair[0].value;
        let before = next.below(strike, true).unwrap();
        market
            .condition(&brti(), &mut next, std::slice::from_ref(strike))
            .unwrap();
        assert!(before != next.below(strike, true).unwrap());
        head.public.check_commitment();
        feed(
            &mut head,
            &mut view,
            input(at, &row.value.add(&Q::one())),
            wall + 2,
        );
        head.public.check_commitment();
        assert!(!head
            .public
            .at(&view, &head.units)
            .price(&brti(), &next.law, (next.law.reference, next.law.reference))
            .engines
            .contains("publisher lead"));
        return;
    }
    panic!("the controlled lead never reached pricing")
}

#[test]
fn index_pricing_tracks_the_issued_pdf_even_with_an_unchanged_quote() -> Result<(), String> {
    use exact::name::Source;
    use reading::outcome::Compiler;
    use view::{Event, RetainedSourceDocument};

    let mut view = view::Folded::default();
    let apply = |view: &mut view::Folded, event: &Event| {
        let cut = view.cut_u64();
        let stamp = view::Stamp { monotonic_ns: cut, wall_ns: 1_797_134_400_000_000_000 };
        view.apply(cut, stamp, event);
    };
    let codecs = intake::declared_codecs().unwrap();
    let dir = intake::terms::locate_sources_dir().unwrap();
    for frame in intake::provenance::load_scoped_bundle(&dir, |_| false).unwrap().frames {
        if frame.origin == "polymarket-us" || frame.origin == intake::provenance::DOCUMENT_ORIGIN {
            for event in codecs.decode(&frame.origin, &frame.channel, "", 1, &frame.payload).unwrap() {
                apply(&mut view, &event);
            }
        }
    }
    let fixture: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../../rows/evidence/fixtures/polymarket-us/catalog/equity_windows.json"
    )).unwrap();
    let payload = serde_json::to_vec(&fixture["payload"]).unwrap();
    for event in codecs.decode("polymarket-us", "rest/markets", "", 1, &payload).unwrap() {
        apply(&mut view, &event);
    }
    let market = &fixture["payload"]["markets"][0];
    let url = market["contractTermsUrl"].as_str().unwrap();
    let slug = market["slug"].as_str().unwrap();
    let source = Source::of(Scoped::of(b"url", url.as_bytes()));
    let issued = RetainedSourceDocument::from_bytes(source.clone(), include_bytes!(
        "../../../../../rows/evidence/sources/e64e28d630bcfa0a87b766ed275ade18b6542f16f77b48814690d590340f64d6.pdf"
    ).to_vec());
    let other = RetainedSourceDocument::from_bytes(source, include_bytes!(
        "../../../../../rows/evidence/sources/710608ce3ce35b339267bb4a666066744c7635f99322f12cb74dff82984f2236.pdf"
    ).to_vec());
    let mut restored = issued.clone().into_event();
    let Event::SourceServed { supersedes, .. } = &mut restored else { unreachable!() };
    *supersedes = Some(other.version().digest.clone());
    let mut compiler = Compiler::default();
    for (event, eligible) in [(issued.into_event(), true), (other.into_event(), false), (restored, true)] {
        apply(&mut view, &event);
        let listing = view.resolved_listing_by_code("polymarket-us", slug).unwrap();
        let key = view::scoped_key(listing.agreement.id());
        let law = compiler.compile(&view, &listing)?;
        let price = pricing::bind(&key, law.measurement(), &[]);
        if !eligible {
            assert!(price.is_err());
            continue;
        }
        let price = price.unwrap();
        assert_eq!(price.fixing.series.id, "US30/USD-Streams-RegularHoursEquityPrice");
        let instant = view::terms::utc_from_wall_ns(1_797_368_400_000_000_000);
        assert!(price.fixing.operators[0].params.values().any(|p| matches!(
            p, ParamValue::Instant { value } if value.ticks_ns() == instant.ticks_ns()
        )));
        assert!(price.regions.knots == [intake::forecast::number("48511.96").unwrap()]);
        for (cell, normal) in price.regions.cells.iter().zip([Q::zero(), Q::one(), Q::one()]) {
            assert!(*cell == [Some(Resolution::Determined(normal)), None]);
        }
    }
    Ok(())
}

#[test]
fn rounding_modes_and_one_touch_inside_windows_bind_exact_ties_and_exclude_pre_window_ticks() {
    use crate::outcome::credal::source_risk;
    use exact::amount::NearestRule;
    use view::terms::{FixingRounding, Operator, PublishedSeries};

    let q = |s: &str| intake::forecast::number(s).unwrap();
    let p = |code: &[u8]| (b"parameter".to_vec(), code.to_vec());
    let name = |code: &[u8]| ParamValue::Quantity {
        quantity: exact::name::Quantity::of(exact::name::Scoped::of(b"observation value", code)),
    };
    let whole_number = |n: u64| ParamValue::Scalar { value: Q::from_u64(n) };
    let cent = Q::from_u64(1).over(Sign::Pos, &PosQ::whole(PosMag::from_u64(100).unwrap()));
    let pub_brti = || PublishedSeries {
        publisher: brti().publisher,
        id: String::from_utf8(brti().id).unwrap(),
    };

    // 1. Exact half-step tie behavior across Nearest, HalfUp, and HalfEven.
    let end = 1_797_436_800_000i64;
    let exact_tie_val = q("42799.995");
    let mut head = Head::new(&source_risk(1));
    for i in 0..60i64 {
        let ms = end - 60_000 + i * 1_000;
        let ev = spot(ms, &exact_tie_val);
        head.observe(&ev).unwrap();
    }
    let fixing_mode = |mode: &[u8], places: u64| Fixing {
        series: pub_brti(),
        operators: vec![
            Operator {
                op: (b"operator".to_vec(), b"trailing_mean".to_vec()),
                params: [
                    (p(b"end"), ParamValue::Instant { value: instant(end) }),
                    (p(b"seconds"), whole_number(60)),
                    (p(b"interval"), name(b"start_closed_end_open")),
                ]
                .into(),
            },
            Operator {
                op: (b"operator".to_vec(), b"round".to_vec()),
                params: [(p(b"places"), whole_number(places)), (p(b"mode"), name(mode))].into(),
            },
        ],
    };
    let k_42800 = q("42800");
    // At exact 42799.995:
    // - HalfUp rounds UP to 42800.00 => P(< 42800) == (0, 0).
    let mut half_up = head.law(&fixing_mode(b"half_up", 2), &instant(end)).unwrap();
    assert_eq!(half_up.law.program.rounding, Some(FixingRounding { places: 2, mode: NearestRule::HalfUp }));
    assert!(half_up.recorded_below(&k_42800, true).unwrap() == (Q::zero(), Q::zero()));
    // - HalfEven rounds 42799.995 to EVEN 42800.00 => P(< 42800) == (0, 0).
    let half_even = head.law(&fixing_mode(b"half_even", 2), &instant(end)).unwrap();
    assert!(half_even.recorded_below(&k_42800, true).unwrap() == (Q::zero(), Q::zero()));
    // - Nearest leaves 42799.995 ambiguous => P(< 42800) == (0, 1).
    let mut nearest = head.law(&fixing_mode(b"nearest", 2), &instant(end)).unwrap();
    assert!(nearest.recorded_below(&k_42800, true).unwrap() == (Q::zero(), Q::one()));

    // 2. Cross-venue Joint K on mixed rounding (Nearest 2dp vs HalfUp 2dp):
    // both share one raw draw via Program::measurement().
    half_up.agreement.trials = 500;
    nearest.agreement.trials = 500;
    let digital = |knot: Q, at: u64| ClaimRegions {
        knots: vec![knot],
        cells: [0, at, 1].iter().map(|&v| vec![Some(Resolution::Determined(Q::from_u64(v)))]).collect(),
        linear: None,
    };
    let k_key = (b"kalshi market".to_vec(), b"KXBTCD-TIE".to_vec());
    let p_key = (b"polymarket-us market".to_vec(), b"cpc-btc-tie".to_vec());
    // (a) At exact tie 42799.995, Nearest + HalfUp keeps Kalshi's tie open while STILL preserving
    // PMUS's known `1` outcome: P(PMUS = 1) > 0 (tight to 1 - error) and P(Kalshi=0, PMUS=0) <= error,
    // while neither (0, 1) nor (1, 1) has positive forced lower bound.
    let mut tie_mixed = Joint::default();
    tie_mixed.add(brti(), nearest, &["kalshi".into()], k_key.clone(), digital(k_42800.sub(&cent), 0), 0.0).unwrap();
    tie_mixed.add(brti(), half_up.clone(), &["polymarket-us".into()], p_key.clone(), digital(k_42800.clone(), 1), 0.0).unwrap();
    let mut mixed_laws = Vec::new();
    tie_mixed.extend(&mut mixed_laws, |reason| panic!("{reason}"));
    let zero = Resolution::Determined(Q::zero());
    let one = Resolution::Determined(Q::one());
    assert!(
        mixed_laws.iter().any(|law| matches!(
            law,
            CredalLaw::World { at, lower, .. }
                if at.len() == 1 && at[0].1 == p_key && at[0].2 == one && lower.is_positive()
        )),
        "exact tie still asserts PMUS = 1 with positive forced mass"
    );
    assert!(
        mixed_laws.iter().any(|law| matches!(
            law,
            CredalLaw::World { at, lower, upper }
                if at.len() == 2 && at[0].2 == zero && at[1].2 == zero && lower.is_zero() && *upper != Q::one()
        )),
        "exact tie rules out (Kalshi=0, PMUS=0)"
    );
    assert!(
        !mixed_laws.iter().any(|law| matches!(
            law,
            CredalLaw::World { at, lower, .. } if at.len() == 2 && lower.is_positive()
        )),
        "Kalshi's open tie must not force positive lower mass on either 2-claim outcome"
    );
    // (b) At the same exact tie 42799.995, two HalfUp readings resolve deterministically to (1, 1)!
    let mut tie_half_up = Joint::default();
    tie_half_up.add(brti(), half_up.clone(), &["kalshi".into()], k_key.clone(), digital(k_42800.sub(&cent), 0), 0.0).unwrap();
    tie_half_up.add(brti(), half_up, &["polymarket-us".into()], p_key.clone(), digital(k_42800.clone(), 1), 0.0).unwrap();
    let mut hu_laws = Vec::new();
    tie_half_up.extend(&mut hu_laws, |reason| panic!("{reason}"));
    assert!(hu_laws.iter().any(|law| matches!(
        law,
        CredalLaw::World { at, lower, .. }
            if at.len() == 2 && at[0].2 == one && at[1].2 == one && lower.is_positive()
    )), "two HalfUp readings resolve exact 42799.995 deterministically to (1, 1)");
    // (c) Strictly above 42799.995 (at 42799.996), Nearest + HalfUp share one raw draw and force (1, 1).
    let mut above_head = Head::new(&source_risk(1));
    let above_val = q("42799.996");
    for i in 0..60i64 {
        let ms = end - 60_000 + i * 1_000;
        above_head.observe(&spot(ms, &above_val)).unwrap();
    }
    let mut above_nearest = above_head.law(&fixing_mode(b"nearest", 2), &instant(end)).unwrap();
    let mut above_hu = above_head.law(&fixing_mode(b"half_up", 2), &instant(end)).unwrap();
    above_nearest.agreement.trials = 500;
    above_hu.agreement.trials = 500;
    let mut above_joint = Joint::default();
    above_joint.add(brti(), above_nearest, &["kalshi".into()], k_key, digital(k_42800.sub(&cent), 0), 0.0).unwrap();
    above_joint.add(brti(), above_hu, &["polymarket-us".into()], p_key, digital(k_42800, 1), 0.0).unwrap();
    let mut above_laws = Vec::new();
    above_joint.extend(&mut above_laws, |reason| panic!("{reason}"));
    assert!(above_laws.iter().any(|law| matches!(
        law,
        CredalLaw::World { at, lower, .. }
            if at.len() == 2 && at[0].2 == one && at[1].2 == one && lower.is_positive()
    )), "Nearest + HalfUp above tie share one draw and force (1, 1)");

    // 3. One-Touch `windows: inside`: a pre-window spike before `window_start` must NEVER
    // trigger a touch during the first 59 seconds; only a complete 60-second trimmed window
    // strictly inside `[window_start, window_end]` triggers `crossed`.
    let start_ms = 1_797_400_000_000i64;
    let end_ms = start_ms + 180_000;
    let target = q("50000");
    let low_px = q("49000");
    let spike_px = q("52000");
    let one_touch = |inside: bool| -> Fixing {
        let mut run_params: BTreeMap<Key, ParamValue> = [
            (p(b"start"), ParamValue::Instant { value: instant(start_ms) }),
            (p(b"end"), ParamValue::Instant { value: instant(end_ms) }),
            (p(b"interval"), name(b"start_closed_end_open")),
        ]
        .into();
        if inside {
            run_params.insert(p(b"windows"), name(b"inside"));
        }
        Fixing {
            series: pub_brti(),
            operators: vec![
                Operator {
                    op: (b"operator".to_vec(), b"trailing_mean".to_vec()),
                    params: [
                        (p(b"end"), ParamValue::Instant { value: instant(end_ms) }),
                        (p(b"seconds"), whole_number(60)),
                        (p(b"interval"), name(b"start_open_end_closed")),
                        (p(b"trim_lower"), ParamValue::Scalar { value: q("0.2") }),
                        (p(b"trim_upper"), ParamValue::Scalar { value: q("0.2") }),
                    ]
                    .into(),
                },
                Operator {
                    op: (b"operator".to_vec(), b"round".to_vec()),
                    params: [(p(b"places"), whole_number(2)), (p(b"mode"), name(b"half_up"))].into(),
                },
                Operator {
                    op: (b"operator".to_vec(), b"running_max".to_vec()),
                    params: run_params,
                },
            ],
        }
    };
    let mut ot_head = Head::new(&source_risk(1));
    // Feed 60 seconds BEFORE window_start at spike_px (52000), then 60 seconds INSIDE [start, start+60s) at low_px (49000).
    for i in 0..60i64 {
        let ms = start_ms - 60_000 + i * 1_000;
        ot_head.observe(&spot(ms, &spike_px)).unwrap();
    }
    for i in 0..60i64 {
        let ms = start_ms + i * 1_000;
        ot_head.observe(&spot(ms, &low_px)).unwrap();
    }
    // At start_ms + 59s, without `windows: inside`, the pre-window spike already crossed target!
    let at_mid = instant(start_ms + 59_000);
    let without_inside = ot_head.law(&one_touch(false), &at_mid).unwrap();
    assert!(without_inside.recorded_below(&target, true).unwrap() == (Q::zero(), Q::zero()), "without inside, pre-window spike crosses");
    // With `windows: inside`, the first eligible 60s window ends at start_ms + 59s and holds ONLY
    // the 60 low_px ticks inside [start_ms, start_ms + 59s], so target is NOT crossed!
    let with_inside = ot_head.law(&one_touch(true), &at_mid).unwrap();
    let (lo, hi) = with_inside.recorded_below(&target, true).unwrap();
    assert!(hi.is_positive(), "with windows=inside, pre-window spike must not trigger a touch (got lo={}, hi={})", q_f64(&lo), q_f64(&hi));
    // Now feed 60 seconds strictly INSIDE the window at spike_px: touch MUST cross!
    for i in 60..120i64 {
        let ms = start_ms + i * 1_000;
        ot_head.observe(&spot(ms, &spike_px)).unwrap();
    }
    let crossed_inside = ot_head.law(&one_touch(true), &instant(start_ms + 119_000)).unwrap();
    assert!(crossed_inside.recorded_below(&target, true).unwrap() == (Q::zero(), Q::zero()), "in-window 60s spike crosses target");
}

#[test]
fn value_at_and_first_open_session_mid_price_chainlink_asset_prices_and_refuse_gap_fills() {
    use crate::outcome::credal::source_risk;
    use exact::amount::NearestRule;
    use view::terms::{FixingRounding, Operator, PublishedSeries};

    let q = |s: &str| intake::forecast::number(s).unwrap();
    let p = |code: &[u8]| (b"parameter".to_vec(), code.to_vec());
    let name = |code: &[u8]| ParamValue::Quantity {
        quantity: exact::name::Quantity::of(exact::name::Scoped::of(b"observation value", code)),
    };
    let whole_number = |n: u64| ParamValue::Scalar { value: Q::from_u64(n) };

    // Build a real-schema PMUS `rest/asset_prices` reply with 121 1S candles:
    // - commodity:gold has live ticks for t0..t0+119, and a gap-filled `tickCount: 0` at T = t0+120.
    // - equity:usa500 has live ticks for t0..=t0+120 (including exact T = t0+120).
    let t0_s = 1_797_460_000i64;
    let t_end_s = t0_s + 120;
    let t_end_ms = t_end_s * 1_000;
    let mut gold_candles = Vec::new();
    let mut eq_candles = Vec::new();
    for i in 0..=120i64 {
        let ts = t0_s + i;
        // Slight oscillation so measured log-return variance > 0.
        let gold_cents = 366_400 + (i % 7) * 25 + i * 2;
        let eq_cents = 696_800 + (i % 5) * 40 + i * 3;
        let gold_px = format!("{}.{:02}", gold_cents / 100, gold_cents % 100);
        let eq_px = format!("{}.{:02}", eq_cents / 100, eq_cents % 100);
        let gold_tc = if i == 120 { 0 } else { 1 };
        gold_candles.push(serde_json::json!({
            "timestamp": ts, "open": gold_px, "high": gold_px, "low": gold_px, "close": gold_px, "tickCount": gold_tc
        }));
        eq_candles.push(serde_json::json!({
            "timestamp": ts, "open": eq_px, "high": eq_px, "low": eq_px, "close": eq_px, "tickCount": 1
        }));
    }
    let payload = serde_json::to_vec(&serde_json::json!({
        "series": [
            {
                "asset": {"assetClass": "ASSET_CLASS_COMMODITY", "symbol": "gold"},
                "currency": "USD",
                "bucket": "ASSET_PRICE_BUCKET_1S",
                "from": t0_s,
                "to": t_end_s,
                "candles": gold_candles
            },
            {
                "asset": {"assetClass": "ASSET_CLASS_EQUITY", "symbol": "usa500"},
                "currency": "",
                "bucket": "ASSET_PRICE_BUCKET_1S",
                "from": t0_s,
                "to": t_end_s,
                "candles": eq_candles
            }
        ]
    }))
    .unwrap();

    let codecs = intake::declared_codecs().expect("declared codecs");
    let events = codecs
        .decode("polymarket-us", "rest/asset_prices", "", 1, &payload)
        .expect("decode asset_prices");
    // 120 gold ticks (tickCount: 0 at T dropped!) + 121 equity ticks = 241 total.
    assert_eq!(events.len(), 241);

    let mut head = Head::new(&source_risk(1));
    for ev in &events {
        head.observe(ev).unwrap();
    }

    let gold_fixing = Fixing {
        series: PublishedSeries {
            publisher: (b"publisher".to_vec(), b"chainlink".to_vec()),
            id: "commodity:gold".into(),
        },
        operators: vec![
            Operator {
                op: (b"operator".to_vec(), b"value_at".to_vec()),
                params: [(p(b"at"), ParamValue::Instant { value: instant(t_end_ms) })].into(),
            },
            Operator {
                op: (b"operator".to_vec(), b"round".to_vec()),
                params: [(p(b"places"), whole_number(2)), (p(b"mode"), name(b"half_up"))].into(),
            },
        ],
    };
    let eq_fixing = Fixing {
        series: PublishedSeries {
            publisher: (b"publisher".to_vec(), b"chainlink".to_vec()),
            id: "US500/USD-Streams-RegularHoursEquityPrice".into(),
        },
        operators: vec![
            Operator {
                op: (b"operator".to_vec(), b"first_open_session_mid".to_vec()),
                params: [
                    (p(b"observationsTimestamp"), ParamValue::Instant { value: instant(t_end_ms) }),
                    (p(b"lastSeenTimestampNs"), name(b"at_or_after_session_open")),
                    (
                        p(b"unit"),
                        ParamValue::Quantity {
                            quantity: exact::name::Quantity::of(exact::name::Scoped::of(
                                b"polymarket-us index points",
                                b"usa500",
                            )),
                        },
                    ),
                ]
                .into(),
            },
            Operator {
                op: (b"operator".to_vec(), b"round_half_up".to_vec()),
                params: [(p(b"places"), whole_number(2))].into(),
            },
        ],
    };

    // Program compilation checks for both instant operators + round_half_up.
    let gp = Program::of(&gold_fixing).expect("value_at program");
    assert_eq!(gp.seconds, 1);
    assert_eq!(gp.closure, Closure::StartOpenEndClosed);
    assert_eq!(gp.window(), vec![t_end_ms]);
    assert_eq!(gp.rounding, Some(FixingRounding { places: 2, mode: NearestRule::HalfUp }));

    let ep = Program::of(&eq_fixing).expect("first_open_session_mid program");
    assert_eq!(ep.seconds, 1);
    assert_eq!(ep.closure, Closure::StartOpenEndClosed);
    assert_eq!(ep.window(), vec![t_end_ms]);
    assert_eq!(ep.rounding, Some(FixingRounding { places: 2, mode: NearestRule::HalfUp }));

    // Positive (before T): both gold and usa500 price honestly before expiry.
    let before = instant(t_end_ms - 15_000);
    let gold_pre = head.law(&gold_fixing, &before).expect("pre-expiry gold law");
    let (g_lo, g_hi) = gold_pre.recorded_below(&q("3666.50"), true).unwrap();
    assert!(g_lo.compare(&g_hi) != Cmp::Greater && g_hi.is_positive());

    // Positive (at T with tickCount == 1): usa500 resolves deterministically to 6971.60.
    // At i=120: 6968.00 + (120%5)*0.40 + 120*0.03 = 6968.00 + 0 + 3.60 = 6971.60.
    let eq_at_t = head.law(&eq_fixing, &instant(t_end_ms)).expect("usa500 at T");
    assert_eq!(eq_at_t.law.n_observed, 1);
    assert_eq!(eq_at_t.law.n_window, 1);
    assert!(eq_at_t.recorded_below(&q("6971.60"), true).unwrap() == (Q::zero(), Q::zero()));
    assert!(eq_at_t.recorded_below(&q("6971.61"), true).unwrap() == (Q::one(), Q::one()));

    // Adversarial: gold candle at T had tickCount == 0 (dropped!), so at T + 10s the head MUST NOT
    // treat T as observed (either refuses or reports n_observed == 0).
    if let Ok(stale_gold) = head.law(&gold_fixing, &instant(t_end_ms + 10_000)) {
        assert_eq!(stale_gold.law.n_observed, 0, "dropped tickCount==0 bar must never fake a resolved tick at T");
    }

    // Adversarial (unit validation): first_open_session_mid requires dimensionless index-point
    // series (Dimension::Ratio), so binding it to USD-denominated commodity:gold must be refused.
    let bad_unit_fixing = Fixing {
        series: PublishedSeries {
            publisher: (b"publisher".to_vec(), b"chainlink".to_vec()),
            id: "commodity:gold".into(),
        },
        operators: eq_fixing.operators.clone(),
    };
    assert!(matches!(
        head.law(&bad_unit_fixing, &before),
        Err("first_open_session_mid requires dimensionless index-point series unit")
    ));

    // Real settled PMUS verification (2026-10-22T16:30:00Z cpausp-gold-updown-15m & 2026-12-16T21:00:00Z
    // ivcusfhmh-usa500-updown-1d): c[T-1] != c[T], proving value_at / first_open_session_mid resolve
    // to exact candle timestamp T (StartOpenEndClosed) and reproduce PMUS's published priceToBeat.
    let real_payload = br#"{
      "series": [
        {
          "asset": {"assetClass": "ASSET_CLASS_COMMODITY", "symbol": "gold"},
          "currency": "USD",
          "bucket": "ASSET_PRICE_BUCKET_1S",
          "from": 1792686599,
          "to": 1792686600,
          "candles": [
            {"timestamp": 1792686599, "open": "4048.14", "high": "4048.14", "low": "4048.14", "close": "4048.14", "tickCount": 1},
            {"timestamp": 1792686600, "open": "4047.82", "high": "4047.82", "low": "4047.82", "close": "4047.82", "tickCount": 1}
          ]
        },
        {
          "asset": {"assetClass": "ASSET_CLASS_EQUITY", "symbol": "usa500"},
          "currency": "",
          "bucket": "ASSET_PRICE_BUCKET_1S",
          "from": 1797454799,
          "to": 1797454800,
          "candles": [
            {"timestamp": 1797454799, "open": "6967.90", "high": "6967.90", "low": "6967.90", "close": "6967.90", "tickCount": 1},
            {"timestamp": 1797454800, "open": "6969.13", "high": "6969.13", "low": "6969.13", "close": "6969.13", "tickCount": 1}
          ]
        }
      ]
    }"#;
    let mut real_head = Head::new(&risk());
    let codecs = intake::declared_codecs().expect("declared codecs");
    for ev in codecs
        .decode("polymarket-us", "rest/asset_prices", "", 2, real_payload)
        .expect("decode real settled PMUS candles")
    {
        real_head.observe(&ev).expect("observe real settled candle");
    }
    let t_gold_ms = 1_792_686_600_000i64;
    let real_gold = Fixing {
        series: gold_fixing.series.clone(),
        operators: vec![
            Operator {
                op: (b"operator".to_vec(), b"value_at".to_vec()),
                params: [(p(b"at"), ParamValue::Instant { value: instant(t_gold_ms) })].into(),
            },
            gold_fixing.operators[1].clone(),
        ],
    };
    let g_law = real_head.law(&real_gold, &instant(t_gold_ms)).expect("real gold at T");
    // Published priceToBeat = 4047.82 (c[T]), refuting c[T-1] = 4048.14!
    assert!(g_law.recorded_below(&q("4047.82"), true).unwrap() == (Q::zero(), Q::zero()));
    assert!(g_law.recorded_below(&q("4047.83"), true).unwrap() == (Q::one(), Q::one()));

    let t_spx_ms = 1_797_454_800_000i64;
    let mut real_spx_op = eq_fixing.operators[0].clone();
    real_spx_op.params.insert(p(b"observationsTimestamp"), ParamValue::Instant { value: instant(t_spx_ms) });
    let real_spx = Fixing {
        series: eq_fixing.series.clone(),
        operators: vec![real_spx_op, eq_fixing.operators[1].clone()],
    };
    let s_law = real_head.law(&real_spx, &instant(t_spx_ms)).expect("real usa500 at T");
    // Published priceToBeat = 6969.13 (c[T]), refuting c[T-1] = 6967.90!
    assert!(s_law.recorded_below(&q("6969.13"), true).unwrap() == (Q::zero(), Q::zero()));
    assert!(s_law.recorded_below(&q("6969.14"), true).unwrap() == (Q::one(), Q::one()));
}

/// W6.3 positive + adversarial controls on real recorded `0436Z` BRTI data:
/// 1. Bounded monotone put (`max(0, K - X)`): cap-free adaptive outward Abel-summation bounds,
///    exact resolved-fixing collapse, and multi-milestone Local-Jensen `Law::Rows`.
/// 2. Bounded non-monotone tent + `delayed`/`determination` fallback conservation.
/// 3. Unbounded call (`max(0, X - K)`, `upper = None`) and linear future (`0.01 * X`, `upper = None`):
///    multi-milestone survival `Law::Rows` with zero artificial upper cap, `WorldDomain::with_measured_outcomes`
///    refinement verified by `#![no_std]` `exact::payout::measured::preimage`, and `#![no_std]`
///    `WorldDomain::check_tail_solvency` establishing long & vertical spreads while refuting naked shorts.
#[test]
fn linear_piecewise_affine_bounded_and_unbounded_observation_pricing_and_tail_solvency() {
    use exact::certificate::UnderlyingDomain;
    use exact::payout::measured::Shape;
    use view::terms::{MeasuredAward, PaysOn};

    let rows = rows();
    let mut head = fed(&rows, None, None);
    let end = rows[2000].ms;
    let calibrated = head
        .law(&fixing(end), &instant(end - 12_000))
        .expect("calibrated 12s lead");
    let resolved = head
        .law(&fixing(end), &instant(end))
        .expect("resolved fixing at window end");
    let spot_here = &rows[2000].value;
    let two_pos = PosQ::whole(PosMag::from_u64(2).unwrap());
    let half_spot = spot_here.over(Sign::Pos, &two_pos);
    let hundred = Q::from_u64(100);
    // Deep ITM put (`K = 1.5 * spot`, intrinsic ~33% of `K`, well above cold-start measurement error)
    // and ITM call (`K = spot - 100`, intrinsic ~$100).
    let put_strike = spot_here.add(&half_spot);
    let call_strike = spot_here.sub(&hundred);
    let fix = fixing(end);

    // 1. Bounded monotone put: `max(0, K - X)` on NonNegative (`upper = K`).
    let put_shape = Shape {
        below_slope: Q::one().neg(),
        below: Q::zero(),
        at_knot: Q::zero(),
        above: Q::zero(),
        above_slope: Q::zero(),
    };
    let put_award = MeasuredAward {
        pays_on: PaysOn::Observation(fix.clone()),
        domain: UnderlyingDomain::NonNegative,
        upper: Some(put_strike.clone()),
        normal: put_shape.bind(&put_strike, &PosQ::one(), &PosQ::one()),
        payment_business_days: None,
        delayed: None,
        determination: None,
        further: Vec::new(),
    };
    let put_key = (b"ibkr option".to_vec(), b"XSP-PUT-TEST".to_vec());
    let put_pricing = pricing::bind(&put_key, Some(&put_award), &[]).expect("bounded put binds");
    assert!(put_pricing.regions.linear.is_some());

    // Cap-free adaptive outward Abel-summation on `{0, K}`:
    let put_bounds = region_resolution_bounds(&put_pricing.regions, &calibrated, 0.0)
        .expect("adaptive put bounds");
    let put_cap_bound = put_bounds
        .iter()
        .find(|(r, _)| *r == Resolution::Determined(put_strike.clone()))
        .expect("put upper bound");
    let put_zero_bound = put_bounds
        .iter()
        .find(|(r, _)| *r == Resolution::Determined(Q::zero()))
        .expect("put zero bound");
    assert!(put_cap_bound.1 .0.compare(&put_cap_bound.1 .1) != Cmp::Greater);
    assert!(put_cap_bound.1 .0.is_positive(), "ITM put must have positive lower bound");
    assert!(put_zero_bound.1 .0.add(&put_cap_bound.1 .1) == Q::one());

    // Exact resolved fixing collapses adaptive bounds tightly around exact `max(0, K - mean) / K`:
    let exact_mean = resolved.exact_fixing().expect("exact").expect("resolved mean");
    let expected_put = put_strike.sub(&exact_mean).max(&Q::zero());
    let expected_frac = expected_put.over(
        Sign::Pos,
        match &put_strike {
            Q::Of { sign: Sign::Pos, size } => size,
            Q::Zero | Q::Of { sign: Sign::Neg, .. } => panic!("positive strike"),
        },
    );
    let resolved_bounds = region_resolution_bounds(&put_pricing.regions, &resolved, 0.0)
        .expect("resolved put bounds");
    let resolved_cap = resolved_bounds
        .iter()
        .find(|(r, _)| *r == Resolution::Determined(put_strike.clone()))
        .expect("resolved cap");
    assert!(resolved_cap.1 .0.compare(&expected_frac) != Cmp::Greater);
    assert!(resolved_cap.1 .1.compare(&expected_frac) != Cmp::Less);

    // Multi-milestone Local-Jensen `push_linear_laws` emits endogenous intermediate milestones
    // (both survival `>= y_j` and CDF `<= y_j` rows) instead of collapsing to `{0, K}`:
    let mut put_laws = Vec::new();
    let mut q_cache = std::collections::HashMap::new();
    let put_emitted = crate::outcome::upstream::push_linear_laws(
        put_pricing.regions.linear.as_ref().expect("linear"),
        &[("ibkr".to_owned(), put_key.clone())],
        &calibrated,
        0.0,
        &mut put_laws,
        &mut q_cache,
    )
    .expect("push put laws");
    assert!(put_emitted);
    let put_milestones: std::collections::BTreeSet<Resolution> = put_laws
        .iter()
        .flat_map(|law| {
            if let CredalLaw::Rows { rows, .. } = law {
                rows.iter()
                    .filter_map(|r| r.first().and_then(|o| o.clone()))
                    .collect::<Vec<_>>()
            } else {
                Vec::new()
            }
        })
        .collect();
    assert!(
        put_milestones.len() >= 3,
        "multi-milestone Local-Jensen must retain intermediate interior outcomes, got {}",
        put_milestones.len()
    );

    // 2. Adversarial fallback conservation: adding `delayed = (5, 0)` and `determination = (0, K)`
    // must pull the lower bound all the way to 0 (failing closed on discretion/delayed bases).
    let mut fallback_put = put_award.clone();
    fallback_put.delayed = Some((5, Q::zero()));
    fallback_put.determination = Some((Q::zero(), put_strike.clone()));
    let fb_pricing = pricing::bind(&put_key, Some(&fallback_put), &[]).expect("fallback put binds");
    let fb_bounds = region_resolution_bounds(&fb_pricing.regions, &calibrated, 0.0)
        .expect("fallback bounds");
    let fb_cap = fb_bounds
        .iter()
        .find(|(r, _)| *r == Resolution::Determined(put_strike.clone()))
        .expect("fb cap");
    assert!(fb_cap.1 .0.is_zero(), "discretion [0, K] must force lower bound to 0");
    assert!(fb_cap.1 .1 == Q::one(), "discretion [0, K] must force upper bound to 1");

    // 3. Unbounded call (`max(0, X - K)`, `upper = None`) + Coinbase-style linear future (`0.01 * X`):
    let call_shape = Shape {
        below_slope: Q::zero(),
        below: Q::zero(),
        at_knot: Q::zero(),
        above: Q::zero(),
        above_slope: Q::one(),
    };
    let call_award = MeasuredAward {
        pays_on: PaysOn::Observation(fix.clone()),
        domain: UnderlyingDomain::NonNegative,
        upper: None,
        normal: call_shape.bind(&call_strike, &PosQ::one(), &PosQ::one()),
        payment_business_days: None,
        delayed: None,
        determination: None,
        further: Vec::new(),
    };
    let call_key = (b"ibkr option".to_vec(), b"XSP-CALL-TEST".to_vec());
    let call_pricing = pricing::bind(&call_key, Some(&call_award), &[]).expect("unbounded call binds");
    let mut call_laws = Vec::new();
    let call_emitted = crate::outcome::upstream::push_linear_laws(
        call_pricing.regions.linear.as_ref().expect("call linear"),
        &[("ibkr".to_owned(), call_key.clone())],
        &calibrated,
        0.0,
        &mut call_laws,
        &mut q_cache,
    )
    .expect("push call laws");
    assert!(call_emitted);
    // Unbounded call MUST emit positive survival `Law::Rows` (never a capped `P(Y <= y_j)` upper bound!),
    // stay bounded within real structured-tail multiples (never drifting to `10^308` under `jump_mass`),
    // and populate multiple adaptive interior milestones around spot!
    let mut call_positive_vals = Vec::new();
    let max_reasonable_call = spot_here.mul(&Q::from_u64(16));
    for law in &call_laws {
        if let CredalLaw::Rows { rows, lower, .. } = law {
            assert!(lower.is_positive());
            for row in rows {
                if let Some(Some(Resolution::Determined(v))) = row.first() {
                    assert!(
                        v.is_positive(),
                        "unbounded call Law::Rows must only emit lower survival tails (y_j > 0), never upper caps containing 0"
                    );
                    assert!(
                        v.compare(&max_reasonable_call) != Cmp::Greater,
                        "adaptive tail expansion must stop at structured tail above jump_mass, never drifting to 10^308"
                    );
                    call_positive_vals.push(v.clone());
                }
            }
        }
    }
    let distinct_call_milestones: std::collections::BTreeSet<Resolution> = call_positive_vals
        .iter()
        .map(|v| Resolution::Determined(v.clone()))
        .collect();
    assert!(
        distinct_call_milestones.len() >= 2,
        "adaptive milestone refinement must populate multiple positive interior milestones on ITM call, got {}",
        distinct_call_milestones.len()
    );

    // Coinbase CDE linear future (`0.01 * X`, `start_knot = 0`, `upper = None`):
    let hundredth = PosQ::of(PosMag::one(), PosMag::from_u64(100).unwrap());
    let future_award = MeasuredAward {
        pays_on: PaysOn::Observation(fix),
        domain: UnderlyingDomain::NonNegative,
        upper: None,
        normal: call_shape.bind(&Q::zero(), &PosQ::one(), &hundredth),
        payment_business_days: None,
        delayed: None,
        determination: None,
        further: Vec::new(),
    };
    let fut_key = (b"coinbase product".to_vec(), b"BIT-TEST-CDE".to_vec());
    let fut_pricing = pricing::bind(&fut_key, Some(&future_award), &[]).expect("CDE future binds");
    let mut fut_laws = Vec::new();
    let fut_emitted = crate::outcome::upstream::push_linear_laws(
        fut_pricing.regions.linear.as_ref().expect("future linear"),
        &[("coinbase".to_owned(), fut_key.clone())],
        &calibrated,
        0.0,
        &mut fut_laws,
        &mut q_cache,
    )
    .expect("push future laws");
    assert!(fut_emitted);
    let fut_milestones: std::collections::BTreeSet<Resolution> = fut_laws
        .iter()
        .flat_map(|l| {
            if let CredalLaw::Rows { rows, .. } = l {
                rows.iter()
                    .filter_map(|r| r.first().and_then(|o| o.clone()))
                    .collect::<Vec<_>>()
            } else {
                Vec::new()
            }
        })
        .collect();
    assert!(
        fut_milestones.len() >= 3,
        "adaptive CDE future must populate multiple interior milestones around spot (not starved by 10^308 tail), got {}",
        fut_milestones.len()
    );
    let max_reasonable_fut = spot_here.mul(&Q::from_u64(16)).mul(&hundredth.to_q());
    for res in &fut_milestones {
        if let Resolution::Determined(v) = res {
            assert!(
                v.compare(&max_reasonable_fut) != Cmp::Greater,
                "CDE future milestone exceeded 16x spot — tail expansion failed to stop above jump_mass"
            );
        }
    }

    // 4. `WorldDomain::with_measured_outcomes` + `#![no_std]` `check_tail_solvency` end-to-end:
    let (scoped, _, _) = crate::outcome::tests::decision::one_take(10);
    let mut call_claim = scoped.menus[0].domain.claims[0].clone();
    call_claim.origin = "ibkr".into();
    call_claim.listing = call_key.clone();
    call_claim.admits_void_refund = false;
    call_claim.settlement = std::sync::Arc::new(reading::outcome::Settlement {
        listing: call_key,
        origin: "ibkr".into(),
        term_id: "ibkr.xsp_call".into(),
        law: reading::outcome::Law::Premium {
            multiplier: Q::one(),
            measured: Box::new(call_award.clone()),
        },
        quotation_multiplier: Some(Q::one()),
        ..(*call_claim.settlement).clone()
    });
    let base_domain = crate::outcome::world::WorldDomain::compile(vec![call_claim.clone()], &[], &[])
        .expect("compile unbounded call domain");
    assert_eq!(base_domain.worlds.len(), 1, "unbounded base domain starts with Determined(0)");
    let mut extra = BTreeMap::new();
    let mut with_invalid = call_positive_vals.clone();
    with_invalid.push(Q::one().neg()); // Adversarial: negative award MUST be ignored by MeasuredAward::contains!
    extra.insert(0usize, with_invalid);
    let refined = base_domain
        .with_measured_outcomes(&extra)
        .expect("refine unbounded call domain");
    assert!(refined.worlds.len() > 1, "verified positive milestones must enter WorldDomain");
    assert!(
        refined.worlds.iter().any(|w| w.resolutions[0] == Resolution::Determined(Q::zero())),
        "refinement must never remove Determined(0) from Gamma"
    );
    assert!(
        refined.worlds.iter().all(|w| !matches!(&w.resolutions[0], Resolution::Determined(v) if v.is_negative())),
        "out-of-range negative milestone must never enter WorldDomain"
    );
    // Tail solvency in `#![no_std]` exact:
    // - Long +1 unbounded call: Established!
    assert!(refined.check_tail_solvency(&[Q::one()]).is_ok());
    // - Adversarial naked short -1 unbounded call: Refuted along RightTailRay!
    assert!(
        refined.check_tail_solvency(&[Q::one().neg()]).is_err(),
        "naked short unbounded call MUST be refuted by exact::certificate RightTailRay"
    );
    // - Hedged vertical spread (+1 K_lo call, -1 K_hi call on one certified fixing): Established!
    let mut high_call_award = call_award.clone();
    high_call_award.normal = call_shape.bind(&put_strike, &PosQ::one(), &PosQ::one());
    let mut high_claim = call_claim.clone();
    high_claim.listing = (b"ibkr option".to_vec(), b"XSP-CALL-HI".to_vec());
    high_claim.settlement = std::sync::Arc::new(reading::outcome::Settlement {
        law: reading::outcome::Law::Premium {
            multiplier: Q::one(),
            measured: Box::new(high_call_award),
        },
        ..(*call_claim.settlement).clone()
    });
    let factor = crate::outcome::world::ScopeFactor::Rows {
        claims: vec![0, 1],
        rows: vec![vec![Some(Resolution::Determined(Q::zero())), Some(Resolution::Determined(Q::zero()))]],
        observation: true,
    };
    let spread_domain = crate::outcome::world::WorldDomain::compile(
        vec![call_claim, high_claim],
        &[factor],
        &[],
    )
    .expect("compile hedged vertical");
    assert!(
        spread_domain.check_tail_solvency(&[Q::one(), Q::one().neg()]).is_ok(),
        "hedged call vertical spread (+1 K_lo, -1 K_hi) must pass exact tail solvency"
    );
    assert!(
        spread_domain
            .check_tail_solvency(&[Q::from_u64(2).neg(), Q::one()])
            .is_err(),
        "net-short ratio spread (-2 K_lo, +1 K_hi) must be refuted along RightTailRay"
    );
    // Coupled multi-claim `WorldDomain::with_measured_outcomes` propagates exact preimage sibling
    // payoffs across claims sharing `observed_with == Some(0)` (e.g. Call Vertical `+K_lo / -K_hi`):
    // adding a high K_lo call payoff where `x > put_strike` must evaluate the K_hi call at `x - put_strike > 0`,
    // never creating an impossible off-factor world where K_lo pays `2 * half_spot` while K_hi pays `0`!
    let high_k_lo_payoff = half_spot.add(&half_spot).add(&hundred); // x = put_strike + half_spot => K_hi pays half_spot > 0
    let mut spread_extra = BTreeMap::new();
    spread_extra.insert(0usize, vec![high_k_lo_payoff.clone()]);
    let spread_refined = spread_domain
        .with_measured_outcomes(&spread_extra)
        .expect("refine coupled vertical");
    let coupled_world = spread_refined
        .worlds
        .iter()
        .find(|w| w.resolutions[0] == Resolution::Determined(high_k_lo_payoff.clone()))
        .expect("coupled vertical milestone world");
    assert!(
        coupled_world.resolutions[1] == Resolution::Determined(half_spot.clone()),
        "coupled vertical sibling K_hi must resolve to exact preimage payoff f_hi(x) = half_spot"
    );

    // 5. Full end-to-end `joint::compile` + `joint::decide` + `#![no_std]` `exact::certificate`
    //    verification on real recorded BRTI across:
    //    (a) Bounded XSP Put (cheap ask certifies BuyLong; overpriced ask holds),
    //    (b) Unbounded XSP Call (cheap ask certifies BuyLong via `with_measured_outcomes` +
    //        `check_tail_solvency`; overpriced ask holds; existing long holding `SellLong`
    //        stays blocked under unresolved truncation!),
    //    (c) Unbounded Coinbase CDE Future (`0.01 * X`: cheap ask certifies BuyLong; overpriced holds).
    let (base_scoped, base_bankroll, _) = crate::outcome::tests::decision::one_take(10);
    let base_menu = &base_scoped.menus[0];
    let base_claim = &base_menu.domain.claims[0];
    let exact_fill = |leg: &crate::outcome::Leg| CredalLaw::Event {
        parts: vec![crate::outcome::credal::Part {
            order: crate::outcome::credal::OrderRef::of(leg),
            filled: Some(true),
            paid: None,
        }],
        lower: Q::one(),
        upper: Q::one(),
    };
    let build_premium_case = |origin: &str,
                              listing_key: &Key,
                              award: &MeasuredAward,
                              ask_price: Q,
                              existing_long_bid: Option<Q>| {
        let crate::markout::cash::Venue::Claim(base_terms) = base_claim.venue.as_ref() else {
            panic!("claim venue");
        };
        let mut terms = base_terms.clone();
        terms.is_binary = false;
        terms.short_unbounded = award.upper.is_none();
        terms.full_payout = award.upper.clone();
        terms.contract_size = Q::one();
        terms.order_fold = view::terms::OrderFeeFoldSpec::PerFill;
        terms.measured = Some(Box::new(award.clone()));
        terms.taker_fee = Ok(exact::fees::FeeSchedule::Zero);
        terms.maker_fee = Some(exact::fees::FeeSchedule::Zero);
        let venue = std::sync::Arc::new(crate::markout::cash::Venue::Claim(terms));
        let settlement = std::sync::Arc::new(reading::outcome::Settlement {
            listing: listing_key.clone(),
            origin: origin.to_owned(),
            term_id: format!("{origin}.measured"),
            law: reading::outcome::Law::Premium {
                multiplier: Q::one(),
                measured: Box::new(award.clone()),
            },
            quotation_multiplier: Some(Q::one()),
            ..(*base_claim.settlement).clone()
        });
        let claim = crate::outcome::world::ClaimEntry {
            origin: origin.to_owned(),
            listing: listing_key.clone(),
            venue: venue.clone(),
            settlement: settlement.clone(),
            admits_void_refund: false,
            close: base_claim.close.clone(),
        };
        let domain =
            crate::outcome::world::WorldDomain::compile(vec![claim], &[], &[]).expect("domain");
        let pool_cash = Q::from_u64(1_000_000);
        let buy_leg = crate::outcome::Leg::claim(
            crate::outcome::Order {
                origin: origin.to_owned(),
                listing: listing_key.clone(),
                side: exact::schema::Side::Buy,
                mode: crate::outcome::LimitMode::IOC,
                limit: ask_price,
                quantity: Q::one(),
                closing: false,
            },
            venue.clone(),
            settlement.clone(),
        )
        .expect("buy leg");
        let mut alts = vec![
            crate::outcome::menu::Alternative::hold(),
            crate::outcome::menu::Alternative::orders(
                crate::outcome::menu::ActKind::Take,
                vec![buy_leg.clone()],
                vec![PosQ::one()],
                Vec::new(),
            )
            .expect("buy take"),
        ];
        let mut holdings = Vec::new();
        let mut holding_indices = Vec::new();
        let mut extra_fill_legs = vec![buy_leg];
        if let Some(bid_price) = existing_long_bid {
            holdings.push(crate::outcome::world::HeldClaim {
                origin: origin.to_owned(),
                account: "acct-1".to_owned(),
                holding: crate::outcome::Holding {
                    listing: listing_key.clone(),
                    side: exact::schema::Side::Buy,
                    quantity: Q::one(),
                },
                venue: venue.clone(),
                settlement: settlement.clone(),
                principal_basis: Q::from_u64(50),
            });
            holding_indices.push(0usize);
            let close_leg = crate::outcome::Leg::claim(
                crate::outcome::Order {
                    origin: origin.to_owned(),
                    listing: listing_key.clone(),
                    side: exact::schema::Side::Sell,
                    mode: crate::outcome::LimitMode::IOC,
                    limit: bid_price,
                    quantity: Q::one(),
                    closing: true,
                },
                venue,
                settlement,
            )
            .expect("close leg");
            extra_fill_legs.push(close_leg.clone());
            alts.push(
                crate::outcome::menu::Alternative::orders(
                    crate::outcome::menu::ActKind::Take,
                    vec![close_leg],
                    vec![PosQ::one()],
                    Vec::new(),
                )
                .expect("close take"),
            );
        }
        let bankroll = crate::outcome::world::BankrollState::new(
            base_bankroll.numeraire.clone(),
            vec![crate::outcome::world::PoolAccount {
                origin: origin.to_owned(),
                account: "acct-1".to_owned(),
                asset: base_bankroll.numeraire.clone(),
                available_cash: pool_cash,
                numeraire_rate: Q::one(),
                maintenance_floor: Q::zero(),
            }],
            holdings,
            Vec::new(),
        )
        .expect("bankroll");
        let menu = crate::outcome::menu::Menu::build(
            1,
            base_menu.at,
            base_menu.now.clone(),
            [0; 32],
            base_bankroll.numeraire.clone(),
            domain,
            base_menu.inventory.clone(),
            std::sync::Arc::new(Vec::new()),
            alts,
            holding_indices,
            Vec::new(),
        )
        .expect("menu");
        let scoped = crate::outcome::menu::Scoped {
            cut: 1,
            chain: [0; 32],
            menus: vec![menu],
            refusals: BTreeMap::new(),
            timing: BTreeMap::new(),
        };
        (scoped, bankroll, extra_fill_legs)
    };
    let decide_case = |origin: &str,
                       listing_key: &Key,
                       award: &MeasuredAward,
                       obs_laws: &[CredalLaw],
                       ask_price: Q,
                       existing_long_bid: Option<Q>| {
        let (scoped, bankroll, legs) =
            build_premium_case(origin, listing_key, award, ask_price, existing_long_bid);
        let mut all_laws = obs_laws.to_vec();
        for leg in &legs {
            all_laws.push(exact_fill(leg));
        }
        let credal = crate::outcome::credal::CredalSet { laws: all_laws };
        let joint = crate::outcome::joint::assemble(&scoped, &bankroll, &credal, &BTreeMap::new())
            .expect("joint assemble");
        crate::outcome::joint::decide(&joint).expect("joint decide")
    };

    // (a) Bounded XSP Put (`intrinsic ~ half_spot`): cheap ask = 100 certifies BuyLong;
    //     overpriced ask = put_strike holds cleanly.
    let put_cheap = decide_case("ibkr", &put_key, &put_award, &put_laws, Q::from_u64(100), None);
    assert!(
        put_cheap.tier == Some(crate::outcome::joint::Tier::CredalGrowth)
            && !put_cheap.changed.is_empty()
            && put_cheap.same_law_lower.as_ref().is_some_and(Q::is_positive),
        "cheap bounded XSP Put must certify positive CredalGrowth BuyLong end-to-end"
    );
    let put_overpriced =
        decide_case("ibkr", &put_key, &put_award, &put_laws, put_strike.clone(), None);
    assert!(put_overpriced.changed.is_empty(), "overpriced XSP Put must hold");

    // (b) Unbounded XSP Call (`intrinsic ~ 100`, `upper = None`):
    //     - cheap ask = 10 certifies BuyLong via `with_measured_outcomes` + `check_tail_solvency`!
    //     - overpriced ask = 50_000 holds cleanly!
    //     - existing long holding + high bid = 50_000 stays BLOCKED (`blocked_unbounded_close`)
    //       so finite truncation never prematurely sells an open unbounded upside!
    let call_key_e2e = (b"ibkr option".to_vec(), b"XSP-CALL-TEST".to_vec());
    let call_cheap = decide_case("ibkr", &call_key_e2e, &call_award, &call_laws, Q::from_u64(10), None);
    assert!(
        call_cheap.tier == Some(crate::outcome::joint::Tier::CredalGrowth)
            && !call_cheap.changed.is_empty()
            && call_cheap.same_law_lower.as_ref().is_some_and(Q::is_positive),
        "cheap unbounded XSP Call must certify positive CredalGrowth BuyLong end-to-end"
    );
    let call_overpriced =
        decide_case("ibkr", &call_key_e2e, &call_award, &call_laws, Q::from_u64(50_000), None);
    assert!(call_overpriced.changed.is_empty(), "overpriced unbounded XSP Call must hold");
    let call_close_blocked = decide_case(
        "ibkr",
        &call_key_e2e,
        &call_award,
        &call_laws,
        Q::from_u64(50_000),
        Some(Q::from_u64(50_000)),
    );
    assert!(
        call_close_blocked.changed.is_empty(),
        "SellLong on existing unbounded call holding MUST stay blocked under unresolved truncation"
    );
    // Adversarial: adding a second credal source's partial `Law::World(v > 0, lower = 0.2)`
    // alongside truncated `Law::Rows` MUST NOT clear `blocked_unbounded_close`!
    let mut call_laws_plus_partial_world = call_laws.clone();
    let top_call_val = call_positive_vals
        .iter()
        .fold(Q::zero(), |best, v| best.max(v));
    call_laws_plus_partial_world.push(CredalLaw::World {
        at: std::sync::Arc::from([(
            "ibkr".to_owned(),
            call_key_e2e.clone(),
            Resolution::Determined(top_call_val),
        )]),
        lower: Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(5).unwrap()),
        upper: Q::one(),
    });
    let call_close_still_blocked = decide_case(
        "ibkr",
        &call_key_e2e,
        &call_award,
        &call_laws_plus_partial_world,
        Q::from_u64(50_000),
        Some(Q::from_u64(50_000)),
    );
    assert!(
        call_close_still_blocked.changed.is_empty(),
        "partial Law::World alongside truncated Law::Rows MUST NOT unblock SellLong on unbounded claim"
    );

    // (c) Unbounded Coinbase CDE Future (`0.01 * X`, intrinsic ~ spot/100 ~ $800, `upper = None`):
    //     cheap ask = 100 certifies BuyLong end-to-end; overpriced ask = 50_000 holds cleanly!
    let fut_cheap =
        decide_case("coinbase", &fut_key, &future_award, &fut_laws, Q::from_u64(100), None);
    assert!(
        fut_cheap.tier == Some(crate::outcome::joint::Tier::CredalGrowth)
            && !fut_cheap.changed.is_empty()
            && fut_cheap.same_law_lower.as_ref().is_some_and(Q::is_positive),
        "cheap unbounded Coinbase CDE Future must certify positive CredalGrowth BuyLong end-to-end"
    );
    let fut_overpriced =
        decide_case("coinbase", &fut_key, &future_award, &fut_laws, Q::from_u64(50_000), None);
    assert!(fut_overpriced.changed.is_empty(), "overpriced Coinbase CDE Future must hold");
}
