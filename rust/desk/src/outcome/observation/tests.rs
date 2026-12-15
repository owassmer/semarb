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
    assert_eq!(program.places, Some(2));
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
    )).unwrap();
    let instruments = intake::declared_codecs().unwrap().decode(
        "coinbase", "rest/product", "", 1, &serde_json::to_vec(&product["payload"]).unwrap()
    ).unwrap();
    for event in events.iter().chain(&instruments) {
        if let Event::ListingDeclared {
            listing, params, legs, ..
        } = event
        {
            head.public.declare_listing(listing, params, !legs.is_empty());
        }
    }
}

fn series_index(head: &Head) -> drivers::hypothesis::SeriesIndex {
    drivers::hypothesis::SeriesIndex::build(&head.paths, &head.units, &head.agreement)
}

#[test]
fn unrounded_means_bind_each_recorded_index_without_inventing_quantization() {
    // 0501Z ledger 14, one contract per distinct secondary clause.
    // The four CF publisher messages are from ledger 0.
    let markets: Vec<serde_json::Value> =
        serde_json::from_str(include_str!("tests/crypto_average.json")).unwrap();
    let codecs = intake::declared_codecs().unwrap();
    let mut head = Head::new(&risk());
    for (market, (id, ms, value)) in markets.iter().zip([
        ("SOLUSD_RTI", 1_797_310_897_400_i64, "55.48"),
        ("HYPEUSD_RTI", 1_797_310_898_000, "60.4442"),
        ("ETHUSD_RTI", 1_797_310_897_400, "1380.62"),
        ("BRTI", 1_797_310_897_400, "44750.83"),
    ]) {
        let data = serde_json::json!({"type":"value","time":ms,"id":id,"value":value});
        let frame = serde_json::json!({"type":"cfbenchmarks_value_5hz","msg":{"data":data.to_string()}});
        for tick in codecs.decode("kalshi", "ws/v2", "", 1, &serde_json::to_vec(&frame).unwrap()).unwrap() {
            head.observe(&tick).unwrap();
        }
        let listing = kalshi_listing(market);
        let idx = series_index(&head);
        let read = drivers::hypothesis::read(&listing, &idx, true, None).unwrap();
        assert_eq!(read.fixing.series.id, id);
        let program = Program::of(&read.fixing).unwrap();
        assert_eq!(program.places, None);
        let law = head.law(&read.fixing, &instant(ms)).unwrap().law;
        let strike = intake::forecast::number(&market["floor_strike"].to_string()).unwrap();
        assert!(law.boundary(&strike, true).unwrap() == strike);
        // Adversarial: without a venue-declared measured award or with an unknown publisher, fail closed.
        assert!(drivers::hypothesis::read(&listing, &idx, false, None).is_none());
        let mut changed = market.clone();
        changed["rules_primary"] = market["rules_primary"]
            .as_str()
            .unwrap()
            .replace("CF Benchmarks", "Unknown Issuer")
            .into();
        changed["rules_secondary"] = market["rules_secondary"]
            .as_str()
            .unwrap()
            .replace("CF Benchmarks", "Unknown Issuer")
            .into();
        assert!(drivers::hypothesis::read(&kalshi_listing(&changed), &idx, true, None).is_none());
    }
}

#[test]
fn fx_midpoint_uses_the_stated_publisher_instant_and_strict_award() {
    // Kalshi 0501Z ledger 14 market fields and receipt 12001 CAD publication.
    let raw: serde_json::Value = serde_json::from_str(include_str!("tests/pyth_fx.json")).unwrap();
    let codecs = intake::declared_codecs().unwrap();
    let listing = kalshi_listing(&raw);
    let mut head = Head::new(&risk());
    assert!(drivers::hypothesis::read(&listing, &series_index(&head), true, None).is_none());
    let binary = include_bytes!("../../../../codec/tests/fixtures/pyth_cad.sbe");
    let ticks = codecs.decode("kalshi", "ws/v2", "", 1, binary).unwrap();
    for tick in &ticks {
        head.observe(tick).unwrap();
    }
    let idx = series_index(&head);
    let prediction = drivers::hypothesis::read(&listing, &idx, true, None).unwrap();
    let program = Program::of(&prediction.fixing).unwrap();
    assert_eq!(program.window(), vec![1801233000000]);
    assert_eq!(program.places, None);
    let terms = intake::terms::declared_terms().unwrap();
    let spec = terms.iter().find_map(|event| {
        let Event::VenueTermDeclared(term) = event else { return None };
        let view::terms::VenueTermRule::ContractSpec(spec) = &term.rule else { return None };
        (term.id == "kalshi.strike_greater").then_some(spec)
    }).unwrap();
    let award = spec.award(&listing).unwrap().unwrap();
    let key = scoped_key(listing.agreement.id());
    let bound = pricing::bind(&key, Some(&award), &[], Some(&prediction.fixing)).unwrap();
    assert!(bound.regions.knots == vec![intake::forecast::number("1.4125").unwrap()]);
    assert!(bound.regions.cells[1][0] == Some(Resolution::Determined(Q::zero())));
    assert!(bound.regions.cells[2][0] == Some(Resolution::Determined(Q::one())));
    let Event::StreamTick { valid_at: Some(at), .. } = &ticks[0] else { panic!() };
    let law = head.law(bound.fixing, at).unwrap();
    assert_eq!(law.law.reference, 1.44304);
    assert_eq!(law.law.n_observed, 0);
    for (field, from, to) in [
        ("rules_secondary", "FX.USD/CAD", "FX.CAD/USD"),
        ("rules_secondary", "Pyth", "Other"),
    ] {
        let mut changed = raw.clone();
        changed[field] = raw[field].as_str().unwrap().replace(from, to).into();
        if field == "rules_secondary" && from == "Pyth" {
            changed["rules_primary"] = raw["rules_primary"].as_str().unwrap().replace("Pyth", "Other").into();
        }
        assert!(drivers::hypothesis::read(&kalshi_listing(&changed), &idx, true, None).is_none());
    }
}

#[test]
fn first_publication_prices_and_leads_are_conditional_on_the_recorded_book() {
    let file=rows();
    let first=&file[0];
    let mut head=fed(&file[..1],None,None);
    declare_brti_alias(&mut head);
    let end=first.ms+61_000;
    let calibrated=head.law(&fixing(end),&instant(first.ms)).unwrap();
    assert_eq!((calibrated.agreement.trials,calibrated.stratum.trials),(0,0));
    let (lo,hi)=calibrated.below(&first.value,true).unwrap();
    assert!(lo.is_positive() && hi.compare(&Q::one())==exact::num::Cmp::Less);
    assert!(drivers::measurement_error(1,1)>drivers::measurement_error(0,0));
    let mut folded=view::Folded::default();
    let data=include_bytes!("../../../../../rows/evidence/fixtures/coinbase/ws_l2_snapshot_spot.json");
    let mut events=intake::declared_codecs().unwrap().decode("coinbase","ws/advanced","",1,data).unwrap();
    let t=view::Stamp{wall_ns:u64::try_from(first.ms).unwrap()*1_000_000,monotonic_ns:7};
    for event in &events {folded.apply(1,t,event)}
    head.public.record(&folded,&[spot(first.ms,&first.value)],2,t,&head.paths,&head.units).unwrap();
    let market=head.public.at(&folded,&head.units);
    let levels=(calibrated.law.reference,calibrated.law.reference);
    assert!(market.price(&brti(),&calibrated.law,levels).guards.is_empty());
    let derive=|book:&view::Folded|head.public.at(book,&head.units).price(&brti(),&calibrated.law,levels);
    // The same public BTC-USD ladder after a parallel move. The counterfactual
    // movement is measured relative to its own book at publisher receipt.
    for event in &mut events {
        if let Event::BookSnapshot{bids,asks,..}=event {
            for level in bids.iter_mut().chain(asks){
                level.price=level.price.add(&Q::from_u64(50));
            }
        }
        folded.apply(3,t,event);
    }
    let price=derive(&folded);
    assert!(price.engines.contains("coinbase lead"));
    assert_eq!(price.guards.len(),1);
    let strike=calibrated.law.reference;
    assert!(price.model.unwrap().cdf(strike).0<calibrated.law.band(strike).0);
    let mut closed=calibrated.law.clone();
    closed.n_observed=closed.n_window;
    assert!(head.public.at(&folded,&head.units).price(&brti(),&closed,levels).guards.is_empty());
}

#[test]
fn aave_lead_uses_its_own_quote_basis_and_publisher() {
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
        let ticks = codecs.decode("okx", "rest/tickers_spot", "", 1, &bytes).unwrap();
        for tick in &ticks {
            state.apply(seq, view::Stamp { wall_ns: time * 1_000_000, monotonic_ns: seq }, tick);
        }
    };
    apply(&mut folded, 1, 1_797_310_897_075, "0.515", "0.643144");
    let stamp = view::Stamp { wall_ns: 1_797_310_898_000_000_000, monotonic_ns: 2 };
    head.public.record(&folded, &events, 2, stamp, &head.paths, &head.units).unwrap();
    let levels = (law.reference, law.reference);
    assert!(head.public.at(&folded, &head.units).price(&series, &law, levels).model.is_none());
    apply(&mut folded, 3, 1_797_310_902_869, "2.487968", "0.641907");
    let market = head.public.at(&folded, &head.units);
    let price = market.price(&series, &law, levels);
    assert!(price.engines.contains("okx lead"));
    // The bid and ask are unchanged. Reusing a USDT level as USD shifts both endpoints.
    let basis = 85.45 / law.reference;
    let expected = super::super::upstream::Lognormal::new(
        (
            law.reference.midpoint(85.44 / basis * (-0.0003_f64).exp()),
            law.reference.midpoint(85.46 / basis * 0.0003_f64.exp()),
        ),
        (law.s2_lo, law.s2_hi),
    ).unwrap().cdf(law.reference);
    let actual = price.model.unwrap().cdf(law.reference);
    assert!((expected.0 - actual.0).abs() < 1e-10 && (expected.1 - actual.1).abs() < 1e-10);
    let mut other = series;
    other.publisher.1 = b"pyth".to_vec();
    assert!(market.price(&other, &law, levels).model.is_none());
}

#[test]
fn each_spot_publication_updates_the_lead_from_the_benchmark_instant() {
    use intake::markets::Markets;
    use tape::shm::{
        cells::{CellBook, Cells, SeriesValue},
        changes::{Change, Level, Made, Top, Value},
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
        let top = Top {
            epoch: book.epoch,
            held: true,
            bid: Some(bid),
            ask: Some(ask),
        };
        cells
            .changes()
            .publish(
                made(receipt),
                &[Change::Book {
                    slot,
                    cell_seq,
                    top,
                }],
            )
            .unwrap();
    };
    let mut head = Head::new(&risk());
    declare_brti_alias(&mut head);
    let mut folded = view::Folded::default();
    book(1, 0);
    let applied = head
        .overlay(&mut folded.market, &mut stream, |_| {})
        .unwrap();
    assert_eq!((applied.receipts, applied.books), (1, 1));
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
    assert_eq!((applied.receipts, applied.books), (1, 0));
    let law = head
        .law(&fixing(sample.ms + 61_000), &instant(sample.ms))
        .unwrap()
        .law;
    let at = (law.reference, law.reference);
    book(3, 50);
    let applied = head
        .overlay(&mut folded.market, &mut stream, |_| {})
        .unwrap();
    assert_eq!((applied.receipts, applied.books), (1, 1));
    let change = head.public.at(&folded, &head.units).price(&brti(), &law, at);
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
        assert_eq!(summary.receipts, 1);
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
fn touch_rules_read_the_side_of_the_issuer_threshold() {
    // Public markets extracted from 0043Z receipt 2187, rest/events_open.
    let markets:serde_json::Value = serde_json::from_str(include_str!("tests/one_touch.json")).unwrap();
    let payload = serde_json::json!({"events":[{"markets":markets}]});
    let events = intake::declared_codecs().unwrap().decode(
        "polymarket-us", "rest/events", "", 1, &serde_json::to_vec(&payload).unwrap(),
    ).unwrap();
    let mut folded = view::Folded::default();
    for event in &events {
        folded.apply(1, view::Stamp { wall_ns:1, monotonic_ns:1 }, event);
    }
    let file = rows();
    let head = fed(&file[..100], None, None);
    let listings = folded.resolved_listings();
    assert_eq!(listings.len(), 4);
    for listing in listings {
        let idx = series_index(&head);
        let rule = drivers::hypothesis::read(&listing, &idx, false, Some(&Q::one())).unwrap();
        let (up, start) = rule.running_maximum.unwrap();
        assert!(start < file[0].ms);
        let regions = rule.regions.unwrap();
        assert_eq!(regions.knots.len(), 1);
        let strike = &regions.knots[0];
        let pays = |i:usize| regions.cells[i] == vec![Some(Resolution::Determined(Q::one()))];
        assert_eq!(up, *strike != Q::from_u64(40_000));
        assert_eq!((pays(0),pays(1),pays(2)), (!up, true, up));
        let mut altered = listing.clone();
        altered.params.retain(|p| p.quantity.id().code() != b"window_start");
        assert!(drivers::hypothesis::read(&altered, &idx, false, Some(&Q::one())).is_none());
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
        forecast.statistic = statistic::Statistic::at(path, &forecast.law, at, 12, Some((up,first))).unwrap();
        let (lo,hi) = forecast.recorded_below(strike,true).unwrap();
        assert!(lo==expected && hi==expected);
        let late = statistic::Statistic::at(path, &forecast.law, at, 12, Some((up,file[514].ms))).unwrap();
        assert!(late.crossed(strike,None).is_none());
        let early = statistic::Statistic::at(path, &forecast.law, file[100].ms, 12, Some((up,first))).unwrap();
        assert!(early.crossed(strike,None).is_none());
    }
    let end = Program::of(&fixing(at+1000)).unwrap();
    let completed = Law::at(&end,path,at).unwrap();
    let full = statistic::Statistic::at(path, &completed, at, 12, Some((true,first))).unwrap();
    let maximum = full.exact(&completed).unwrap().unwrap();
    assert!(maximum.mul(&Q::from_u64(3600))==Q::from_u64(170_125_331));
    assert_eq!(full.crossed(&maximum, Some(true)), Some(false));
    assert_eq!(full.crossed(&maximum, Some(false)), None);
    assert_eq!(full.crossed(&maximum, None), None);
    let mut gap = fed(&file[168..228],Some(file[190].ms),None);
    let path = gap.paths.get_mut(&brti()).unwrap();
    let absent = statistic::Statistic::at(path, &forecast.law, at, 12, Some((true,first))).unwrap();
    assert!(absent.crossed(&high,None).is_none());
    path.note(file[190].ms, &file[190].value);
    let repaired = statistic::Statistic::at(path, &forecast.law, at, 12, Some((true,first))).unwrap();
    assert_eq!(repaired.crossed(&high,None),Some(false));

    // Same publication times, different suffixes from a shared decision snapshot.
    let original = fed(&file[..100],None,None);
    let mut fork = original.snapshot();
    let mut original = original;
    for row in &file[100..228] {
        original.observe(&spot(row.ms,&row.value)).unwrap();
        fork.observe(&spot(row.ms,&file[0].value)).unwrap();
    }
    for (branch, hit) in [(&original,Some(false)), (&fork,None), (&original,Some(false))] {
        let stat = statistic::Statistic::at(&branch.paths[&brti()], &forecast.law, at, 12, Some((true,first))).unwrap();
        assert_eq!(stat.crossed(&high,None),hit);
    }
}

#[test]
fn recorded_range_terms_use_trimmed_terminal_values_and_the_native_scale() {
    let fixture:serde_json::Value=serde_json::from_slice(include_bytes!(
        "../../../../../rows/evidence/fixtures/polymarket-us/catalog/rest_events_price_range.json"
    )).unwrap();
    let events=intake::declared_codecs().unwrap().decode("polymarket-us","rest/events","",1,
        &serde_json::to_vec(&fixture["payload"]).unwrap()).unwrap();
    let mut folded=view::Folded::default();
    for event in &events {
        folded.apply(1,view::Stamp{wall_ns:1,monotonic_ns:1},event);
    }
    let file=rows();
    let mut head=fed(&file[..=100],None,None);
    let scale=Q::from_u64(10);
    let markets=fixture["payload"]["events"][0]["markets"].as_array().unwrap();
    assert_eq!(folded.resolved_listings().len(),markets.len());
    let mut joint=Joint::default();
    let idx = series_index(&head);
    for listing in folded.resolved_listings() {
        let prediction=drivers::hypothesis::read(&listing,&idx,false,Some(&scale)).unwrap();
        let at=file[100].ms;
        let mut forecast=head.law(&prediction.fixing,&instant(at)).unwrap();
        forecast.statistic=statistic::Statistic::at(&head.paths[&brti()],&forecast.law,at,12,None).unwrap();
        let listing_key=view::scoped_key(listing.agreement.id());
        forecast.inferred_schedule=Some(("polymarket-us".into(),listing_key.0.clone()));
        joint.add(brti(),forecast,&["polymarket-us".into()],listing_key,prediction.regions.unwrap(),0.0);
    }
    let mut joint_laws=Vec::new();
    joint.extend(&mut joint_laws,|reason|panic!("joint bucket refusal {reason}"));
    assert!(!joint_laws.is_empty());
    assert!(joint_laws.iter().all(|law| matches!(law,CredalLaw::World{at,..} if at.len()==markets.len())));
    let native=exact::name::Agreement::of(Scoped::of(b"polymarket-us market",
        markets[0]["slug"].as_str().unwrap().as_bytes()));
    let listing=folded.listing(&native).unwrap();
    let rule=drivers::hypothesis::read(&listing,&idx,false,Some(&scale)).expect("recorded bucket");
    assert_eq!((rule.tail,rule.running_maximum),(0,None));
    let regions=rule.regions.unwrap();
    assert!(regions.knots==vec![Q::from_u64(45000),intake::forecast::number("49999.99").unwrap()]);
    assert!(regions.cells[2]==vec![Some(Resolution::Determined(scale.clone()))]);
    let at=file[100].ms;
    let mut calibrated=head.law(&rule.fixing,&instant(at)).unwrap();
    let path=&head.paths[&brti()];
    calibrated.statistic=statistic::Statistic::at(path,&calibrated.law,at,12,None).unwrap();
    let bounds=region_resolution_bounds(&regions,&calibrated,drivers::SCHEDULE_RISK).unwrap();
    assert!(bounds.iter().any(|(_, (lo,hi))|lo.is_positive()||*hi!=Q::one()));
    let mut altered=listing.clone();
    altered.params.retain(|p|p.quantity.id().code()!=b"range_upper");
    assert!(drivers::hypothesis::read(&altered,&idx,false,Some(&scale)).is_none());

    let end=Program::of(&fixing(at)).unwrap();
    let mut sorted:Vec<_>=end.window().iter().map(|ms|path.value(*ms).unwrap()).collect();
    sorted.sort_by(|a,b|q_f64(a).total_cmp(&q_f64(b)));
    let expected=sorted[12..48].iter().fold(Q::zero(),|sum,v|sum.add(v))
        .over(Sign::Pos,&PosQ::whole(PosMag::from_u64(36).unwrap()));
    let final_window=Law::at(&end,path,at).unwrap();
    let trimmed=statistic::Statistic::at(path,&final_window,at,12,None).unwrap();
    assert!(trimmed.exact(&final_window).unwrap()==Some(expected));
    let earlier=at-30_000;
    let partial=Law::at(&end,path,earlier).unwrap();
    let map=statistic::Statistic::at(path,&partial,earlier,12,None).unwrap();
    let mut prev=0.0;
    for value in sorted {
        let (low,high)=map.forecast(&partial,None,q_f64(value)).unwrap();
        assert!(prev<=low && low<=high && high<=1.0);
        prev=low;
    }
}

#[test]
fn trimmed_publication_guard_tracks_the_native_scale_and_the_actual_clock() {
    let file = rows();
    let row = &file[80];
    let mut head = fed(&file[..=80], None, None);
    let law = head
        .law(&fixing(row.ms + 61_000), &instant(row.ms))
        .unwrap()
        .law;
    let path = &head.paths[&brti()];
    let mut folded = view::Folded::default();
    assert!(regions::publication(&folded.market, &brti(), path, &law).is_err());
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
    let guard = regions::publication(&folded.market, &brti(), path, &law).unwrap();
    assert!(guard.low == Some(cents) && guard.high == guard.low);
    folded.apply(
        2,
        view::Stamp {
            wall_ns: 2,
            monotonic_ns: 2,
        },
        &spot(file[81].ms, &file[81].value),
    );
    assert!(regions::publication(&folded.market, &brti(), path, &law).is_err());
}

#[test]
fn recorded_price_to_beat_uses_the_published_start_and_pays_up_at_equality() {
    // 0043Z rest/events_open, 104833 and 118231.
    let markets: serde_json::Value =
        serde_json::from_str(include_str!("tests/settlement.json")).unwrap();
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
    let head = fed(&rows()[..100], None, None);
    let listings = folded.resolved_listings();
    assert_eq!(listings.len(), 2);
    let idx = series_index(&head);
    for mut listing in listings {
        let rule = drivers::hypothesis::read(&listing, &idx, false, Some(&Q::one())).unwrap();
        let regions = rule.regions.unwrap();
        let relative = listing
            .params
            .iter()
            .any(|p| p.quantity.id().code() == b"price_to_beat");
        let strike = if relative { "46331.30" } else { "36000" };
        assert!(regions.knots == [intake::forecast::number(strike).unwrap()]);
        for (i, q) in [Q::zero(), Q::one(), Q::one()].into_iter().enumerate() {
            assert!(regions.cells[i] == [Some(Resolution::Determined(q))]);
        }
        listing
            .params
            .retain(|p| !matches!(p.quantity.id().code(), b"price_to_beat" | b"strike"));
        assert!(drivers::hypothesis::read(&listing, &idx, false, Some(&Q::one())).is_none());
    }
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
    let tick:serde_json::Value=serde_json::from_slice(include_bytes!(
        "../../../../../rows/evidence/fixtures/deribit/ws_ticker_option.json"
    )).unwrap();
    let data=&tick["payload"]["params"]["data"];
    // Fields of BTC-15DEC26-46500-C on tape-0043Z, receipt 5486, instrument 750278.
    let listed=serde_json::json!({"jsonrpc":"2.0","id":1,"result":[{
        "state":"open","price_index":"btc_usd","kind":"option",
        "instrument_name":"BTC-15DEC26-46500-C","expiration_timestamp":1797321600000_u64,
        "strike":46500,"option_type":"call","base_currency":"BTC","counter_currency":"USD",
        "quote_currency":"BTC","contract_size":1,"min_trade_amount":0.1,"tick_size":0.0001,
        "settlement_currency":"BTC"
    }]});
    let mut folded=view::Folded::default();
    let mut head=Head::new(&risk());
    declare_brti_alias(&mut head);
    let ms=data["timestamp"].as_i64().unwrap();
    let file=rows();
    for row in &file[..4]{head.observe(&spot(row.ms,&row.value)).unwrap();}
    let stamp=view::Stamp{wall_ns:u64::try_from(ms).unwrap()*1_000_000,monotonic_ns:15};
    for (seq,channel,frame) in [(1,"ws/api/v2",&tick["payload"]),(2,"rest/instruments_btc",&listed)] {
        let records=intake::declared_codecs().unwrap().decode("deribit",channel,"",1,&serde_json::to_vec(frame).unwrap()).unwrap();
        for event in &records {folded.apply(seq,stamp,event);}
        let law=head.law(&fixing(ms+60_000),&instant(ms)).unwrap();
        let price=head.public.at(&folded,&head.units).price(&brti(),&law.law,(46_500.0,46_500.0));
        if seq==1 {
            assert!(price.model.is_none(),"a contract code is no listing");
        } else {
            assert!(price.model.is_some());
            assert_eq!(price.guards.len(),4);
            let mark=price.guards.iter().find(|guard|matches!(&guard.source,
                view::GuardSource::Stream{quantity,..} if quantity.id().registry()==b"deribit mark iv"
            )).expect("IV guard");
            assert!(mark.low==Some(intake::forecast::number("0.5737").unwrap()));
            let raw = folded.market.stream_ticks().values().find(|t|
                t.quantity.id().registry()==b"deribit mark iv").unwrap();
            assert!(raw.unit.quantity(&raw.value)==intake::forecast::number("0.5737").unwrap());
            assert!(mark.low==mark.high);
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
    let span = CoordSpan::new("test".into(), ByteSpan { start: 0, end: 1 }).unwrap();
    let mut bin_claim = LoweredClaim {
        claim: ClaimKey {
            registry: "kalshi market".into(),
            code: "KXBTCD-TEST-BIN".into(),
        },
        clause: ClauseId::new("test".into(), ByteSpan { start: 0, end: 1 }).unwrap(),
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
        clause: ClauseId::new("test".into(), ByteSpan { start: 0, end: 1 }).unwrap(),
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
    };
    let range_regions = evaluate_claim_regions(&range_claim)
        .expect("eval range")
        .expect("piecewise constant");
    assert_eq!(range_regions.knots.len(), 2);
    let at_ms = end - 12_000;
    let path = &head.paths[&brti()];
    let branches = regions::compile(path, &brti(), &calibrated.law, &range_regions, at_ms, &PosQ::one()).unwrap();
    assert_eq!(branches.len(), 3);
    assert_eq!(branches[1].next_sample_ms, at_ms + 1000);
    let paid = &branches[1];
    assert!(paid.contains(&paid.reference));
    assert!(paid.resolution == Resolution::Determined(Q::one()));
    let sum = calibrated.law.program.window().into_iter().filter(|s| *s <= at_ms)
        .fold(Q::zero(), |s, t| s.add(path.value(t).unwrap()));
    let left = calibrated.law.n_window - calibrated.law.n_observed;
    let edge = |k: &Q| calibrated.law.boundary(k, true).unwrap()
        .mul(&Q::from_u64(calibrated.law.n_window)).sub(&sum)
        .over(Sign::Pos, &PosQ::whole(PosMag::from_u64(left).unwrap()));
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
    joint.add(brti(), calibrated.clone(), std::slice::from_ref(&origin), key.clone(),
        evaluate_claim_regions(&range_claim).unwrap().unwrap(), 0.0);
    let other = (key.0.clone(), b"threshold".to_vec());
    joint.add(brti(), calibrated.clone(), std::slice::from_ref(&origin), other.clone(),
        evaluate_claim_regions(&bin_claim).unwrap().unwrap(), 0.0);
    let scale = PosQ::whole(PosMag::from_u64(100).unwrap());
    let wire = regions::compile(path, &brti(), &calibrated.law, &range_regions, at_ms, &scale).unwrap();
    let issued = view::Stamp { wall_ns: u64::try_from(at_ms).unwrap() * 1_000_000, monotonic_ns: 1234 };
    let scales = BTreeMap::from([(brti(), scale)]);
    let fixings = Fixings::from([((origin.clone(), key.clone()), wire)]);
    let issue = |bound| joint.conditional(&fixings, &scales, issued, bound, |_| {});
    assert!(issue(None).is_empty());
    assert!(issue(Some(1_000_000_000)).is_empty());
    let future = issue(Some(123));
    assert_eq!(future.len(), 2);
    for branch in future {
        assert_eq!(branch.valid_until_ns, issued.monotonic_ns + 1_000_000_000 - 124);
        assert_eq!(branch.claims, [(origin.clone(), key.clone()), (origin.clone(), other.clone())]);
        assert!(branch.credal.laws.iter().any(|law| matches!(law, CredalLaw::World {at, ..} if at.len()==2)));
        assert!(fixings.values().flatten().any(|r| r.guard == branch.guards[0] && !r.contains(&r.reference)));
    }
    let mut unrounded = calibrated.law.clone();
    unrounded.program.places = None;
    let raw = regions::compile(path, &brti(), &unrounded, &range_regions, at_ms, &PosQ::one()).unwrap();
    assert!(raw[1].contains(raw[1].guard.low.as_ref().unwrap()));
    assert!(!raw[0].contains(raw[1].guard.low.as_ref().unwrap()));
    assert!(!raw[1].contains(raw[2].guard.low.as_ref().unwrap()));
    assert!(raw[2].contains(raw[2].guard.low.as_ref().unwrap()));
    let range_bounds = region_resolution_bounds(&range_regions, &calibrated, 0.0).expect("bounds");
    let yes_range = range_bounds
        .iter()
        .find(|(r, _)| *r == Resolution::Determined(Q::one()))
        .expect("yes range");
    let (_, left_hi) = calibrated.recorded_below(&range_regions.knots[0], true).unwrap();
    let (right_lo, _) = calibrated.recorded_below(&range_regions.knots[1], true).unwrap();
    let measured = up(calibrated.measurement());
    let one_sided = Q::one().sub(&left_hi).sub(&measured).max(&Q::zero());
    assert!(yes_bin.1.0 == one_sided);
    let arbitrary = calibrated.arbitrary_mass();
    assert!(arbitrary.is_positive());
    let independent = right_lo.sub(&left_hi).sub(&measured);
    assert!(yes_range.1.0 == independent.add(&arbitrary));
    assert!(yes_range.1.0.compare(&yes_bin.1.0) != Cmp::Greater);
    assert!(
        q_f64(&yes_range.1 .0) > 0.5 && q_f64(&yes_range.1 .1) <= 1.0,
        "range bucket around spot should have strong lower bound: [{}, {}]",
        q_f64(&yes_range.1 .0),
        q_f64(&yes_range.1 .1)
    );
    // Same measured window through both compiled programs. Only a common draw can
    // satisfy both; drawing separately would manufacture the impossible (0,1) pair.
    let mut joint = Joint::default();
    let binary = claim_key(&bin_claim.claim);
    let range = claim_key(&range_claim.claim);
    joint.add(brti(),calibrated.clone(),&["kalshi".into()],binary.clone(),bin_regions,0.0);
    joint.add(brti(),calibrated.clone(),&["kalshi".into()],range.clone(),range_regions,0.0);
    let mut laws=Vec::new();
    joint.extend(&mut laws,|reason|panic!("{reason}"));
    let one=Resolution::Determined(Q::one());
    let mut found=false;
    for law in laws {
        let CredalLaw::World {at,lower,upper} = law else {panic!("world law")};
        assert_eq!(at.len(),2);
        assert!(at[0].1==binary && at[1].1==range);
        assert!(lower.compare(&upper)!=Cmp::Greater);
        if at[1].2==one {
            assert!(at[0].2==one);
            assert!(lower==yes_range.1.0);
            found=true;
        }
    }
    assert!(found);
    // A different end time is NOT a common draw, even on the same publisher's series.
    let other = head.law(&fixing(end+1000),&instant(end-12_000)).expect("next window");
    let mut separate=Joint::default();
    separate.add(brti(),calibrated,&["kalshi".into()],binary,evaluate_claim_regions(&bin_claim).unwrap().unwrap(),0.0);
    separate.add(brti(),other,&["kalshi".into()],range,evaluate_claim_regions(&range_claim).unwrap().unwrap(),0.0);
    let mut laws = Vec::new();
    separate.extend(&mut laws,|reason|panic!("{reason}"));
    assert!(laws.is_empty());
    check_declared_strike(&mut bin_claim);
}

/// A captured listing and its actual strike declaration. The filing supplies the three
/// award cells, including equality. It does not itself establish a publisher.
fn check_declared_strike(claim: &mut LoweredClaim) {
    use reading::semantic::observed::ReadFixing;
    use view::terms::VenueTermRule;

    let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../../../rows/evidence/fixtures/kalshi/catalog/rest_market_binary_strike.json"
    )).unwrap();
    let payload = &fixture["payload"];
    let market = &payload["markets"][0];
    let mut view = view::Folded::default();
    for (i, event) in intake::declared_codecs().unwrap().decode(
        "kalshi", "rest/markets", "", 1, &serde_json::to_vec(payload).unwrap(),
    ).unwrap().iter().enumerate() {
        let seq = u64::try_from(i).unwrap();
        view.apply(seq, view::Stamp { wall_ns: seq, monotonic_ns: seq }, event);
    }
    let listing = view.resolved_listing_by_code("kalshi", market["ticker"].as_str().unwrap()).unwrap();
    let key = scoped_key(listing.agreement.id());
    let spec = intake::terms::declared_terms().unwrap().iter().find_map(|event| {
        let Event::VenueTermDeclared(term) = event else { return None };
        let VenueTermRule::ContractSpec(spec) = &term.rule else { return None };
        (term.id == "kalshi.strike_greater_or_equal").then_some(spec)
    }).unwrap();
    let mut award = spec.award(&listing).unwrap().unwrap();
    let k = intake::forecast::number(&market["floor_strike"].to_string()).unwrap();
    claim.claim.registry = String::from_utf8(key.0.clone()).unwrap();
    claim.claim.code = String::from_utf8(key.1.clone()).unwrap();
    claim.programs.clear();
    assert!(pricing::bind(&key, Some(&award), &[claim], None).is_err());
    let file = rows();
    let recorded = fed(&file[..1], None, None);
    let idx = series_index(&recorded);
    let prediction=drivers::hypothesis::read(&listing,&idx,true,None).expect("stated sampling rule");
    let predicted=pricing::bind(&key,Some(&award),&[claim],Some(&prediction.fixing)).unwrap();
    assert!(predicted.regions.knots==vec![k.clone()]);
    let schedule=Program::of(predicted.fixing).unwrap();
    assert_eq!(schedule.places,Some(2));
    let mut missing=listing.clone();
    missing.params.retain(|p| !matches!(p.quantity.id().code(), b"primary rules" | b"secondary rules"));
    assert!(drivers::hypothesis::read(&missing,&idx,true,None).is_none());
    let read = ReadFixing {
        fixing: fixing(file[2000].ms),
        basis: Some(WallAuthority::VenueEnforced { source: market["rules_primary"].as_str().unwrap().into() }),
    };
    claim.observation_term = Some(read);
    let price = pricing::bind(&key, Some(&award), &[claim],None).unwrap();
    assert!(price.regions.knots == vec![k.clone()]);
    for (i, value) in [k.sub(&Q::one()), k.clone(), k.add(&Q::one())].iter().enumerate() {
        let actual = award.normal.amount(value);
        assert!(price.regions.cells[i] == vec![Some(Resolution::Determined(actual))]);
    }
    assert!(price.regions.cells[1] == vec![Some(Resolution::Determined(Q::one()))]);
    assert!(pricing::bind(&(key.0, Vec::new()), Some(&award), &[claim],None).is_err());
    // The two recorded dates differ. Use the recorded path as a stress of this payoff,
    // never as the Dec 7 outcome.
    let calibrated = fed(&file, None, None).law(price.fixing, &instant(file[2000].ms)).unwrap();
    let lower = |r: &ClaimRegions| {
        region_resolution_bounds(r, &calibrated, 0.0).unwrap().into_iter()
            .find(|(r, _)| *r == Resolution::Determined(Q::zero())).unwrap().1.0
    };
    assert!(lower(&price.regions).is_positive());
    award.determination = Some((Q::zero(), Q::one()));
    let key = scoped_key(listing.agreement.id());
    let open = pricing::bind(&key, Some(&award), &[claim],None).unwrap();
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
fn open_universe_metadata_links_pyth_equities_metals_and_kalshi_margin_zero_tables() {
    let codecs = intake::declared_codecs().unwrap();
    let mut head = Head::new(&risk());
    let mut folded = view::Folded::default();
    let ms = 1_797_310_898_000_i64;
    let stamp = |seq: u64| view::Stamp {
        wall_ns: u64::try_from(ms).unwrap() * 1_000_000 + seq,
        monotonic_ns: seq,
    };
    // 1. Live Pyth Equity & Metals ticks (declared relay units, zero hardcoded table).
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
            .decode("kalshi", "ws/v2", "", 1, &serde_json::to_vec(&frame).unwrap())
            .unwrap();
        for ev in &events {
            head.observe(ev).unwrap();
        }
    }
    // 2. Live kalshi-margin perps (AAPL by base symbol, AL3M by exact Pyth series id) + OKX XAU swap.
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
            .decode("kalshi", "ws/v2", "", 1, &serde_json::to_vec(&frame).unwrap())
            .unwrap();
        head.public
            .record(&folded, &events, seq, stamp(seq), &head.paths, &head.units)
            .unwrap();
    }
    // Now move all three predictor books UP at receipt 9 -> every single one must fire lead pricing!
    let km_up = serde_json::json!({"markets": [
        {"ticker":"KXAAPLPERP","title":"AAPL","asset_class":"Equities","underlying_ticker":"AAPL","contract_size":"0.02","tick_size":"0.0001","minimum_quantity":"0.01","bid":"4.9500","bid_size_fp":"100","ask":"4.9510","ask_size_fp":"100","status":"active"},
        {"ticker":"KXALUMINUMPERP","title":"Aluminum","asset_class":"Metals","underlying_ticker":"Metal.AL3M/USD","contract_size":"0.001","tick_size":"0.0001","minimum_quantity":"1","bid":"2.7000","bid_size_fp":"100","ask":"2.7020","ask_size_fp":"100","status":"active"}
    ]});
    for ev in &codecs
        .decode("kalshi-margin", "rest/margin_markets", "", 1, &serde_json::to_vec(&km_up).unwrap())
        .unwrap()
    {
        folded.apply(9, stamp(9), ev);
    }
    let okx_up = serde_json::json!({"code":"0","data":[{
        "instType":"SWAP","instId":"XAU-USDT-SWAP","last":"3780.5",
        "askPx":"3781.0","askSz":"10","bidPx":"3780.0","bidSz":"10","ts":(ms + 500).to_string()
    }]});
    for ev in &codecs
        .decode("okx", "rest/tickers_swap", "", 1, &serde_json::to_vec(&okx_up).unwrap())
        .unwrap()
    {
        folded.apply(10, stamp(10), ev);
    }
    for (sym, expected_engine) in [
        ("Equity.US.AAPL/USD", "kalshi-margin lead"),
        ("Metal.AL3M/USD", "kalshi-margin lead"),
        ("Metal.XAU/USD", "okx lead"),
    ] {
        let mut f_spec = fixing(ms + 60_000);
        f_spec.series.publisher = (b"publisher".to_vec(), b"pyth".to_vec());
        f_spec.series.id = sym.into();
        let s = Series::of_fixing(&f_spec);
        let law = head.law(&f_spec, &instant(ms)).unwrap().law;
        let market = head.public.at(&folded, &head.units);
        let price = market.price(&s, &law, (law.reference, law.reference));
        assert!(
            price.engines.contains(expected_engine),
            "expected {expected_engine} for {sym}, got {:?}",
            price.engines
        );
        assert!(price.model.unwrap().cdf(law.reference).0 < law.band(law.reference).0);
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
        .decode("coinbase", "rest/products", "", 1, &serde_json::to_vec(&cde_decl).unwrap())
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
    // Feed 12 synchronized 2-second return steps: GOL tracks Metal.Index.1OZGOLD/USD 1:1 with +0.25% carry basis;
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
    for (k, (&dr, &de)) in moves.iter().zip(&fake_moves).enumerate() {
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
            .decode("kalshi", "ws/v2", "", 1, &serde_json::to_vec(&frame).unwrap())
            .unwrap();
        for ev in &ticks {
            head.observe(ev).unwrap();
        }
        head.public
            .record(&folded, &ticks, seq, stamp(ms, seq), &head.paths, &head.units)
            .unwrap();
    }
    let last_ms = base_ms + 11 * 2_000;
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
    let price = head
        .public
        .at(&folded, &head.units)
        .price(&s, &law, (law.reference, law.reference));
    assert!(price.engines.contains("coinbase empirical lead"));
    assert_eq!(price.guards.len(), 1);
    assert!(matches!(
        &price.guards[0].source,
        view::GuardSource::Book { listing, .. } if listing == &cde_id
    ));
    assert!(price.model.unwrap().cdf(law.reference).0 < law.band(law.reference).0);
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
    let opt_id = exact::name::Agreement::of(Scoped::of(b"deribit instrument", b"BTC-15DEC26-46500-C"));
    let perp_id = exact::name::Agreement::of(Scoped::of(b"deribit instrument", b"BTC-PERPETUAL"));
    let usd_id = exact::name::Agreement::of(Scoped::of(b"coinbase product", b"BTC-USD"));
    let eur_id = exact::name::Agreement::of(Scoped::of(b"coinbase product", b"BTC-EUR"));
    let push_book = |folded: &mut view::Folded, head: &mut Head, seq: &mut u64, origin: &str, id: &exact::name::Agreement, bid: &str, ask: &str| {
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
    push_book(&mut folded, &mut head, &mut seq, "deribit", &opt_id, "0.024", "0.026");
    push_book(&mut folded, &mut head, &mut seq, "deribit", &perp_id, "44325", "45675");
    push_book(&mut folded, &mut head, &mut seq, "coinbase", &eur_id, "40990", "41010");
    push_book(&mut folded, &mut head, &mut seq, "coinbase", &usd_id, "44995", "45005");
    seq += 1;
    let tick = spot(ms, &Q::from_u64(45_000));
    head.observe(&tick).unwrap();
    head.public
        .record(&folded, &[tick], seq, stamp(seq), &head.paths, &head.units)
        .unwrap();
    // Move all books after anchor: option jumps 2x, BTC-EUR jumps 10%, wide perp jumps 2%, tight USD stays near 45050.
    push_book(&mut folded, &mut head, &mut seq, "deribit", &opt_id, "0.050", "0.052");
    push_book(&mut folded, &mut head, &mut seq, "coinbase", &eur_id, "45000", "45020");
    push_book(&mut folded, &mut head, &mut seq, "deribit", &perp_id, "45200", "46600");
    push_book(&mut folded, &mut head, &mut seq, "coinbase", &usd_id, "45045", "45055");
    let law = head.law(&fixing(ms + 60_000), &instant(ms)).unwrap().law;
    let price = head
        .public
        .at(&folded, &head.units)
        .price(&brti(), &law, (45_000.0, 45_000.0));
    // Tight BTC-USD must be included; option, BTC-EUR, and 300 bp wide perp must all be excluded from guards!
    assert!(price.engines.contains("coinbase lead"));
    assert!(!price.engines.contains("deribit lead"));
    assert_eq!(price.guards.len(), 1);
    assert!(matches!(
        &price.guards[0].source,
        view::GuardSource::Book { listing, .. } if listing == &usd_id
    ));
}

#[test]
fn percent_encoded_series_settlement_source_binds_child_market_through_parent_inheritance() {
    let codecs = intake::declared_codecs().unwrap();
    let mut head = Head::new(&risk());
    let mut folded = view::Folded::default();
    let ms = 1_797_310_800_000_i64;
    let stamp = |seq: u64| view::Stamp {
        wall_ns: u64::try_from(ms).unwrap() * 1_000_000 + seq * 1_000,
        monotonic_ns: seq,
    };
    let frame = serde_json::json!({
        "type": "pyth_value",
        "msg": { "underlying_ticker": "Metal.Index.1OZGOLD/USD", "value_usd": "3725.50", "source_ts_ms": ms }
    });
    for ev in &codecs
        .decode("kalshi", "ws/v2", "", 1, &serde_json::to_vec(&frame).unwrap())
        .unwrap()
    {
        head.observe(ev).unwrap();
    }
    let series_ag = exact::name::Agreement::of(Scoped::of(b"kalshi series", b"KXGOLD15M"));
    let event_ag = exact::name::Agreement::of(Scoped::of(b"kalshi event", b"KXGOLD15M-26DEC150300"));
    let market_ag = exact::name::Agreement::of(Scoped::of(b"kalshi market", b"KXGOLD15M-26DEC150300-00"));
    let events = vec![
        Event::AgreementTerms {
            agreement: series_ag.clone(),
            params: vec![exact::schema::Param {
                quantity: exact::name::Quantity::of(Scoped::of(b"term", b"settlement_sources")),
                value: exact::schema::ParamValue::Quantity {
                    quantity: exact::name::Quantity::of(Scoped::of(
                        b"settlement source",
                        b"https://app.pyth.com/explore/Metal.Index.1OZGOLD%2FUSD?returnUrl=%2Fexplore%2Fall",
                    )),
                },
            }],
        },
        Event::AgreementTerms {
            agreement: event_ag.clone(),
            params: vec![exact::schema::Param {
                quantity: exact::name::Quantity::of(Scoped::of(b"term", b"series")),
                value: exact::schema::ParamValue::Agreement {
                    agreement: series_ag,
                },
            }],
        },
        Event::ListingDeclared {
            listing: market_ag.clone(),
            constituting_source: exact::name::Source::of(Scoped::of(b"kalshi", b"KXGOLD15M-26DEC150300-00")),
            params: vec![
                exact::schema::Param {
                    quantity: exact::name::Quantity::of(Scoped::of(b"term", b"event")),
                    value: exact::schema::ParamValue::Agreement {
                        agreement: event_ag,
                    },
                },
                exact::schema::Param {
                    quantity: exact::name::Quantity::of(Scoped::of(b"term", b"close time")),
                    value: exact::schema::ParamValue::Instant {
                        value: instant(ms + 900_000),
                    },
                },
            ],
            legs: Vec::new(),
        },
    ];
    for (i, ev) in events.iter().enumerate() {
        let seq = u64::try_from(i + 1).unwrap();
        folded.apply(seq, stamp(seq), ev);
    }
    head.public
        .record(&folded, &events, 3, stamp(3), &head.paths, &head.units)
        .unwrap();
    let market_key = view::scoped_key(market_ag.id());
    assert!(head.public.has_fixing_hint(&market_key));
    let listing = folded.listing(&market_ag).expect("inherited market listing");
    let idx = series_index(&head);
    let pred = drivers::hypothesis::read(&listing, &idx, true, None).expect("bound Pyth gold 15m");
    assert_eq!(pred.fixing.series.id, "Metal.Index.1OZGOLD/USD");
    assert_eq!(pred.fixing.series.publisher.1, b"pyth");
}
