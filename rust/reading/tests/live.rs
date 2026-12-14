//! System One's fold on real settled Kalshi markets, read the way a tape is: the venue's
//! declarations from `rows/sources`, then the venue's own `/markets` reply, each event applied to
//! the view and folded into System One in order.
//!
//! The fixture is 20 settled days of Kalshi series KXHIGHNY, the high temperature in New York
//! City: 120 markets with every field the venue served in its `/markets` replies of 14 December
//! 2026 (`fixtures/kalshi_kxhighny_markets_reply.json`; each market's fields verbatim, the reply
//! re-serialized). Each day lists two tails (greater than, less than) and four two-degree buckets
//! between them, and the venue states the high each day settled on.

use std::collections::{BTreeMap, BTreeSet};

use exact::num::Q;
use reading::semantic::egraph::{Allowed, ClaimKey, LoweredJointRelation, NormativeOutcome, WallAuthority};
use reading::semantic::live::SystemOne;
use reading::semantic::relation::check_factors;
use serde_json::Value;
use view::{Stamp, View};

const REPLY: &str = include_str!("fixtures/kalshi_kxhighny_markets_reply.json");

/// Apply every event of one declared frame to the view, and fold each into System One.
fn frame(view: &mut View, one: &mut SystemOne, origin: &str, channel: &str, bytes: &[u8]) {
    let stamp = Stamp {
        monotonic_ns: view.cut_u64(),
        wall_ns: 1_797_134_400_000_000_000,
    };
    let seq = view.cut_u64();
    for ev in codec::declared_frame(origin, channel, "", 1, bytes).expect("a declared frame") {
        view.apply(seq, stamp, &ev);
        one.apply(view, &ev).expect("the fold takes the event");
    }
}

/// The venue's declarations, then the reply, folded event by event.
fn folded(reply: &[u8]) -> (View, SystemOne) {
    let mut view = View::new();
    let mut one = SystemOne::new("system-one test").expect("a version");
    let dir = codec::terms::locate_sources_dir().expect("rows/sources");
    for f in codec::provenance::load_scoped_bundle(&dir, |_| false)
        .expect("the declarations")
        .frames
    {
        frame(&mut view, &mut one, &f.origin, &f.channel, &f.payload);
    }
    frame(&mut view, &mut one, "kalshi", "rest/markets", reply);
    (view, one)
}

/// What one contract of each market paid, from the reply.
fn paid(reply: &Value) -> BTreeMap<ClaimKey, Q> {
    reply["markets"]
        .as_array()
        .expect("markets")
        .iter()
        .map(|m| {
            (
                ClaimKey {
                    registry: "kalshi market".into(),
                    code: m["ticker"].as_str().expect("ticker").into(),
                },
                reading::quantity::quantity(m["settlement_value_dollars"].as_str().expect("paid"))
                    .expect("a decimal"),
            )
        })
        .collect()
}

fn rows(allowed: &Allowed) -> &[Vec<NormativeOutcome>] {
    match allowed {
        Allowed::Rows(rows) => rows,
        Allowed::Function { .. } => panic!("a factor of rows"),
    }
}

fn shape(lowered: &LoweredJointRelation) -> (Vec<usize>, usize, usize) {
    let mut sizes: Vec<usize> = lowered
        .coordinate_classes
        .values()
        .filter(|m| m.len() > 1)
        .map(BTreeSet::len)
        .collect();
    sizes.sort_unstable();
    (sizes, lowered.factors.len(), lowered.credal_factors.len())
}

/// Every market is read, every determination is a trial, and every construction's programs
/// reproduce every determination of it. A day's four buckets read one observation by their texts
/// alone, certified, and the rows their programs allow never pay two buckets at once; those
/// programs are induced from settlements, so the rows stand in `K`. The tails join the buckets
/// only through the series' settled history, in `K` with its counts. Every factor admits what its
/// markets' determinations realized. Folding again gives the same hypergraph, and folding the
/// finished view whole gives the same relation.
#[test]
fn the_fold_reads_every_settled_market_and_shares_an_observation_only_where_text_or_history_establish_it(
) {
    let (view, one) = folded(REPLY.as_bytes());
    let census = one.census();
    eprintln!("{census:?}");
    assert_eq!(census.listings, 120);
    assert!(census.unread.is_empty(), "{:?}", census.unread);
    assert!(census.untried.is_empty(), "{:?}", census.untried);
    assert_eq!(census.trials, 120);
    assert!(census.unexplained_constructions.is_empty(), "{:?}", census.unexplained_constructions);
    assert_eq!(census.explained_constructions, census.constructions);
    assert_eq!(census.readings, 120);

    let lowered = one.lowered().expect("lowered");
    assert_eq!(lowered.claims.len(), 120);
    let (sizes, certified, credal) = shape(&lowered);
    eprintln!(
        "classes {sizes:?}, certified factors {certified}, credal factors {credal}, unlowered {}",
        lowered.unlowered.len()
    );
    // 20 days, four buckets each, on one certified observation by their texts.
    assert_eq!(sizes, vec![4; 20]);
    // Their programs are induced from the settlements, not compiled from text or declaration, so
    // no factor over them is certified: each stands in `K` with the count its programs reproduce.
    assert_eq!(certified, 0);
    let (buckets, events): (Vec<_>, Vec<_>) = lowered
        .credal_factors
        .iter()
        .partition(|f| f.observation.is_some());
    let zero = NormativeOutcome::Cash(Q::zero());
    let one_dollar = NormativeOutcome::Cash(Q::one());
    let at_most_one = |r: &[Vec<NormativeOutcome>]| {
        r.iter().all(|row| row.iter().filter(|o| **o == one_dollar).count() <= 1)
            && r.iter().any(|row| row.iter().all(|o| *o == zero))
    };
    assert_eq!(buckets.len(), 20);
    for f in &buckets {
        assert_eq!(f.claims.len(), 4);
        assert!(f.authorities.iter().any(|a| matches!(a, WallAuthority::Compiled { .. })));
        assert!(f.authorities.iter().any(|a| matches!(a, WallAuthority::Inferred { .. })));
        assert!(at_most_one(rows(&f.allowed)), "two buckets of one day paying together");
    }
    // The tails join through the settled history: 20 days, 15 settled pairs each, none apart. A
    // tail no settled day paid is left out by name, never stated as never paying.
    assert_eq!(events.len(), 20);
    for f in &events {
        assert!(f.claims.len() == 5 || f.claims.len() == 6, "{}", f.claims.len());
        assert!(f
            .authorities
            .iter()
            .any(|a| matches!(a, WallAuthority::Inferred { disagreements: 0, .. })));
        assert!(at_most_one(rows(&f.allowed)));
    }
    assert!(lowered
        .unlowered
        .iter()
        .all(|(_, why)| *why == reading::semantic::egraph::Unlowered::OneOutcome));
    // D4: every factor admits the row its markets' determinations realized.
    let reply: Value = serde_json::from_str(REPLY).expect("the reply");
    let realized = paid(&reply);
    let held = check_factors(&lowered.credal_factors, &realized);
    assert_eq!((held.checked, held.violations.len()), (40, 0));

    // Replay: the same tape folds to the same hypergraph.
    let (_, again) = folded(REPLY.as_bytes());
    assert_eq!(
        again.graph().canonical_digest().expect("digest"),
        one.graph().canonical_digest().expect("digest")
    );
    // The finished view folded whole is the same relation.
    let mut whole = SystemOne::new("system-one test").expect("a version");
    whole.read_view(&view).expect("the whole view");
    assert_eq!(whole.census().readings, 120);
    assert_eq!(shape(&whole.lowered().expect("lowered")), shape(&lowered));
}

/// Adversarial: one bucket whose settlement contradicts every other bucket's (it says it paid
/// one where the high settled outside it). No program of the search language explains its
/// construction, so none of the buckets is read as a program, no factor over them stands, and the
/// tails are untouched.
#[test]
fn a_settlement_no_program_explains_leaves_its_construction_unread_and_counted() {
    let mut reply: Value = serde_json::from_str(REPLY).expect("the reply");
    let markets = reply["markets"].as_array_mut().expect("markets");
    let bucket = markets
        .iter_mut()
        .find(|m| m["strike_type"] == "between" && m["settlement_value_dollars"] == "0.0000")
        .expect("a bucket that paid nothing");
    bucket["settlement_value_dollars"] = Value::from("1.0000");
    bucket["result"] = Value::from("yes");
    let bytes = serde_json::to_vec(&reply).expect("bytes");
    let (_, one) = folded(&bytes);
    let census = one.census();
    eprintln!("{census:?}");
    assert_eq!(census.unexplained, 80);
    assert_eq!(census.readings, 40);
    let lowered = one.lowered().expect("lowered");
    assert!(lowered.factors.is_empty());
    assert!(lowered.credal_factors.iter().all(|f| f.observation.is_none()));
    assert_eq!(lowered.claims.len(), 40);
}

const LADDER: &str = include_str!("fixtures/kalshi_kxbtcd_event_reply.json");

/// One settled hour of Kalshi series KXBTCD, every field the venue served: 188 markets, each
/// "above" one strike, all on "the simple average of the sixty seconds of CF Benchmarks' Bitcoin
/// Real-Time Index (BRTI) before 12 AM EST ... on Dec 14, 2026". Kalshi's declared strike terms
/// (kalshi.strike_greater: one dollar when the value it settles on exceeds the floor strike)
/// compile each market's program from its declaration, so each is read as that program, certified.
/// Their texts are the same words with only the strike differing, so they read one observation,
/// certified. The ladder's rows are then certified: wherever a strike pays, every lower strike
/// pays. The hour's 188 determinations reproduce every declared program and realize one of those
/// rows.
#[test]
fn an_hours_ladder_on_one_observation_is_certified_by_its_declared_programs() {
    let (_, one) = folded(LADDER.as_bytes());
    let census = one.census();
    eprintln!("{census:?}");
    assert_eq!(census.listings, 188);
    assert_eq!(census.declared_readings, 188);
    assert_eq!(census.contradicted, 0);
    let lowered = one.lowered().expect("lowered");
    let (sizes, certified, _) = shape(&lowered);
    assert_eq!(sizes, vec![188]);
    assert_eq!(certified, 1);
    let f = &lowered.factors[0];
    assert_eq!(f.claims.len(), 188);
    assert!(f.authorities.iter().all(WallAuthority::certified));
    assert!(f
        .authorities
        .iter()
        .any(|a| matches!(a, WallAuthority::VenueEnforced { .. })));
    let reply: Value = serde_json::from_str(LADDER).expect("the reply");
    let strikes: BTreeMap<ClaimKey, Q> = reply["markets"]
        .as_array()
        .expect("markets")
        .iter()
        .map(|m| {
            (
                ClaimKey {
                    registry: "kalshi market".into(),
                    code: m["ticker"].as_str().expect("ticker").into(),
                },
                reading::quantity::quantity(&m["floor_strike"].to_string()).expect("a strike"),
            )
        })
        .collect();
    // A staircase: 189 rows, and in each, a strike pays only if every lower strike does.
    let r = rows(&f.allowed);
    assert_eq!(r.len(), 189);
    let one_dollar = NormativeOutcome::Cash(Q::one());
    for row in r {
        for (i, a) in f.claims.iter().enumerate() {
            for (j, b) in f.claims.iter().enumerate() {
                if strikes[a].compare(&strikes[b]) == exact::num::Cmp::Less && row[j] == one_dollar {
                    assert_eq!(row[i], one_dollar, "{} pays where the lower {} does not", b.code, a.code);
                }
            }
        }
    }
    let realized = paid(&reply);
    let held = check_factors(&lowered.factors, &realized);
    assert_eq!((held.checked, held.violations.len()), (1, 0));

    // Adversarial: one strike below the settled value says it paid nothing. Its declared program
    // is contradicted, so the hour's markets are read by no declared program and no certified
    // factor stands.
    let mut wrong: Value = serde_json::from_str(LADDER).expect("the reply");
    let m = wrong["markets"]
        .as_array_mut()
        .expect("markets")
        .iter_mut()
        .find(|m| m["settlement_value_dollars"] == "1.0000")
        .expect("a strike that paid");
    m["settlement_value_dollars"] = Value::from("0.0000");
    m["result"] = Value::from("no");
    let (_, one) = folded(&serde_json::to_vec(&wrong).expect("bytes"));
    let census = one.census();
    eprintln!("{census:?}");
    assert_eq!(census.contradicted, 1);
    assert_eq!(census.declared_readings, 0);
    assert!(one.lowered().expect("lowered").factors.is_empty());
}
