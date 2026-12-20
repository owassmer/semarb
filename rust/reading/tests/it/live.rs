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
use reading::semantic::egraph::{
    Allowed, ClaimKey, CoordSpan, LoweredJointRelation, NormativeOutcome, WallAuthority,
};
use reading::semantic::live::SystemOne;
use reading::semantic::relation::check_factors;
use serde_json::{json, Value};
use view::{Stamp, View};

const REPLY: &str = include_str!("../fixtures/kalshi_kxhighny_markets_reply.json");

/// Apply every event of one declared frame to the view, and fold each into System One.
fn frame(view: &mut view::Folded, one: &mut SystemOne, origin: &str, channel: &str, bytes: &[u8]) {
    let stamp = Stamp {
        monotonic_ns: view.cut_u64(),
        wall_ns: 1_797_134_400_000_000_000,
    };
    let seq = view.cut_u64();
    let events = codec::declared_frame(origin, channel, "", 1, bytes).expect("a declared frame");
    for ev in &events {
        view.apply(seq, stamp, ev);
    }
    one.apply_transition(view, &events).expect("the fold takes the frame");
}

/// The venue's declarations, then the reply, folded event by event.
fn folded(reply: &[u8]) -> (view::Folded, SystemOne) {
    folded_on(&[("rest/markets", reply)])
}

/// The venue's declarations, then each Kalshi reply on its channel, folded event by event.
fn folded_on(replies: &[(&str, &[u8])]) -> (view::Folded, SystemOne) {
    folded_carrying(&Vec::new(), replies)
}

/// [`folded_on`], with publisher values from earlier tapes carried before the first receipt.
fn folded_carrying(
    carried: &reading::semantic::observed::Carried,
    replies: &[(&str, &[u8])],
) -> (view::Folded, SystemOne) {
    let mut view = view::Folded::default();
    let mut one = SystemOne::new("system-one test").expect("a version");
    one.keep_lessons();
    one.carry(carried).expect("carried before the tape");
    let dir = codec::terms::locate_sources_dir().expect("rows/sources");
    for f in codec::provenance::load_scoped_bundle(&dir, |_| false)
        .expect("the declarations")
        .frames
    {
        frame(&mut view, &mut one, &f.origin, &f.channel, &f.payload);
    }
    for (channel, reply) in replies {
        frame(&mut view, &mut one, "kalshi", channel, reply);
    }
    (view, one)
}

/// Kalshi's declarations as `rows/sources` states them, less its cash-history term: Kalshi read as
/// an origin with no history of ours, whose ended listings retire at the next receipt
/// (view::state::retire). Then the reply.
fn folded_public(reply: &[u8]) -> (view::Folded, SystemOne) {
    let mut view = view::Folded::default();
    let mut one = SystemOne::new("system-one test").expect("a version");
    one.keep_lessons();
    let dir = codec::terms::locate_sources_dir().expect("rows/sources");
    for f in codec::provenance::load_scoped_bundle(&dir, |_| false)
        .expect("the declarations")
        .frames
    {
        let payload = match serde_json::from_slice::<Value>(&f.payload) {
            Ok(mut doc) if doc.get("origin") == Some(&json!("kalshi")) => {
                if let Some(Value::Array(terms)) = doc.get_mut("terms") {
                    terms.retain(|t| t.pointer("/rule/kind") != Some(&json!("cash_history_streams")));
                }
                serde_json::to_vec(&doc).expect("a document")
            }
            Ok(_) | Err(_) => f.payload.clone(),
        };
        frame(&mut view, &mut one, &f.origin, &f.channel, &payload);
    }
    frame(&mut view, &mut one, "kalshi", "rest/markets", reply);
    (view, one)
}

/// A settled market retires from the view at the receipt after the one that ended it, and a crawl
/// of settled events that declares it again changes nothing the view holds. It changes nothing
/// System One read of it either: every market keeps its read, its trial and its construction's
/// programs, and the relation lowers exactly as before the crawl.
#[test]
fn a_retired_listing_declared_again_keeps_what_the_fold_read_of_it() -> Result<(), String> {
    let (mut view, mut one) = folded_public(REPLY.as_bytes());
    let counts = |one: &SystemOne| {
        let c = one.census();
        (
            c.listings,
            c.determinations,
            c.trials,
            c.constructions,
            c.explained_constructions,
            c.readings,
            c.declared_readings,
        )
    };
    let before = counts(&one);
    let lowered = one.lowered()?;
    assert!(before.2 > 0, "the reply's determinations are trials");

    // The same settled page again, as a crawl of settled events serves it.
    let events = codec::declared_frame("kalshi", "rest/markets", "", 1, REPLY.as_bytes())
        .map_err(|e| format!("{e:?}"))?;
    let stamp = Stamp {
        monotonic_ns: view.cut_u64(),
        wall_ns: 1_797_134_400_000_000_000,
    };
    let seq = view.cut_u64();
    for ev in &events {
        view.apply(seq, stamp, ev);
    }
    // Every market retired, so the crawl reaches the fold with the view holding nothing of it.
    let reply: Value = serde_json::from_str(REPLY).map_err(|e| e.to_string())?;
    let claims = paid(&reply);
    for claim in claims.keys() {
        let agreement = exact::name::Agreement::of(exact::name::Scoped::of(
            claim.registry.as_bytes(),
            claim.code.as_bytes(),
        ));
        assert!(view.is_retired(&agreement) && view.listing(&agreement).is_none(), "{}", claim.code);
        assert!(
            events.iter().any(|e| matches!(e, view::Event::ListingDeclared { listing, .. } if *listing == agreement)),
            "the crawl declares {} again",
            claim.code
        );
    }
    one.apply_transition(&view, &events)?;
    assert_eq!(counts(&one), before, "what the fold read of the retired markets");
    same_relation(&lowered, &one.lowered()?)
}

/// Kalshi's declarations as a recorder that kept no copy of the documents they cite writes them:
/// the declarations alone, none of the documents. Then each reply. With `prior`, System One
/// compiles each listing's terms from that pinned archive.
fn folded_without_documents(
    replies: &[(&str, &[u8])],
    prior: Option<std::sync::Arc<reading::archive::Prior>>,
) -> (view::Folded, SystemOne) {
    let mut view = view::Folded::default();
    let mut one = SystemOne::new("system-one test").expect("a version");
    if let Some(p) = prior {
        one = one.with_prior(p);
    }
    let dir = codec::terms::locate_sources_dir().expect("rows/sources");
    for f in codec::provenance::load_scoped_bundle(&dir, |_| false)
        .expect("the declarations")
        .frames
    {
        if f.channel != codec::DECLARATIONS {
            continue;
        }
        frame(&mut view, &mut one, &f.origin, &f.channel, &f.payload);
    }
    for (channel, reply) in replies {
        frame(&mut view, &mut one, "kalshi", channel, reply);
    }
    (view, one)
}

/// A recording whose recorder kept no copy of the documents Kalshi's settlement terms cite: its
/// declarations alone, then the real combinations reply. Without the archive no listing's terms
/// compile, so no combination is a certified function of its legs, and each listing is counted by
/// why. With the pinned archive the desk possessed before Ashburn (the one CI pins), both
/// combinations are, and the relation lowers exactly as when the recording carries the documents.
#[test]
fn a_recording_without_its_cited_documents_compiles_through_the_pinned_archive() -> Result<(), String> {
    use reading::archive::Prior;
    let dir = std::path::PathBuf::from(
        std::env::var_os("SEMARB_PRIOR")
            .ok_or("SEMARB_PRIOR names the pinned pre-tape issuer archive directory")?,
    );
    // Possessed before Ashburn's first record; every fold here is later.
    let prior = std::sync::Arc::new(Prior::open(&dir, 1_797_021_389_566_796_016)?);
    let replies: [(&str, &[u8]); 1] = [("rest/markets", COMBINATIONS.as_bytes())];

    // Adversarial: no archive, so no witness for any settlement term.
    let (_, bare) = folded_without_documents(&replies, None);
    let census = bare.census();
    assert_eq!(census.combination_factors, 0);
    assert_eq!(
        census.undeclared.get("its terms do not compile: absent settlement source"),
        Some(&census.listings),
        "{:?}",
        census.undeclared
    );

    let (_, pinned) = folded_without_documents(&replies, Some(prior));
    assert_eq!(pinned.census().combination_factors, 2);
    let (_, whole) = folded(COMBINATIONS.as_bytes());
    same_relation(&whole.lowered()?, &pinned.lowered()?)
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

/// Rebuild from the recorded declarations at each cut, independently of the
/// running graph. A repeated page must leave both graph and publication alone.
#[test]
fn repeated_and_extended_market_pages_match_cold_reconstruction() -> Result<(), String> {
    // Publication stores rows in insertion order. Compare every encoded
    // field, preserving multiplicities and the ordering inside each row.
    fn canonical(mut relation: LoweredJointRelation) -> Vec<u8> {
        use view::encoding::Encoded;
        fn bytes(row: &impl Encoded) -> Vec<u8> {
            let mut out = Vec::new();
            row.encode(&mut out);
            out
        }
        relation.claims.sort_by_cached_key(bytes);
        relation.factors.sort_by_cached_key(bytes);
        relation.credal_factors.sort_by_cached_key(bytes);
        relation.walls.sort_by_cached_key(bytes);
        relation.credal_walls.sort_by_cached_key(bytes);
        relation.normative_programs.sort_by_cached_key(bytes);
        relation.unlowered.sort_by_cached_key(bytes);
        reading::semantic::wire::relation_bytes(&relation)
    }
    let reply: Value = serde_json::from_str(REPLY).map_err(|e| e.to_string())?;
    let markets = reply["markets"].as_array().expect("the recorded markets");
    let (mut view, mut one) = folded_on(&[]);
    let mut kept = reading::semantic::publication::Publication::start(&mut one)?;
    for chunk in markets.chunks(30) {
        let body = serde_json::to_vec(&json!({ "markets": chunk, "cursor": "" })).unwrap();
        frame(&mut view, &mut one, "kalshi", "rest/markets", &body);
        assert!(!kept.update(&mut one)?.is_empty());
        let mut cold = SystemOne::new("system-one test")?;
        cold.read_view(&view)?;
        let digest = one.graph().canonical_digest()?;
        let rebuilt = cold.lowered()?;
        same_relation(kept.snapshot(), &rebuilt)?;
        assert!(canonical(kept.snapshot().as_ref().clone()) == canonical(rebuilt));
        assert_eq!(digest, cold.graph().canonical_digest()?);
        let held = kept.snapshot().clone();
        let before = kept.profile();
        frame(&mut view, &mut one, "kalshi", "rest/markets", &body);
        assert!(kept.update(&mut one)?.is_empty());
        assert!(std::sync::Arc::ptr_eq(&held, kept.snapshot()));
        let after = kept.profile();
        assert_eq!(before["projection_rows"], after["projection_rows"]);
        assert_eq!(before["producer"]["factor_rows"], after["producer"]["factor_rows"]);
        let skipped = |p: &Value| p["producer"]["declarations"]["reused"].as_u64().unwrap();
        assert!(skipped(&after) > skipped(&before));
        assert_eq!(one.graph().canonical_digest()?, digest);
    }
    Ok(())
}

/// A sibling whose strike is absent from its texts cannot take the other siblings' slots
/// away. A subtitle that varies at fixed strikes must survive alongside the numbers.
#[test]
fn written_places_and_independent_words_follow_the_members_that_stated_them() {
    let reply: Value = serde_json::from_str(REPLY).expect("the reply");
    // Two distinct bounds after taking one writer away, and the same bucket on
    // another date to distinguish variation of the outcome at fixed bounds.
    let mut by_floor = BTreeMap::<i64, Vec<&Value>>::new();
    for market in reply["markets"].as_array().expect("markets") {
        if market["strike_type"] == "between" {
            by_floor.entry(market["floor_strike"].as_i64().expect("floor")).or_default().push(market);
        }
    }
    let repeated = by_floor.values().find(|group| group.len() > 1).expect("repeated bounds");
    let mut others = by_floor.values().filter(|group| group[0]["floor_strike"] != repeated[0]["floor_strike"]);
    let mut buckets = vec![
        repeated[0].clone(),
        others.next().expect("second bound")[0].clone(),
        others.next().expect("third bound")[0].clone(),
        repeated[1].clone(),
    ];
    let layouts = |rows: &[Value]| {
        let bytes = serde_json::to_vec(&json!({"markets": rows})).expect("markets");
        let (_, one) = folded(&bytes);
        let mut out = BTreeMap::new();
        for placement in one.placements().expect("each placement") {
            let (_, fields) = placement.construction.rsplit_once(" | writes ").expect("fields");
            out.insert(placement.claim.code.clone(), fields.to_owned());
        }
        assert_eq!(out.len(), rows.len());
        out
    };
    let numeric = layouts(&buckets);
    assert!(numeric.values().all(|v| v == "cap strike, floor strike"), "{numeric:?}");

    // Two exchange indices each coincide with a different floor once. The same
    // indices accompany other floors too, so neither supports that position.
    let mut coincidences = buckets.clone();
    for i in 0..coincidences.len() {
        coincidences[i]["exchange_index"] = buckets[i % 2]["floor_strike"].clone();
    }
    assert_eq!(layouts(&coincidences), numeric);
    coincidences.reverse();
    assert_eq!(layouts(&coincidences), numeric);

    // First every floor strike is identical, with a counterexample at
    // another floor. Add a distinct floor, withdraw it, then restore it.
    // The first value must carry all earlier counterexamples on activation.
    let mut constant = buckets.clone();
    for row in &mut constant {
        row["floor_strike"] = buckets[0]["floor_strike"].clone();
    }
    let mut varying = constant.clone();
    varying[1]["floor_strike"] = buckets[1]["floor_strike"].clone();
    let mut supported = varying.clone();
    supported[2]["floor_strike"] = buckets[2]["floor_strike"].clone();
    let (mut held, mut warm) = folded_on(&[]);
    for rows in [&constant, &varying, &supported, &constant, &supported] {
        let bytes = serde_json::to_vec(&json!({"markets": rows})).expect("markets");
        frame(&mut held, &mut warm, "kalshi", "rest/markets", &bytes);
        let actual: BTreeMap<_, _> = warm.placements().expect("each placement").into_iter()
            .map(|placement| {
                let (_, fields) = placement.construction.rsplit_once(" | writes ").expect("fields");
                (placement.claim.code.clone(), fields.to_owned())
            })
            .collect();
        assert_eq!(actual, layouts(rows));
        assert_eq!(actual == numeric, std::ptr::eq(rows, &supported));
    }

    // Change a single declaration, preserving every byte of its texts and all other strikes.
    let changed = buckets[0]["ticker"].as_str().expect("code").to_owned();
    let floor = buckets[0]["floor_strike"].take();
    buckets[0]["floor_strike"] = json!(10000);
    let mut expected = numeric.clone();
    expected.insert(changed, "cap strike".to_owned());
    assert_eq!(layouts(&buckets), expected);
    buckets.reverse();
    assert_eq!(layouts(&buckets), expected);
    buckets.reverse();
    buckets[0]["floor_strike"] = floor;

    buckets[0]["yes_sub_title"] = buckets[1]["yes_sub_title"].clone();
    let independent = layouts(&buckets);
    assert!(independent.values().all(|v| v == "cap strike, floor strike, yes_sub_title"));
    buckets.reverse();
    assert_eq!(layouts(&buckets), independent);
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

/// The observations the texts establish: every class of two coordinates or more.
fn classes(one: &SystemOne) -> BTreeSet<BTreeSet<CoordSpan>> {
    one.lowered()
        .expect("lowered")
        .coordinate_classes
        .into_values()
        .filter(|m| m.len() > 1)
        .collect()
}

/// D1: the same markets in the reverse order read the same observations. Each text's family
/// (template, slots, the fields each slot moves with) is a function of its members, so which
/// market came first decides nothing.
#[test]
fn the_same_markets_in_reverse_order_read_the_same_observations() {
    let mut reply: Value = serde_json::from_str(REPLY).expect("the reply");
    reply["markets"].as_array_mut().expect("markets").reverse();
    let bytes = serde_json::to_vec(&reply).expect("bytes");
    let (_, forward) = folded(REPLY.as_bytes());
    let (_, backward) = folded(&bytes);
    let established = classes(&forward);
    assert_eq!(established.len(), 20);
    assert_eq!(classes(&backward), established);
}

/// Every string the market states, with each written form of its day moved to another.
fn moved(market: &Value, day: &[(&str, &str)], ticker: &str, event: &str) -> Value {
    let mut out = market.clone();
    for value in out.as_object_mut().expect("a market").values_mut() {
        if let Some(s) = value.as_str() {
            let mut s = s.to_owned();
            for (from, to) in day {
                s = s.replace(from, to);
            }
            *value = Value::from(s);
        }
    }
    out["ticker"] = Value::from(ticker);
    out["event_ticker"] = Value::from(event);
    out
}

/// Adversarial: two buckets declared under one new event, each alone at its strike, whose texts
/// differ in their day and whose declared times of observation (close, expected expiration,
/// occurrence) move with it. Their day's slot moves with those instants as well as with the
/// strikes, so it names what they observe: they read two observations. Every real day's four
/// buckets still read one.
#[test]
fn a_slot_that_moves_with_a_declared_instant_names_the_observation() {
    let mut reply: Value = serde_json::from_str(REPLY).expect("the reply");
    let markets = reply["markets"].as_array_mut().expect("markets");
    let day: Vec<Value> = markets
        .iter()
        .filter(|m| m["event_ticker"] == "KXHIGHNY-26DEC01" && m["strike_type"] == "between")
        .cloned()
        .collect();
    assert!(day.len() >= 2);
    let event = "KXHIGHNY-26DEC31X";
    let a = moved(
        &day[0],
        &[("Dec 1, 2026", "Dec 30, 2026"), ("December 01, 2026", "December 30, 2026"), ("2026-12-02T", "2026-12-31T")],
        "KXHIGHNY-26DEC31X-A",
        event,
    );
    let b = moved(
        &day[1],
        &[("Dec 1, 2026", "Dec 31, 2026"), ("December 01, 2026", "December 31, 2026"), ("2026-12-02T", "2027-01-01T")],
        "KXHIGHNY-26DEC31X-B",
        event,
    );
    assert_ne!(a["close_time"], b["close_time"]);
    markets.push(a);
    markets.push(b);
    let bytes = serde_json::to_vec(&reply).expect("bytes");
    let (_, one) = folded(&bytes);
    let census = one.census();
    eprintln!("{census:?}");
    assert_eq!(census.listings, 122);
    assert_eq!(census.unaligned_texts, 0);
    let (sizes, _, _) = shape(&one.lowered().expect("lowered"));
    assert_eq!(sizes, vec![4; 20]);
}

const LADDER: &str = include_str!("../fixtures/kalshi_kxbtcd_event_reply.json");

/// The two governing documents every KXBTCD market names, as Kalshi served them on 14 December
/// 2026: the contract terms and the product certification.
const GOVERNING: [(&str, &[u8]); 2] = [
    (
        "https://assets.kalshi.com/contract_terms/BTC.pdf",
        include_bytes!("../fixtures/kalshi_contract_terms_BTC.pdf"),
    ),
    (
        "https://assets.kalshi.com/regulatory/product-certifications/BTC.pdf",
        include_bytes!("../fixtures/kalshi_product_certification_BTC.pdf"),
    ),
];

/// The record capture writes of one governing fetch (`issuer`, `http/governing`), carrying the
/// document's bytes as a permanent record does.
pub(super) fn governing_record(url: &str, body: &[u8]) -> Vec<u8> {
    use base64::Engine;
    use sha2::{Digest, Sha256};
    let digest: [u8; 32] = Sha256::digest(body).into();
    let hex: String = digest.iter().map(|b| format!("{b:02x}")).collect();
    serde_json::to_vec(&json!({
        "source_url": url,
        "status": 200,
        "sha256_hex": hex,
        "body_len": body.len(),
        "body_b64": base64::engine::general_purpose::STANDARD.encode(body),
        "content_type": "application/pdf",
    }))
    .expect("the governing record")
}

/// The hour's series reply, the governing documents its markets name, and the event reply, on
/// the channels the tape records them on.
fn ladder(fixture: &Value) -> (View, SystemOne) {
    let series = serde_json::to_vec(&fixture["series"]).expect("the series reply");
    let event = serde_json::to_vec(&fixture["events_settled"]).expect("the event reply");
    let (mut view, mut one) = folded_on(&[("rest/series", &series)]);
    for (url, body) in GOVERNING {
        frame(&mut view, &mut one, "issuer", "http/governing", &governing_record(url, body));
    }
    frame(&mut view, &mut one, "kalshi", "rest/events_settled", &event);
    (view.view, one)
}

fn markets(fixture: &Value) -> &Vec<Value> {
    fixture["events_settled"]["events"][0]["markets"]
        .as_array()
        .expect("the event's markets")
}

#[test]
fn a_stored_issuer_pdf_recovers_on_verified_redelivery_and_matches_inline_lowering() -> Result<(), String> {
    use std::sync::{Arc, atomic::{AtomicBool, AtomicUsize, Ordering}};
    use reading::semantic::wire::relation_bytes;

    let fixture: Value = serde_json::from_str(LADDER).expect("recorded ladder");
    let series = serde_json::to_vec(&fixture["series"]).expect("series");
    let event = serde_json::to_vec(&fixture["events_settled"]).expect("settled");
    let (mut view, mut one) = folded_on(&[("rest/series", &series)]);
    let (url, body) = GOVERNING[0];
    let address = view::source::sha256_digest(body);
    let available = Arc::new(AtomicBool::new(false));
    let reads = Arc::new(AtomicUsize::new(0));
    let ready = available.clone();
    let calls = reads.clone();
    one = one.with_bodies(Arc::new(move |digest| {
        assert_eq!(digest.as_slice(), address.bytes());
        calls.fetch_add(1, Ordering::Relaxed);
        let mut bytes = body.to_vec();
        if !ready.load(Ordering::Relaxed) {
            bytes[0] ^= 1;
        }
        Ok(bytes)
    }));
    let mut header = codec::declared_frame("issuer", "http/governing", "", 1, &governing_record(url, body))
        .expect("governing frame");
    let [view::Event::SourceServed { body_stored, .. }] = header.as_mut_slice() else {
        return Err("expected one governing publication".into());
    };
    // Intake hydrates the bytes for the view to verify before retaining only the digest.
    *body_stored = true;
    let publish = |view: &mut view::Folded, one: &mut SystemOne| {
        let seq = view.cut_u64();
        view.apply(seq, Stamp { monotonic_ns: seq, wall_ns: 1_797_134_400_000_000_000 }, &header[0]);
        one.apply_transition(view, &header)
    };
    publish(&mut view, &mut one)?;
    let (url, body) = GOVERNING[1];
    frame(&mut view, &mut one, "issuer", "http/governing", &governing_record(url, body));
    frame(&mut view, &mut one, "kalshi", "rest/events_settled", &event);
    let corrupt = one.census();
    assert_eq!(corrupt.unreadable_governing.len(), 1);
    assert_eq!(reads.load(Ordering::Relaxed), 1);
    available.store(true, Ordering::Relaxed);
    publish(&mut view, &mut one)?;
    let recovered = one.census();
    assert!(recovered.unreadable_governing.is_empty());
    assert_eq!(reads.load(Ordering::Relaxed), 2);
    assert!(recovered.governing_pages > corrupt.governing_pages);
    let (_, inline) = ladder(&fixture);
    assert_eq!(recovered.governing_pages, inline.census().governing_pages);
    assert!(relation_bytes(&one.lowered()?) == relation_bytes(&inline.lowered()?));

    // A further delivery of the verified edition must not retrain or lower the ladder.
    let mut publication = reading::semantic::publication::Publication::start(&mut one)?;
    let before = publication.delta().clone();
    one.take_lessons();
    publish(&mut view, &mut one)?;
    frame(&mut view, &mut one, "issuer", "http/governing", &governing_record(url, body));
    assert!(publication.update(&mut one)?.is_empty());
    assert!(Arc::ptr_eq(&before, publication.delta()));
    assert!(one.take_lessons().is_empty());
    assert_eq!(reads.load(Ordering::Relaxed), 2);

    // An equally ranked, different issuer document on the same address creates a dispute.
    let rival = governing_record(url, GOVERNING[0].1);
    frame(&mut view, &mut one, "issuer", "http/governing", &rival);
    assert!(one.census().governing_pages < recovered.governing_pages);
    publication.update(&mut one)?;
    same_relation(publication.snapshot(), &one.lowered()?)?;

    // The settlement specification itself loses authority when a cited edition conflicts.
    let listing = view.resolved_listings().next().ok_or("missing strike")?;
    let (term, _) = view.public_spec(&listing)?.ok_or("missing contract")?;
    let source = term.provenance[0].version.source.clone();
    let conflict = view::RetainedSourceDocument::from_bytes(source, GOVERNING[0].1.to_vec()).into_event();
    let seq = view.cut_u64();
    view.apply(seq, Stamp { monotonic_ns: seq, wall_ns: 1_797_134_400_000_000_000 }, &conflict);
    one.apply_transition(&view, [&conflict])?;
    assert_eq!(one.census().declared_readings, 0);
    assert!(!publication.update(&mut one)?.is_empty());
    assert_eq!(publication.delta().changed_claims.len(), markets(&fixture).len());
    same_relation(publication.snapshot(), &one.lowered()?)?;
    Ok(())
}

/// One settled hour of Kalshi series KXBTCD, every field the venue served (its series, and the
/// event with its 188 markets nested): each market "above" one strike, all on "the simple
/// average of the sixty seconds of CF Benchmarks' Bitcoin Real-Time Index (BRTI) before 1 AM EST
/// ... on Dec 14, 2026". Kalshi's declared strike terms (kalshi.strike_greater: one dollar when
/// the value it settles on exceeds the floor strike) compile each market's program from its
/// declaration, so each is read as that program, certified. Their texts are the same words with
/// only the strike differing, so they read one observation, certified. The ladder's rows are then
/// certified: wherever a strike pays, every lower strike pays. The hour's 188 determinations
/// reproduce every declared program and realize one of those rows.
#[test]
fn an_hours_ladder_on_one_observation_is_certified_by_its_declared_programs() {
    let fixture: Value = serde_json::from_str(LADDER).expect("the fixture");
    let (view, one) = ladder(&fixture);
    // Every market is complete: its parents and both governing documents are on the tape.
    assert_eq!(view.resolved_listings().len(), 188);
    assert!(view.resolved_listings().all(|l| l.obligations.is_empty()));
    let census = one.census();
    // Both documents are read beside each market's declared texts.
    assert!(census.governing_pages >= 2 * 188, "{}", census.governing_pages);
    assert!(census.unreadable_governing.is_empty(), "{:?}", census.unreadable_governing);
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
    let strikes: BTreeMap<ClaimKey, Q> = markets(&fixture)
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
                    assert!(row[i] == one_dollar, "{} pays where the lower {} does not", b.code, a.code);
                }
            }
        }
    }
    let realized = paid(&json!({ "markets": markets(&fixture) }));
    let held = check_factors(&lowered.factors, &realized);
    assert_eq!((held.checked, held.violations.len()), (1, 0));

    // Adversarial: one strike below the settled value says it paid nothing. Its declared program
    // is contradicted, so the hour's markets are read by no declared program and no certified
    // factor stands.
    let mut wrong = fixture.clone();
    let m = wrong["events_settled"]["events"][0]["markets"]
        .as_array_mut()
        .expect("markets")
        .iter_mut()
        .find(|m| m["settlement_value_dollars"] == "1.0000")
        .expect("a strike that paid");
    m["settlement_value_dollars"] = Value::from("0.0000");
    m["result"] = Value::from("no");
    let (_, one) = ladder(&wrong);
    let census = one.census();
    eprintln!("{census:?}");
    assert_eq!(census.contradicted, 1);
    assert_eq!(census.declared_readings, 0);
    assert!(one.lowered().expect("lowered").factors.is_empty());
}


/// Every settlement of the real KXHIGHNY reply teaches the reader. Each lesson is a choice among
/// readings of one market's governing text over its own slots, at least one of them paying what
/// the market paid and at least one not, every layer it reads carried with it, and its texts
/// stated no later than the settlement that taught it.
#[test]
fn every_settlement_teaches_the_reader_a_choice_among_readings_of_its_market() {
    let (_, mut one) = folded(REPLY.as_bytes());
    let census = one.census();
    let lessons = one.take_lessons();
    eprintln!("lessons {:?}, {} taken", census.lessons, lessons.len());
    assert!(!lessons.is_empty());
    assert_eq!(
        census.lessons.values().sum::<usize>(),
        lessons.len(),
        "every lesson counted by its task"
    );
    let mut nested = 0;
    let mut layers_read = BTreeSet::new();
    for lesson in &lessons {
        let c = &lesson.choice;
        assert!(c.alternatives.len() >= 2, "{}", c.id);
        assert_eq!(c.alternatives.len(), c.compatible.len());
        assert!(c.compatible.contains(&true) && c.compatible.contains(&false), "{}", c.id);
        assert!(lesson.evidence.compare(&lesson.record) != exact::num::Cmp::Greater);
        for alt in &c.alternatives {
            for edge in alt {
                assert!(lesson.bodies.contains_key(&edge.source_layer), "{}", c.id);
                let mut spans = Vec::new();
                edge.target.spans(&mut spans);
                if edge.relation == "if at most: left" || edge.relation == "if at most: right" {
                    use reading::semantic::graph::BindingTarget;
                    let BindingTarget::Composed { parts, .. } = &edge.target else {
                        panic!("comparison without operands");
                    };
                    let source = (edge.source_layer.as_str(), edge.source_bytes);
                    assert!(spans.contains(&source));
                    for (role, operand) in parts {
                        if edge.relation == format!("if at most: {role}") && matches!(operand, BindingTarget::Composed { .. }) {
                            let mut leaves = Vec::new();
                            operand.spans(&mut leaves);
                            if leaves.contains(&source) {
                                nested += 1;
                            }
                        }
                    }
                }
                for (layer, bytes) in spans {
                    let body = lesson.bodies.get(layer).expect("a span's layer is carried");
                    assert!(bytes.end <= body.len());
                    layers_read.insert(layer.to_owned());
                }
            }
        }
    }
    assert!(nested > 0, "no comparison was grounded in a strike");
    // A lesson's slots are the bytes its own market's text writes.
    assert!(!layers_read.is_empty());
    // Taken once: the next take is empty until another settlement teaches.
    assert!(one.take_lessons().is_empty());
}

/// The lessons the fold drew from real settlements train the reader: through GLiNER2.5 and the
/// compositional heads, their loss is finite, and one optimizer step on its gradient lowers what
/// the reader, read without dropout, makes of them. The reading lesson with the least text.
#[cfg(feature = "encoder")]
#[test]
fn the_folds_lessons_train_the_reader_and_its_heads() -> Result<(), String> {
    use burn::optim::{AdamConfig, GradientsParams};
    use burn::prelude::*;
    use reading::processor::Processor;
    use reading::semantic::model::SemanticGraph;

    let checkpoint = std::path::PathBuf::from(
        std::env::var_os("SEMARB_TEST_READER")
            .ok_or("SEMARB_TEST_READER names the verified GLiNER2.5 checkpoint directory")?,
    );
    let (_, mut one) = folded(REPLY.as_bytes());
    let lessons = one.take_lessons();
    // The reading lesson with the least text to read.
    let mut batch = Vec::new();
    let mut bodies = BTreeMap::<String, String>::new();
    let lesson = lessons
        .iter()
        .filter(|l| l.choice.task == "determination reading")
        .min_by_key(|l| l.bodies.values().map(String::len).sum::<usize>())
        .ok_or("a reading lesson")?;
    batch.push(lesson.choice.clone());
    for (layer, text) in &lesson.bodies {
        bodies.insert(layer.clone(), text.clone());
    }
    let processor = Processor::load(&checkpoint).map_err(|e| e.to_string())?;
    let mut model = SemanticGraph::load(&checkpoint, Device::flex().autodiff())?.train();
    let loss_of = |m: &SemanticGraph| -> Result<Tensor<1>, String> {
        let losses = m.heads.choice_losses(&m.reader, &processor, &bodies, &batch)?;
        let mut total: Option<Tensor<1>> = None;
        for l in losses.into_values() {
            let mean = l.sum.div_scalar(f32::from(u16::try_from(l.observed).map_err(|_| "count")?));
            total = Some(match total {
                Some(t) => t + mean,
                None => mean,
            });
        }
        total.ok_or_else(|| "no task scored".to_owned())
    };
    let value = |t: &Tensor<1>| -> Result<f32, String> {
        t.clone()
            .try_into_vec_as::<f32>()
            .map_err(|e| format!("{e:?}"))?
            .first()
            .copied()
            .ok_or_else(|| "an empty loss".to_owned())
    };
    // Scored without dropout before and after, so the comparison is the weights' and not the
    // noise of two training-mode passes.
    let scored = |m: &SemanticGraph| -> Result<f32, String> {
        let valid = m.valid();
        let mut total = 0.;
        for l in valid
            .heads
            .choice_losses(&valid.reader, &processor, &bodies, &batch)?
            .into_values()
        {
            total += l
                .sum
                .try_into_vec_as::<f32>()
                .map_err(|e| format!("{e:?}"))?
                .iter()
                .sum::<f32>();
        }
        Ok(total)
    };
    let before = scored(&model)?;
    assert!(before.is_finite() && before > 0.0, "{before}");
    let mut optimizer = AdamConfig::new().init();
    // One step: the claim is that the lessons' own loss falls when they train the reader.
    let loss = loss_of(&model)?;
    assert!(value(&loss)?.is_finite());
    let grads = GradientsParams::from_grads(loss.backward(), &model);
    assert!(!grads.is_empty());
    // classified(measured_machine): a learning rate that moves fresh heads in one step
    model = optimizer.step(3e-4, model, grads);
    let after = scored(&model)?;
    eprintln!("lesson loss {before} -> {after}");
    assert!(after.is_finite() && after < before, "{before} -> {after}");
    Ok(())
}

/// What fit reports of a lesson, on every lesson the fold drew from the real KXHIGHNY settlements:
/// each choice's score is the training objective's loss of it, the uniform reference ln(n/k) is
/// that objective at equal energies, and a lesson's energy spread is the log ratio of the most to
/// the least the reader weighs any of its alternatives. A lesson whose two alternatives are the
/// same edges is held exactly alike: spread 0 and loss ln 2, whatever the weights.
#[cfg(feature = "encoder")]
#[test]
fn a_lessons_score_reference_and_spread_are_its_objective_read_three_ways() -> Result<(), String> {
    use burn::prelude::*;
    use reading::governance::supervision::event_loss;
    use reading::processor::Processor;
    use reading::semantic::graph::GraphChoice;
    use reading::semantic::model::{Bodies, Frozen, SemanticGraph};

    let checkpoint = std::path::PathBuf::from(
        std::env::var_os("SEMARB_TEST_READER")
            .ok_or("SEMARB_TEST_READER names the verified GLiNER2.5 checkpoint directory")?,
    );
    let (_, mut one) = folded(REPLY.as_bytes());
    // classified(measured_machine): five real lessons read every way the score is read, their texts read once
    let lessons: Vec<_> = one.take_lessons().into_iter().take(5).collect();
    let mut bodies = BTreeMap::<String, String>::new();
    for lesson in &lessons {
        for (layer, text) in &lesson.bodies {
            bodies.insert(layer.clone(), text.clone());
        }
    }
    let choices: Vec<GraphChoice> = lessons.iter().map(|l| l.choice.clone()).collect();
    let device = Device::flex();
    let processor = Processor::load(&checkpoint).map_err(|e| e.to_string())?;
    let model = SemanticGraph::load(&checkpoint, device.clone())?;
    // Every text read once by the reader: the heads' score, weighing and loss below are read over
    // these states, which score every lesson as the reader does (the frozen control).
    // classified(measured_machine): eight texts to a frozen pass
    let frozen = Frozen::read(
        &model.reader,
        &processor,
        lessons
            .iter()
            .map(|l| -> (&dyn Bodies, &GraphChoice) { (&l.bodies, &l.choice) }),
        8,
    )?;
    let read = |t: Tensor<1>| -> Result<Vec<f32>, String> {
        t.try_into_vec_as::<f32>().map_err(|e| format!("{e:?}"))
    };
    let first = |values: Vec<f32>| -> Result<f32, String> {
        values.first().copied().ok_or_else(|| "an empty tensor".to_owned())
    };
    let count = |n: usize| -> Result<f64, String> {
        Ok(f64::from(u32::try_from(n).map_err(|_| "a count past 32 bits")?))
    };

    let scores = model.heads.choice_scores(&frozen, &processor, &bodies, &choices)?;
    assert_eq!(scores.len(), choices.len());
    let mut by_task = BTreeMap::<String, f64>::new();
    let mut spreads = Vec::new();
    let mut by_operator: Vec<(String, f32)> = Vec::new();
    for (scored, choice) in scores.into_iter().zip(&choices) {
        assert_eq!(scored.task, choice.task);
        assert_eq!(scored.compatible, choice.compatible);
        let energies = read(scored.energies)?;
        assert_eq!(energies.len(), choice.alternatives.len(), "{}", choice.id);
        let loss = first(read(scored.loss.ok_or("a fold lesson has an incompatible alternative")?)?)?;
        *by_task.entry(choice.task.clone()).or_default() += f64::from(loss);

        // The score, read again in f64 from the energies: -ln of the compatible softmax mass.
        let peak = energies.iter().copied().fold(f32::NEG_INFINITY, f32::max);
        let mut whole = 0.;
        let mut fitting = 0.;
        for (e, c) in energies.iter().zip(&choice.compatible) {
            let mass = f64::from(e - peak).exp();
            whole += mass;
            if *c {
                fitting += mass;
            }
        }
        let nll = (whole / fitting).ln();
        assert!((f64::from(loss) - nll).abs() <= 1e-4 * nll.max(1.), "{}: {loss} against {nll}", choice.id);

        // The uniform reference is the objective at equal energies.
        let n = choice.compatible.len();
        let k = choice.compatible.iter().filter(|c| **c).count();
        let flat = event_loss(Tensor::<1>::zeros([n], &device), &choice.compatible)?
            .ok_or("the objective takes a lesson with an incompatible alternative")?;
        let reference = (count(n)? / count(k)?).ln();
        let flat = f64::from(first(read(flat)?)?);
        assert!((flat - reference).abs() <= 1e-5, "{}: {flat} against ln({n}/{k})", choice.id);

        // The spread, read again from the reader's own weighing of the alternatives.
        let high = energies.iter().copied().fold(f32::NEG_INFINITY, f32::max);
        let low = energies.iter().copied().fold(f32::INFINITY, f32::min);
        let spread = high - low;
        spreads.push(spread);
        // Whether its alternatives differ by an operator's edge: one read from a slot's own bytes,
        // not from a whole page.
        let whole_page = |edge: &reading::semantic::graph::TypedEdge| {
            bodies
                .get(&edge.source_layer)
                .is_some_and(|text| edge.source_bytes.start == 0 && edge.source_bytes.end == text.len())
        };
        if choice.alternatives.iter().flatten().any(|edge| !whole_page(edge)) {
            by_operator.push((choice.id.clone(), spread));
        }
        let weighed = model.heads.weigh(&frozen, &processor, &bodies, &choice.alternatives)?;
        let most = weighed.iter().copied().fold(f32::NEG_INFINITY, f32::max);
        let least = weighed.iter().copied().fold(f32::INFINITY, f32::min);
        let ratio = (f64::from(most) / f64::from(least)).ln();
        assert!((ratio - f64::from(spread)).abs() <= 1e-3, "{}: ln ratio {ratio} against spread {spread}", choice.id);
    }
    // Summed by task, the scores are what training takes.
    for (task, loss) in model.heads.choice_losses(&frozen, &processor, &bodies, &choices)? {
        let summed = f64::from(first(read(loss.sum)?)?);
        let scored = by_task.remove(&task).ok_or("a trained task the scores lack")?;
        assert!((summed - scored).abs() <= 1e-3 * summed.max(1.), "{task}: {summed} against {scored}");
    }
    assert!(by_task.is_empty(), "scored tasks training does not take: {by_task:?}");

    // Adversarial: one lesson's first alternative twice, the first compatible. The two are the same
    // edges, so no weights can tell them apart.
    let original = choices.first().ok_or("a lesson")?;
    let twice = GraphChoice {
        id: format!("{} twice", original.id),
        task: original.task.clone(),
        alternatives: vec![original.alternatives.first().ok_or("an alternative")?.clone(); 2],
        compatible: vec![true, false],
    };
    let mut doubled = model.heads.choice_scores(&frozen, &processor, &bodies, &[twice])?;
    let doubled = doubled.pop().ok_or("the doubled lesson scored")?;
    let energies = read(doubled.energies)?;
    assert!(energies.len() == 2 && energies.first() == energies.last(), "{energies:?}");
    let loss = first(read(doubled.loss.ok_or("an incompatible alternative")?)?)?;
    assert!((f64::from(loss) - std::f64::consts::LN_2).abs() <= 1e-6, "{loss}");

    spreads.sort_by(f32::total_cmp);
    let at = |tenths: usize| {
        spreads
            .len()
            .checked_sub(1)
            .and_then(|last| spreads.get(last * tenths / 10))
            .copied()
    };
    eprintln!(
        "{} lessons at init: spread p0 {:?} p10 {:?} p50 {:?} p90 {:?} p100 {:?}",
        spreads.len(),
        at(0),
        at(1),
        at(5),
        at(9),
        at(10)
    );
    // Each operator that reads a slot is an edge of its own, so the untrained reader holds apart
    // every lesson whose alternatives differ by one; a lesson whose programs differ only where no
    // operator reads a slot differs only inside the composed program, and may not be. With one
    // composed target per program, every lesson was held within 7.6e-4.
    assert!(!by_operator.is_empty(), "no lesson whose alternatives differ by an operator's edge");
    for (id, spread) in &by_operator {
        assert!(*spread >= 1e-3, "{id}: alternatives an operator's edge separates held within {spread} nats at init");
    }
    Ok(())
}

/// The heads score a whole batch as they score each edge: the first real KXHIGHNY lessons the
/// fold drew, their alternatives' energies from the batched computation (every span pooled in one pass,
/// every subgraph of one height composed together, every edge's energy gathered and summed by
/// position) against the same energies built one item at a time from the heads' own pieces (each
/// span encoded alone, each descriptor alone, each subgraph composed recursively, each edge
/// scored alone). Both read one frozen reader's states, so what differs is only the batching.
#[cfg(feature = "encoder")]
#[test]
fn the_heads_score_a_batch_as_they_score_each_edge() -> Result<(), String> {
    use burn::prelude::*;
    use reading::processor::Processor;
    use reading::semantic::graph::{BindingTarget, GraphChoice, TypedEdge};
    use reading::semantic::model::{Bodies, Frozen, SemanticGraph, SemanticHeads, States};

    let checkpoint = std::path::PathBuf::from(
        std::env::var_os("SEMARB_TEST_READER")
            .ok_or("SEMARB_TEST_READER names the verified GLiNER2.5 checkpoint directory")?,
    );
    let (_, mut one) = folded(REPLY.as_bytes());
    // classified(measured_machine): three real lessons, every alternative of each, on CPU
    let lessons: Vec<_> = one.take_lessons().into_iter().take(3).collect();
    assert!(!lessons.is_empty(), "the fold teaches lessons");
    let mut bodies = BTreeMap::<String, String>::new();
    for lesson in &lessons {
        for (layer, text) in &lesson.bodies {
            bodies.insert(layer.clone(), text.clone());
        }
    }
    let choices: Vec<GraphChoice> = lessons.iter().map(|l| l.choice.clone()).collect();
    let device = Device::flex();
    let processor = Processor::load(&checkpoint).map_err(|e| e.to_string())?;
    let model = SemanticGraph::load(&checkpoint, device.clone())?;
    // classified(measured_machine): eight texts to a frozen pass
    let frozen = Frozen::read(
        &model.reader,
        &processor,
        lessons
            .iter()
            .map(|l| -> (&dyn Bodies, &GraphChoice) { (&l.bodies, &l.choice) }),
        8,
    )?;
    let read = |t: Tensor<1>| -> Result<Vec<f32>, String> {
        t.try_into_vec_as::<f32>().map_err(|e| format!("{e:?}"))
    };

    // One item at a time, from the heads' own pieces.
    fn target(
        heads: &SemanticHeads,
        states: &dyn States,
        processor: &Processor,
        bodies: &BTreeMap<String, String>,
        t: &BindingTarget,
    ) -> Result<Tensor<2>, String> {
        match t {
            BindingTarget::Span { layer, bytes } => span(heads, states, processor, bodies, layer, bytes.start, bytes.end),
            BindingTarget::Descriptor(text) => heads.encode_descriptor(states, processor, text),
            BindingTarget::Null => Ok(heads.null_anchor.val()),
            BindingTarget::Composed { head, parts } => {
                let head = heads.encode_descriptor(states, processor, head)?;
                let mut edges = Vec::with_capacity(parts.len());
                for (role, part) in parts {
                    edges.push((
                        heads.encode_descriptor(states, processor, role)?,
                        target(heads, states, processor, bodies, part)?,
                    ));
                }
                heads.composer.compose(head, &edges)
            }
        }
    }
    fn span(
        heads: &SemanticHeads,
        states: &dyn States,
        processor: &Processor,
        bodies: &BTreeMap<String, String>,
        layer: &str,
        start: usize,
        end: usize,
    ) -> Result<Tensor<2>, String> {
        let text = bodies.get(layer).ok_or("a span's layer")?;
        let rows = states
            .span_states(processor, &[(text.as_str(), std::iter::once(start..end).collect())])?
            .pop()
            .and_then(|mut spans| spans.pop())
            .ok_or("a span's states")?;
        let n = rows.dims()[0];
        heads.span.encode(&rows, 0..n)
    }
    let edge_energy = |edge: &TypedEdge| -> Result<Tensor<1>, String> {
        let src = span(
            &model.heads,
            &frozen,
            &processor,
            &bodies,
            &edge.source_layer,
            edge.source_bytes.start,
            edge.source_bytes.end,
        )?;
        let rel = model.heads.encode_descriptor(&frozen, &processor, &edge.relation)?;
        let tgt = target(&model.heads, &frozen, &processor, &bodies, &edge.target)?;
        Ok(model.heads.relation.score(src, rel, tgt))
    };

    let batched = model.heads.choice_scores(&frozen, &processor, &bodies, &choices)?;
    assert_eq!(batched.len(), choices.len());
    let mut worst = 0f32;
    let mut alternatives = 0usize;
    for (scored, choice) in batched.into_iter().zip(&choices) {
        let energies = read(scored.energies)?;
        assert_eq!(energies.len(), choice.alternatives.len(), "{}", choice.id);
        for (energy, alternative) in energies.iter().zip(&choice.alternatives) {
            let mut each = 0f32;
            for edge in alternative {
                each += read(edge_energy(edge)?)?.first().copied().ok_or("an edge's energy")?;
            }
            worst = worst.max((energy - each).abs() / each.abs().max(1.));
            alternatives += 1;
        }
    }
    eprintln!("{alternatives} alternatives: largest relative difference, batched against each edge: {worst}");
    // classified(measured_machine): one computation summed in another order agrees to float rounding
    assert!(worst <= 1e-4, "batched energies differ from each edge's by {worst}");
    Ok(())
}

/// A frozen reader is the reader: the first real KXHIGHNY lessons the fold drew, scored by the
/// heads on states the reader gave once (each distinct text read once, four texts to a pass),
/// carry the energies the same heads give them read by the reader itself. A text the frozen reader never read
/// is refused, never read as another: one byte changed in a page is a miss. And heads trained on
/// the frozen states alone fit the lessons, with the reader untouched.
#[cfg(feature = "encoder")]
#[test]
fn a_frozen_reader_scores_every_lesson_as_the_reader_does() -> Result<(), String> {
    use burn::prelude::*;
    use reading::processor::Processor;
    use reading::semantic::fitting::{fit, Case, Fit};
    use reading::semantic::graph::GraphChoice;
    use reading::semantic::model::{Bodies, Frozen, SemanticGraph, SemanticHeads, HEADS_DRAWN_FROM};

    let checkpoint = std::path::PathBuf::from(
        std::env::var_os("SEMARB_TEST_READER")
            .ok_or("SEMARB_TEST_READER names the verified GLiNER2.5 checkpoint directory")?,
    );
    let (_, mut one) = folded(REPLY.as_bytes());
    // classified(measured_machine): two real lessons, every text of them read twice by the reader on CPU
    let lessons: Vec<_> = one.take_lessons().into_iter().take(2).collect();
    assert!(!lessons.is_empty(), "the fold teaches lessons");
    for lesson in &lessons {
        assert!(!lesson.construction.is_empty(), "{} names its construction", lesson.choice.id);
    }
    let mut bodies = BTreeMap::<String, String>::new();
    for lesson in &lessons {
        for (layer, text) in &lesson.bodies {
            bodies.insert(layer.clone(), text.clone());
        }
    }
    let choices: Vec<GraphChoice> = lessons.iter().map(|l| l.choice.clone()).collect();
    let device = Device::flex();
    let processor = Processor::load(&checkpoint).map_err(|e| e.to_string())?;
    let model = SemanticGraph::load(&checkpoint, device.clone())?;
    let read = |t: Tensor<1>| -> Result<Vec<f32>, String> {
        t.try_into_vec_as::<f32>().map_err(|e| format!("{e:?}"))
    };
    // classified(measured_machine): four texts to a frozen pass, unlike the whole batch the reader reads
    let frozen = Frozen::read(
        &model.reader,
        &processor,
        lessons
            .iter()
            .map(|l| -> (&dyn Bodies, &GraphChoice) { (&l.bodies, &l.choice) }),
        4,
    )?;
    let distinct: BTreeSet<&str> = bodies.values().map(String::as_str).collect();
    assert!(frozen.census.texts <= distinct.len() && frozen.census.texts > 0, "{:?}", frozen.census);
    eprintln!("frozen: {:?}", frozen.census);

    let direct = model.heads.choice_scores(&model.reader, &processor, &bodies, &choices)?;
    let cached = model.heads.choice_scores(&frozen, &processor, &bodies, &choices)?;
    assert_eq!(direct.len(), cached.len());
    let mut worst = 0f32;
    for ((d, c), choice) in direct.into_iter().zip(cached).zip(&choices) {
        let (d, c) = (read(d.energies)?, read(c.energies)?);
        assert_eq!(d.len(), c.len(), "{}", choice.id);
        for (a, b) in d.iter().zip(&c) {
            worst = worst.max((a - b).abs());
        }
    }
    eprintln!("largest energy difference, frozen against direct: {worst}");
    // classified(measured_machine): padded passes of other compositions agree to float rounding
    assert!(worst <= 1e-3, "frozen energies differ from the reader's by {worst}");

    // Adversarial: the same layer with one byte changed is a text the frozen reader never read.
    let (layer, text) = bodies.iter().next().ok_or("a layer")?;
    let mut altered = bodies.clone();
    altered.insert(layer.clone(), format!("{text}."));
    let refused = model.heads.choice_scores(&frozen, &processor, &altered, &choices);
    assert!(refused.is_err(), "a changed text was read from the frozen states");

    // Heads alone, trained on the frozen states, fit the lessons; the reader is not in the fit.
    let cases: Vec<Case<'_>> = lessons
        .iter()
        .map(|l| Case {
            bodies: &l.bodies,
            choice: &l.choice,
        })
        .collect();
    let heads = SemanticHeads::drawn(HEADS_DRAWN_FROM, &device.clone().autodiff());
    let mut nll = Vec::new();
    fit(
        heads,
        &frozen,
        &processor,
        &cases,
        &cases,
        // classified(measured_machine): two passes of the two lessons at the heads' own rate
        Fit {
            epochs: 2,
            batch: 2,
            rate: 3e-4,
            seed: 1,
        },
        |e| {
            let total: f64 = e.train.values().map(|f| f.nll).sum();
            eprintln!("pass {}: {} steps, train nll {total}", e.epoch, e.steps);
            nll.push(total);
            Ok(())
        },
    )?;
    let (first, last) = (nll.first().copied(), nll.last().copied());
    assert!(
        matches!((first, last), (Some(a), Some(b)) if b < a),
        "the heads did not fit the frozen states: {nll:?}"
    );
    Ok(())
}

const KXAHLGAME: &str = include_str!("../fixtures/kalshi_kxahlgame_markets_reply.json");

/// Six listings from tape0043. Two gas contracts write the same strike with
/// different names. This makes the word an independent slot shared by a
/// basketball spread settled on "Yes" and two earnings contracts settled on
/// 4.8. Only the latter two supply the difference from the numeric strike.
#[test]
fn a_word_and_a_number_can_settle_listings_with_the_same_written_slots() {
    let mut reply: Value = serde_json::from_str(include_str!("../fixtures/kalshi_mixed_histories.json"))
        .expect("recorded markets");
    for _ in 0..2 {
        let (_, one) = folded(&serde_json::to_vec(&reply).expect("markets"));
        let placements = one.placements().expect("every placement");
        assert_eq!(placements.len(), 6);
        let determined: Vec<_> = placements.iter().filter(|p| p.determined).collect();
        assert_eq!(determined.len(), 3);
        let names: BTreeSet<_> = determined.iter().map(|p| p.construction).collect();
        assert_eq!(names.len(), 1, "{names:?}");
        let name = names.first().expect("one construction");
        let (_, fields) = name.rsplit_once(" | writes ").expect("written slots");
        assert_eq!(fields, "floor strike, yes_sub_title");
        let lowered = one.lowered().expect("lower mixed histories");
        for claim in &lowered.claims {
            if claim.claim.code == "KXNCAAMBSPREAD-26MAR20WRSTUVA-UVA5" {
                for program in &claim.programs {
                    assert!(!program.ports().contains("underlying-slot0"));
                }
            }
        }
        reply["markets"].as_array_mut().expect("markets").reverse();
    }
}

/// A market whose outcome is a word is tried on the word its settlement states: real KXAHLGAME
/// games, each market's yes_sub_title naming a team (the outcome Kalshi's declaration names) and
/// its expiration_value the team that won. Every settlement is a trial, the series' markets are
/// one construction writing the outcome's name, and every program of it reads whether the stated
/// word is that name. Adversarial: the same frames with the declaration's outcome role taken
/// away are untried, as words were before it.
#[test]
fn a_market_whose_outcome_is_a_word_is_tried_on_the_word_its_settlement_states() {
    use reading::semantic::determination::{port_name, Port};
    let reply: Value = serde_json::from_str(KXAHLGAME).expect("the reply");
    let markets = reply["markets"].as_array().expect("markets").len();
    let (_, one) = folded_on(&[("rest/markets", KXAHLGAME.as_bytes())]);
    let census = one.census();
    eprintln!("{census:?}");
    assert_eq!(census.untried.get("Word"), None, "{:?}", census.untried);
    assert_eq!(census.trials, markets);
    let writing: Vec<(&str, usize)> = one
        .constructions()
        .filter(|(name, _)| name.rsplit_once(" | ").map(|(_, w)| w) == Some("writes yes_sub_title"))
        .collect();
    assert_eq!(writing.len(), 1, "{writing:?}");
    assert_eq!(writing.first().map(|(_, n)| *n), Some(markets));
    assert!(census.explained_constructions >= 1, "{census:?}");
    let lowered = one.lowered().expect("lowered");
    let is_slot = port_name(Port::IsSlot(0));
    assert_eq!(lowered.claims.len(), markets);
    for c in &lowered.claims {
        assert!(!c.programs.is_empty(), "{} is read", c.claim.code);
        assert!(
            c.programs.iter().all(|p| p.ports().contains(is_slot.as_str())),
            "{} is read by whether the stated word is its own team",
            c.claim.code
        );
    }

    // The same frames, the outcome's role taken out of every declaration.
    let mut view = view::Folded::default();
    let mut bare = SystemOne::new("system-one test").expect("a version");
    let dir = codec::terms::locate_sources_dir().expect("rows/sources");
    for f in codec::provenance::load_scoped_bundle(&dir, |_| false)
        .expect("the declarations")
        .frames
    {
        frame(&mut view, &mut bare, &f.origin, &f.channel, &f.payload);
    }
    let role = exact::name::Quantity::of(exact::name::Scoped::of(b"term", b"outcome"));
    let events: Vec<view::Event> = codec::declared_frame("kalshi", "rest/markets", "", 1, KXAHLGAME.as_bytes())
        .expect("a declared frame")
        .into_iter()
        .map(|mut e| {
            if let view::Event::ListingDeclared { params, .. } = &mut e {
                params.retain(|p| p.quantity != role);
            }
            e
        })
        .collect();
    let stamp = Stamp {
        monotonic_ns: view.cut_u64(),
        wall_ns: 1_797_134_400_000_000_000,
    };
    let seq = view.cut_u64();
    for ev in &events {
        view.apply(seq, stamp, ev);
    }
    bare.apply_transition(&view, &events).expect("the fold takes the frame");
    assert_eq!(bare.census().untried.get("Word"), Some(&markets));
}

const COMBINATIONS: &str = include_str!("../fixtures/kalshi_combinations_reply.json");

/// Two settled Kalshi combinations with their settled legs, every field as the venue served them
/// on 14 December 2026: one of two legs that pays when every leg does, and one of the one-miss
/// collection, three legs, that paid with exactly one leg missed. Each declares its legs and its
/// allowed misses, so each is stated as a certified function of its legs, and what each paid is
/// what its function pays at what its legs paid. A combination said to have paid otherwise is a
/// violation of its factor.
#[test]
fn a_combination_is_a_certified_function_of_the_legs_it_declares() {
    let (_, one) = folded(COMBINATIONS.as_bytes());
    let census = one.census();
    eprintln!("{census:?}");
    assert_eq!(census.listings, 7);
    assert_eq!(census.combinations, 2);
    assert_eq!(census.combination_factors, 2);
    let lowered = one.lowered().expect("lowered");
    let functions: Vec<_> = lowered
        .factors
        .iter()
        .filter(|f| matches!(f.allowed, Allowed::Function { .. }))
        .collect();
    assert_eq!(functions.len(), 2);
    for f in &functions {
        assert!(f.authorities.iter().all(WallAuthority::certified));
        // Entering a component through a leg must also reach its output.
        let leg = f.claims.first().expect("a combination leg");
        let agreement = exact::name::Agreement::of(exact::name::Scoped::of(
            leg.registry.as_bytes(), leg.code.as_bytes(),
        ));
        let scope = one.factor_scope(&[agreement]).expect("leg closure");
        let component = one.lower_changed(&scope).expect("leg component");
        assert!(component.factors.iter().any(|other| other.claims == f.claims));
        // The legs, then the combination itself.
        assert!(f.claims.len() == 3 || f.claims.len() == 4, "{}", f.claims.len());
    }
    // Each combination is read by its legs' function alone: no reading over its texts, and its
    // determination counted, by why, as no trial of one.
    let combos: Vec<&ClaimKey> = functions.iter().filter_map(|f| f.claims.last()).collect();
    assert!(lowered.claims.iter().all(|c| !combos.contains(&&c.claim)));
    assert_eq!(census.untried.get("Combination"), Some(&2), "{:?}", census.untried);
    let reply: Value = serde_json::from_str(COMBINATIONS).expect("the reply");
    let realized = paid(&reply);
    let held = check_factors(&lowered.factors, &realized);
    assert_eq!((held.checked, held.violations.len()), (2, 0));

    // Adversarial: the plain combination, whose legs all paid, said to have paid nothing.
    let mut wrong = realized.clone();
    let plain = functions
        .iter()
        .find(|f| f.claims.len() == 3)
        .and_then(|f| f.claims.last())
        .expect("the two-leg combination");
    wrong.insert(plain.clone(), Q::zero());
    let refused = check_factors(&lowered.factors, &wrong);
    assert_eq!((refused.checked, refused.violations.len()), (2, 1));
}

/// Every value CF Benchmarks' 23 real-time indices took at each whole second from 05:58:58Z to
/// 06:00:01Z on 14 December 2026, as Kalshi relayed them on its `cfbenchmarks_value` channel and
/// tape 0536Z recorded them: `[index, milliseconds, value]`, the values as the decimal strings
/// Kalshi sent.
const RELAYED: &str = include_str!("../fixtures/kalshi_relayed_cf_benchmarks_values.json");

/// A relayed value as the fold meets it once Kalshi's declaration names the channel's publisher:
/// the publisher's own statement of its series (`codec::relay`).
fn relayed(index: &str, ms: u64, value: &str) -> view::Event {
    use exact::instant::{Precision, UtcInstant};
    use exact::name::{Asset, Clock, Party, Quantity, Scoped};
    use exact::num::{Int, Mag, PosMag, PosQ, Sign};
    use exact::unit::{Denominator, Dimension, UnitSpec};
    view::Event::StreamTick {
        party: Party::of(Scoped::of(b"publisher", b"cf benchmarks")),
        quantity: Quantity::of(Scoped::of(b"cf benchmarks", index.as_bytes())),
        stream_label: index.to_owned(),
        value: reading::quantity::quantity(value).expect("a decimal"),
        unit: UnitSpec::of(
            Dimension::Asset {
                asset: Asset::of(Scoped::of(b"asset", b"USD")),
            },
            Denominator::One,
            PosQ::one(),
        ),
        valid_at: Some(UtcInstant::on(
            Clock::of(Scoped::of(b"clock", b"cfbenchmarks")),
            Int::of(Sign::Pos, Mag::from_u128(u128::from(ms) * 1_000_000)),
            Precision::of(PosMag::from_u64(1_000_000).expect("positive")),
        )),
    }
}

/// The hour's ladder, with its governing documents, and the relayed values folded before its
/// event reply, each value changed by `change` first.
fn ladder_on_ticks(fixture: &Value, change: impl Fn(&str, u64, &str) -> String) -> (view::Folded, SystemOne) {
    let series = serde_json::to_vec(&fixture["series"]).expect("the series reply");
    let event = serde_json::to_vec(&fixture["events_settled"]).expect("the event reply");
    let (mut view, mut one) = folded_on(&[("rest/series", &series)]);
    for (url, body) in GOVERNING {
        frame(&mut view, &mut one, "issuer", "http/governing", &governing_record(url, body));
    }
    let ticks: Vec<(String, u64, String)> = serde_json::from_str(RELAYED).expect("the relayed values");
    let events: Vec<view::Event> = ticks
        .iter()
        .map(|(index, ms, value)| relayed(index, *ms, &change(index, *ms, value)))
        .collect();
    one.apply_transition(&view, &events).expect("the fold takes the ticks");
    frame(&mut view, &mut one, "kalshi", "rest/events_settled", &event);
    (view, one)
}

/// The ETH hour that closed at the same instant, 06:00Z on 14 December 2026: 300 markets, each
/// settled at 1478.07 by its text's "Ethereum Real-Time Index (ERTI)", an identifier Kalshi relays
/// no series under. Its series reply and the event reply as Kalshi served them on 16 December.
const LADDER_ETH: &str = include_str!("../fixtures/kalshi_kxethd_event_reply.json");

/// The two governing documents every KXETHD market names, as Kalshi served them on 16 December.
const GOVERNING_ETH: [(&str, &[u8]); 2] = [
    (
        "https://assets.kalshi.com/contract_terms/ETH.pdf",
        include_bytes!("../fixtures/kalshi_contract_terms_ETH.pdf"),
    ),
    (
        "https://assets.kalshi.com/regulatory/product-certifications/ETH.pdf",
        include_bytes!("../fixtures/kalshi_product_certification_ETH.pdf"),
    ),
];

/// A ladder's replies and the governing documents its markets name.
type Ladder<'a> = (&'a Value, &'a [(&'a str, &'a [u8])]);
/// A fixing as (series, seconds, closure, places).
type Fixing = (String, Q, Vec<u8>, Q);
/// What a test does to one relayed value: keep it, change it, or drop it.
type Change = fn(&str, u64, &str) -> Option<String>;

/// The relayed values as a later tape carries them, each kept, changed or dropped by `change`.
fn carried_relay(change: impl Fn(&str, u64, &str) -> Option<String>) -> reading::semantic::observed::Carried {
    let ticks: Vec<(String, u64, String)> = serde_json::from_str(RELAYED).expect("the relayed values");
    let mut by: BTreeMap<String, BTreeMap<i64, Q>> = BTreeMap::new();
    for (index, ms, value) in &ticks {
        if let Some(value) = change(index, *ms, value) {
            let second = i64::try_from(*ms / 1000).expect("a second");
            by.entry(index.clone()).or_default()
                .insert(second, reading::quantity::quantity(&value).expect("a decimal"));
        }
    }
    by.into_iter()
        .map(|(index, seconds)| {
            let first = *seconds.keys().next().expect("a value");
            let last = *seconds.keys().last().expect("a value");
            let values = (first..=last).map(|s| seconds.get(&s).cloned()).collect();
            ("cf benchmarks".to_owned(), index, first, values)
        })
        .collect()
}

/// A fresh tape whose only publisher values are `carried`: the venue's declarations, each
/// ladder's series reply and governing documents, then each ladder's event reply, in `order`.
fn ladders_carried(
    carried: &reading::semantic::observed::Carried,
    ladders: &[Ladder<'_>],
    order: &[usize],
) -> (view::Folded, SystemOne) {
    let (mut view, mut one) = folded_carrying(carried, &[]);
    for (fixture, governing) in ladders {
        let series = serde_json::to_vec(&fixture["series"]).expect("the series reply");
        frame(&mut view, &mut one, "kalshi", "rest/series", &series);
        for (url, body) in *governing {
            frame(&mut view, &mut one, "issuer", "http/governing", &governing_record(url, body));
        }
    }
    for &i in order {
        let event = serde_json::to_vec(&ladders[i].0["events_settled"]).expect("the event reply");
        frame(&mut view, &mut one, "kalshi", "rest/events_settled", &event);
    }
    (view, one)
}

/// The BTC ladder with one market of the next hour, still open, under the same construction.
fn with_next_hour_open(fixture: &Value) -> Value {
    let mut out = fixture.clone();
    let event = out["events_settled"]["events"][0].clone();
    let settled = &event["markets"][0];
    let mut open = moved(
        settled,
        &[("1 AM EST", "2 AM EST"), ("2026-12-14T06:", "2026-12-14T07:"), ("26DEC1401", "26DEC1402")],
        &settled["ticker"].as_str().expect("a ticker").replace("26DEC1401", "26DEC1402"),
        "KXBTCD-26DEC1402",
    );
    let fields = open.as_object_mut().expect("a market");
    for settled_only in ["result", "expiration_value", "settlement_value", "settlement_value_dollars", "settlement_ts"] {
        fields.remove(settled_only);
    }
    fields.insert("status".into(), json!("active"));
    let mut next = event.clone();
    next["event_ticker"] = json!("KXBTCD-26DEC1402");
    next["markets"] = json!([open]);
    out["events_settled"]["events"].as_array_mut().expect("events").push(next);
    out
}

/// The fixing a claim reads, as (series, seconds, closure, places), where it reads one.
fn fixing_of(claim: &reading::semantic::egraph::LoweredClaim) -> Option<Fixing> {
    use exact::schema::ParamValue;
    let term = claim.observation_term.as_ref()?;
    let key = |code: &[u8]| (b"parameter".to_vec(), code.to_vec());
    let mean = term.fixing.operators.first()?;
    let ParamValue::Scalar { value: seconds } = mean.params.get(&key(b"seconds"))? else { return None };
    let ParamValue::Quantity { quantity } = mean.params.get(&key(b"interval"))? else { return None };
    let round = term.fixing.operators.get(1)?;
    let ParamValue::Scalar { value: places } = round.params.get(&key(b"places"))? else { return None };
    Some((term.fixing.series.id.clone(), seconds.clone(), quantity.id().code().to_vec(), places.clone()))
}

/// A fresh tape that carries the publisher values an earlier one recorded reads, from its first
/// receipts, the fixing each ladder's recorded settlement reproduces, on real data.
///
/// Cold equals carried: the BTC ladder over the carried values reads exactly what it reads over
/// the same values folded as the tape's own ticks. Cut 0: the next hour's open KXBTCD market reads
/// BRTI's 60-second mean at its own close before any of its own values exist. ERTI: the ETH
/// ladder's text names no relayed series; of the 23 carried, only ETHUSD_RTI reproduces 1478.07,
/// and its one release leaves 1-, 2- and 60-second windows that the BTC group's identified window
/// chooses among, in either order. Adversarial: one carried BRTI value in the window changed, or
/// one second of it missing, and no BTC market reads a fixing.
#[test]
fn carried_ticks_read_each_ladder_s_fixing_from_the_tape_s_first_receipts() -> Result<(), String> {
    let btc: Value = serde_json::from_str(LADDER).expect("the BTC hour");
    let eth: Value = serde_json::from_str(LADDER_ETH).expect("the ETH hour");
    let carried = carried_relay(|_, _, value| Some(value.to_owned()));

    let (_, live) = ladder_on_ticks(&btc, |_, _, value| value.to_owned());
    let (_, cold) = ladders_carried(&carried, &[(&btc, &GOVERNING)], &[0]);
    assert_eq!(cold.census().observed, live.census().observed);
    same_relation(&cold.lowered()?, &live.lowered()?)?;

    let brti = |seconds: u64| Some(("BRTI".to_owned(), Q::from_u64(seconds), b"start_closed_end_open".to_vec(), Q::from_u64(2)));
    let next = with_next_hour_open(&btc);
    let (_, one) = ladders_carried(&carried, &[(&next, &GOVERNING)], &[0]);
    let lowered = one.lowered()?;
    let open: Vec<_> = lowered.claims.iter().filter(|c| c.claim.code.split('-').nth(1) == Some("26DEC1402")).collect();
    assert_eq!(open.len(), 1);
    assert!(fixing_of(open[0]) == brti(60), "the open market reads BRTI's 60-second mean");
    let close_ms = 1_797_231_600_000u64;
    let term = open[0].observation_term.as_ref().expect("a fixing");
    let exact::schema::ParamValue::Instant { value: end } =
        &term.fixing.operators[0].params[&(b"parameter".to_vec(), b"end".to_vec())]
    else {
        return Err("a window end that is no instant".into());
    };
    assert!(end.ticks_ns().to_q() == Q::from_u64(close_ms).mul(&Q::from_u64(1_000_000)));

    let ethusd = Some(("ETHUSD_RTI".to_owned(), Q::from_u64(60), b"start_closed_end_open".to_vec(), Q::from_u64(2)));
    let ladders: [Ladder<'_>; 2] = [(&btc, &GOVERNING), (&eth, &GOVERNING_ETH)];
    let (_, forward) = ladders_carried(&carried, &ladders, &[0, 1]);
    let (_, backward) = ladders_carried(&carried, &ladders, &[1, 0]);
    for one in [&forward, &backward] {
        let lowered = one.lowered()?;
        let read = |prefix: &str| lowered.claims.iter()
            .filter(|c| c.claim.code.split('-').next() == Some(prefix))
            .map(fixing_of)
            .collect::<Vec<_>>();
        assert!(read("KXBTCD") == vec![brti(60); 188], "every KXBTCD market reads BRTI");
        assert!(read("KXETHD") == vec![ethusd.clone(); 300], "every KXETHD market reads ETHUSD_RTI");
    }
    same_relation(&forward.lowered()?, &backward.lowered()?)?;
    let (_, alone) = ladders_carried(&carried, &[(&eth, &GOVERNING_ETH)], &[0]);
    assert!(alone.lowered()?.claims.iter().all(|c| fixing_of(c).is_none()));

    // 05:59:30Z, inside the BTC hour's window [05:59:00Z, 06:00:00Z).
    let inside = 1_797_227_970_000u64;
    assert!(inside >= close_ms - 3_600_000 - 60_000 && inside < close_ms - 3_600_000);
    let changes: [Change; 2] = [
        // One dollar more on one second moves the mean by 1/60, past the stated cent.
        |index, ms, value| {
            if index != "BRTI" || ms != 1_797_227_970_000 {
                return Some(value.to_owned());
            }
            let (whole, cents) = value.split_once('.').expect("a decimal");
            Some(format!("{}.{cents}", whole.parse::<u64>().expect("whole dollars") + 1))
        },
        |index, ms, value| (index != "BRTI" || ms != 1_797_227_970_000).then(|| value.to_owned()),
    ];
    for change in changes {
        let (_, one) = ladders_carried(&carried_relay(change), &[(&btc, &GOVERNING)], &[0]);
        assert!(one.lowered()?.claims.iter().all(|c| fixing_of(c).is_none()));
    }
    Ok(())
}

/// This checkout's reader edition (`deploy/system-one`).
fn edition() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../deploy/system-one")
}

/// Venue declarations loaded from `rows/sources/*.json` for decoding raw-reply witnesses.
fn edition_declarations() -> Result<Vec<view::Event>, String> {
    let dir = codec::terms::locate_sources_dir().ok_or("no rows/sources")?;
    let bundle = codec::provenance::load_scoped_bundle(&dir, |origin| origin == "kalshi")
        .map_err(|e| e.to_string())?;
    let mut out = Vec::new();
    for (i, frame) in bundle.frames.iter().enumerate() {
        let seq = u64::try_from(i).map_err(|_| "decl overflow")? + 1;
        out.extend(
            codec::declared_frame(&frame.origin, &frame.channel, "", seq, &frame.payload)
                .map_err(|e| e.to_string())?,
        );
    }
    Ok(out)
}

/// Open this checkout's reader edition (`deploy/system-one/manifest.json`) with its pinned
/// raw-reply witness and verified Axis 1 partition shards.
fn open_edition() -> Result<SystemOne, String> {
    let manifest = edition().join("manifest.json");
    let declarations = edition_declarations()?;
    let mut decode = |origin: &str, channel: &str, seq: u64, payload: &[u8]| {
        codec::declared_frame(origin, channel, "", seq, payload).map_err(|e| e.to_string())
    };
    reading::semantic::native::open_with_witness(
        "system-one test",
        std::sync::Arc::new(|_| Err("inline archive".into())),
        Some(&manifest),
        &declarations,
        &mut decode,
    )
}

/// The witness the edition's manifest pins.
fn edition_witness() -> Result<reading::semantic::witness::Witness, String> {
    let manifest: Value = serde_json::from_slice(
        &std::fs::read(edition().join("manifest.json")).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;
    let pin = manifest["witness"].as_str().ok_or("the edition pins no witness")?;
    reading::semantic::witness::Witness::read(&std::fs::read(edition().join(pin)).map_err(|e| e.to_string())?)
}

/// Each witnessed family, its event at 2026-12-16T16:00Z and the next one, the index its
/// settlements reproduce, and the places they are written to.
const WITNESSED: [(&str, &str, &str, &str, u64); 17] = [
    ("KXBTCD", "26DEC1611", "26DEC1612", "BRTI", 2), ("KXETHD", "26DEC1611", "26DEC1612", "ETHUSD_RTI", 2),
    ("KXSOLD", "26DEC1611", "26DEC1612", "SOLUSD_RTI", 4), ("KXXRPD", "26DEC1611", "26DEC1612", "XRPUSD_RTI", 4),
    ("KXDOGED", "26DEC1611", "26DEC1612", "DOGEUSD_RTI", 7), ("KXHYPED", "26DEC1611", "26DEC1612", "HYPEUSD_RTI", 4),
    ("KXBTC", "26DEC1611", "26DEC1612", "BRTI", 2), ("KXETH", "26DEC1611", "26DEC1612", "ETHUSD_RTI", 2),
    ("KXSOLE", "26DEC1611", "26DEC1612", "SOLUSD_RTI", 4), ("KXXRP", "26DEC1611", "26DEC1612", "XRPUSD_RTI", 4),
    ("KXDOGE", "26DEC1611", "26DEC1612", "DOGEUSD_RTI", 7),
    ("KXBTC15M", "26DEC161100", "26DEC161115", "BRTI", 2), ("KXETH15M", "26DEC161100", "26DEC161115", "ETHUSD_RTI", 2),
    ("KXSOL15M", "26DEC161100", "26DEC161115", "SOLUSD_RTI", 4), ("KXXRP15M", "26DEC161100", "26DEC161115", "XRPUSD_RTI", 4),
    ("KXDOGE15M", "26DEC161100", "26DEC161115", "DOGEUSD_RTI", 7), ("KXHYPE15M", "26DEC161100", "26DEC161115", "HYPEUSD_RTI", 4),
];

/// A fresh tape folded by `one`: the venue's declarations, each family's series, the settlements
/// its first walk brings (each family's real event after the witnessed ones, at 17:00Z or 16:15Z
/// on 16 December, whose windows no value of the witness or the tape holds), then each family's
/// event of 2026-12-17T16:00Z, still open, with no publisher value of its own.
fn fresh_tape(one: SystemOne) -> Result<SystemOne, String> {
    fresh_tape_and(one, |_, _| Ok(()))
}

/// [`fresh_tape`], then whatever `after` folds on the same view.
fn fresh_tape_and(
    mut one: SystemOne,
    after: impl FnOnce(&mut view::Folded, &mut SystemOne) -> Result<(), String>,
) -> Result<SystemOne, String> {
    let read = |path: std::path::PathBuf| std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()));
    let mut view = view::Folded::default();
    let dir = codec::terms::locate_sources_dir().ok_or("rows/sources")?;
    for f in codec::provenance::load_scoped_bundle(&dir, |_| false).map_err(|e| e.to_string())?.frames {
        frame(&mut view, &mut one, &f.origin, &f.channel, &f.payload);
    }
    let inputs = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence/fixtures/witness");
    let walk = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/witness_walk");
    for (family, witnessed, later, _, _) in WITNESSED {
        frame(&mut view, &mut one, "kalshi", "rest/series", &read(inputs.join(format!("series_{family}.json")))?);
        frame(&mut view, &mut one, "kalshi", "rest/events_settled", &read(walk.join(format!("events_settled_{family}-{later}.json")))?);
        let settled: Value = serde_json::from_slice(&read(inputs.join(format!("events_settled_{family}-{witnessed}.json")))?)
            .map_err(|e| e.to_string())?;
        let next = witnessed.replace("26DEC16", "26DEC17");
        let mut event = settled["events"][0].clone();
        let mut opened = Vec::new();
        for market in event["markets"].as_array().ok_or("markets")? {
            let ticker = market["ticker"].as_str().ok_or("a ticker")?.replace(witnessed, &next);
            let mut open = moved(
                market,
                &[("Dec 16", "Dec 17"), ("December 16", "December 17"), ("2026-12-16T", "2026-12-17T"), (witnessed, &next)],
                &ticker,
                &format!("{family}-{next}"),
            );
            let fields = open.as_object_mut().ok_or("a market")?;
            for settled_only in ["result", "expiration_value", "settlement_value", "settlement_value_dollars", "settlement_ts"] {
                fields.remove(settled_only);
            }
            fields.insert("status".into(), json!("active"));
            opened.push(open);
        }
        event["event_ticker"] = json!(format!("{family}-{next}"));
        event["markets"] = json!(opened);
        let reply = serde_json::to_vec(&json!({"cursor": "", "events": [event]})).map_err(|e| e.to_string())?;
        frame(&mut view, &mut one, "kalshi", "rest/events", &reply);
    }
    after(&mut view, &mut one)?;
    Ok(one)
}

/// Each family's open markets of 2026-12-17T16:00Z, as `one` lowers them.
fn open_of<'a>(
    lowered: &'a reading::semantic::egraph::LoweredJointRelation,
    family: &str,
) -> Vec<&'a reading::semantic::egraph::LoweredClaim> {
    lowered.claims.iter()
        .filter(|c| c.claim.code.split('-').next() == Some(family))
        .filter(|c| c.claim.code.split('-').nth(1).is_some_and(|e| e.split_at(5).0 == "26DEC" && e.split_at(5).1.split_at(2).0 == "17"))
        .collect()
}

/// A fresh tape opened with this checkout's reader edition (`native::open`, its document index
/// and the witness its manifest pins) reads, from its first receipts, each family's fixing at
/// its own instant: every open market of every witnessed family, at an hour no value of which
/// the tape holds, reads its index's 60-second mean over [close - 60 s, close) at the places the
/// family's settlements are written to. KXETHD, KXETH and the quarter-hour families name no
/// relayed series; their witnessed settlements leave ETHUSD_RTI and the rest. The same tape read
/// without the witness reads no fixing for any of them; a witness with one BRTI second changed
/// leaves no BTC family a fixing.
#[test]
fn a_fresh_tape_reads_each_family_s_fixing_from_the_edition_s_witness() -> Result<(), String> {
    use exact::amount::NearestRule;
    use view::terms::FixingRounding;

    let opened = open_edition()?;
    // Verify the v2 raw-reply witness also compiles Pyth point-in-time families (1s, zero
    // blanket `wholes.insert(1)`, zero phrase matchers) purely from System One's Axis 1 bundle.
    let identified = opened.identified_fixings();
    for pyth_id in ["InterestRate.US5Y", "InterestRate.US10Y", "InterestRate.US30Y", "Metal.Index.SILVER/USD"] {
        assert!(
            identified.iter().any(|g| {
                g.series.publisher == b"pyth"
                    && g.series.id == pyth_id
                    && g.shape.seconds == 1
                    && g.trials >= 2
            }),
            "Pyth {pyth_id} must compile 1s fixing with >=2 trials via Axis 1 partitions"
        );
    }
    let one = fresh_tape(opened)?;
    let lowered = one.lowered()?;
    for (family, _, _, index, places) in WITNESSED {
        let open = open_of(&lowered, family);
        assert!(!open.is_empty(), "{family}: open markets lowered");
        let expected = Some((index.to_owned(), Q::from_u64(60), b"start_closed_end_open".to_vec(), Q::from_u64(places)));
        for claim in open {
            assert!(fixing_of(claim) == expected, "{}: {index}'s 60-second mean at {places} places", claim.claim.code);
            let term = claim.observation_term.as_ref().ok_or("observation term")?;
            assert!(term.basis.as_ref().is_some_and(WallAuthority::certified), "{}: compiled authority", claim.claim.code);
            if matches!(
                family,
                "KXBTCD" | "KXBTC" | "KXBTC15M" | "KXETHD" | "KXETH" | "KXETH15M"
                    | "KXDOGED" | "KXDOGE" | "KXDOGE15M" | "KXHYPED" | "KXHYPE15M"
            ) {
                let (_, round) = FixingRounding::split_fixing(&term.fixing).map_err(str::to_owned)?;
                assert!(
                    round.map(|r| r.mode) == Some(NearestRule::HalfUp),
                    "{}: real even-digit tie in v2 witness must compile HalfUp at cut 0",
                    claim.claim.code
                );
            }
        }
    }

    let without = fresh_tape(SystemOne::new("system-one test")?)?;
    let lowered = without.lowered()?;
    for (family, _, _, _, _) in WITNESSED {
        assert!(open_of(&lowered, family).iter().all(|c| fixing_of(c).is_none()), "{family}: no fixing without the witness");
    }

    let witness = edition_witness()?;
    let mut changed = reading::semantic::witness::Witness::read(&witness.bytes())?;
    let mut corrupted = 0usize;
    for (_, id, _, values) in &mut changed.carried {
        if id == "BRTI" {
            for slot in values.iter_mut() {
                if let Some(value) = slot.as_ref() {
                    *slot = Some(value.add(&Q::from_u64(100)));
                    corrupted += 1;
                }
            }
        }
    }
    assert!(corrupted > 0, "v2 witness must carry BRTI ticks");
    let declarations = edition_declarations()?;
    let mut decode = |origin: &str, channel: &str, seq: u64, payload: &[u8]| {
        codec::declared_frame(origin, channel, "", seq, payload).map_err(|e| e.to_string())
    };
    let mut one = SystemOne::new("system-one test")?;
    one.witness_with(&changed, &declarations, &mut decode)?;
    let lowered = fresh_tape(one)?.lowered()?;
    for family in ["KXBTCD", "KXBTC", "KXBTC15M"] {
        assert!(open_of(&lowered, family).iter().all(|c| fixing_of(c).is_none()), "{family}: no fixing from a changed witness");
    }
    Ok(())
}

/// On the recorded hour, change one measured settlement into a word-only
/// result as observed on the late governing-source receipt 2362553.
/// It can test word programs, but cannot validate a declared numeric award.
#[test]
fn word_only_trial_cannot_validate_late_measured_authority() -> Result<(), String> {
    let mut fixture: Value = serde_json::from_str(LADDER).expect("recorded ladder");
    let series = serde_json::to_vec(&fixture["series"]).expect("recorded series");
    let rows = fixture["events_settled"]["events"][0]["markets"].as_array_mut().expect("markets");
    rows.truncate(4);
    // Vary the outcome at a fixed strike so words form a separate slot.
    let other = rows[1]["ticker"].clone();
    rows[1] = rows[0].clone();
    rows[1]["ticker"] = other;
    rows[1]["yes_sub_title"] = json!("Yes");
    let number = rows[0]["expiration_value"].clone();
    rows[0]["expiration_value"] = json!("Yes");
    let fold = |licensed: bool| {
        let (mut view, mut one) = folded_on(&[("rest/series", &series)]);
        if licensed {
            for (url, body) in GOVERNING {
                frame(&mut view, &mut one, "issuer", "http/governing", &governing_record(url, body));
            }
        }
        let event = serde_json::to_vec(&fixture["events_settled"]).expect("settlements");
        frame(&mut view, &mut one, "kalshi", "rest/events_settled", &event);
        (view, one)
    };
    let (mut view, mut warm) = fold(false);
    let (_, cold) = fold(true);
    for (url, body) in GOVERNING {
        frame(&mut view, &mut warm, "issuer", "http/governing", &governing_record(url, body));
    }
    for one in [&warm, &cold] {
        let census = one.census();
        assert_eq!(census.trials, 4, "{census:?}");
        assert_eq!(census.contradicted, 0);
        assert_eq!(census.declared_readings, 0);
        assert_eq!(census.undeclared.get("settlement did not state input underlying"), Some(&1));
        assert!(one.lowered()?.factors.iter().all(|factor| !factor.authorities.iter().all(WallAuthority::certified)));
    }
    fixture["events_settled"]["events"][0]["markets"][0]["expiration_value"] = number;
    let (_, corrected) = ladder(&fixture);
    assert_eq!(corrected.census().declared_readings, 4);
    assert!(corrected.census().undeclared.is_empty());
    assert!(reading::semantic::wire::relation_bytes(&warm.lowered()?) == reading::semantic::wire::relation_bytes(&cold.lowered()?));
    Ok(())
}

#[test]
fn revised_awards_are_checked_against_existing_trials_without_retraining() -> Result<(), String> {
    let fixture: Value = serde_json::from_str(LADDER).expect("recorded ladder");
    let (mut view, mut one) = ladder_on_ticks(&fixture, |_, _, value| value.to_owned());
    let listing = view.resolved_listings().next().ok_or("missing strike")?;
    let original = view.public_spec(&listing)?.ok_or("missing contract")?.0.clone();
    let mut reversed = original.clone();
    let view::terms::VenueTermRule::ContractSpec(spec) = &mut reversed.rule else {
        return Err("missing contract specification".into());
    };
    let shape = &mut spec.measured.as_mut().ok_or("missing award")?.shape;
    std::mem::swap(&mut shape.above, &mut shape.below);
    let initial = one.lowered()?;
    let before = one.census();
    assert_eq!(before.trials, 188);
    one.take_lessons();
    let mut publication = reading::semantic::publication::Publication::start(&mut one)?;
    for (term, contradicted) in [(reversed, 188), (original, 0)] {
        let seq = view.cut_u64();
        let event = view::Event::VenueTermDeclared(term);
        view.apply(seq, Stamp { monotonic_ns: seq, wall_ns: 1_797_134_400_000_000_000 }, &event);
        one.apply_transition(&view, [&event])?;
        let after = one.census();
        assert_eq!(after.contradicted, contradicted);
        assert_eq!(after.trials, before.trials);
        assert_eq!(after.observed, before.observed);
        assert!(one.take_lessons().is_empty());
        assert!(!publication.update(&mut one)?.is_empty());
        assert_eq!(publication.delta().changed_claims.len(), 188);
        same_relation(publication.snapshot(), &one.lowered()?)?;
        check_decision_counts(&mut one);
    }
    same_relation(publication.snapshot(), &initial)
}

/// The 188 markets of the real KXBTCD hour closing at 06:00Z each state the value they settled
/// on, 47432.19, and their text writes "(BRTI)", "sixty seconds" in words and "60 RTI prices" in
/// its secondary rules. With the values Kalshi relayed of all 23 indices folded first, the fold
/// names the one series whose identifier the text writes, searches every window ending at an
/// instant the markets declare and as long as a whole number their text writes, and holds each to
/// the stated value: one term is left. It is the mean of BRTI over the 60 seconds
/// `[close - 60 s, close)`, rounded to the two places the value is written with, and each
/// market's fixing is that term at its own close. The same mean computed here from the fixture
/// rounds to the stated value.
#[test]
fn an_hours_markets_read_the_fixing_their_recorded_value_reproduces_from_the_relayed_series() {
    use exact::num::{PosMag, PosQ, Sign};
    use exact::schema::ParamValue;
    let fixture: Value = serde_json::from_str(LADDER).expect("the fixture");
    let (mut view, mut one) = ladder_on_ticks(&fixture, |_, _, value| value.to_owned());
    let census = one.census();
    eprintln!("{:?}", census.observed);
    assert_eq!(census.observed.series, 23);
    assert_eq!(census.observed.values, 1472);
    assert_eq!(census.observed.groups, 1);
    assert_eq!(census.observed.explained, 1);
    assert_eq!(census.observed.determinations, 188);
    assert_eq!(census.observed.unheld_determinations, 0);
    // The second market folded is of a group no trial had reached yet (its strike had just made
    // the family's strike a coordinate): it was read at tick zero as its issuer's one term, and
    // its own stated value reproduced it.
    assert_eq!(
        census.observed.tick_zero_settled,
        BTreeMap::from([("kalshi source kalshi_rulebook".to_owned(), (1, 0))])
    );
    let lowered = one.lowered().expect("lowered");
    assert_eq!(lowered.claims.len(), 188);
    let key = |registry: &[u8], code: &[u8]| (registry.to_vec(), code.to_vec());
    // 2026-12-14T06:00:00Z.
    let close_ms = 1_797_228_000_000u64;
    for claim in &lowered.claims {
        let term = claim.observation_term.as_ref().expect("a fixing");
        assert!(term.fixing.series.publisher == key(b"publisher", b"cf benchmarks"));
        assert_eq!(term.fixing.series.id, "BRTI");
        assert_eq!(term.fixing.operators.len(), 2);
        let mean = &term.fixing.operators[0];
        assert!(mean.op == key(b"operator", b"trailing_mean"));
        let ParamValue::Instant { value: end } = &mean.params[&key(b"parameter", b"end")] else {
            panic!("a window end that is no instant");
        };
        assert!(
            end.ticks_ns().to_q()
                == Q::from_u64(close_ms).mul(&Q::from_u64(1_000_000))
        );
        assert!(
            mean.params[&key(b"parameter", b"seconds")] == ParamValue::Scalar { value: Q::from_u64(60) }
        );
        let ParamValue::Quantity { quantity } = &mean.params[&key(b"parameter", b"interval")] else {
            panic!("a closure that is no name");
        };
        assert_eq!(quantity.id().code(), b"start_closed_end_open");
        let round = &term.fixing.operators[1];
        assert!(round.op == key(b"operator", b"round"));
        assert!(
            round.params[&key(b"parameter", b"places")] == ParamValue::Scalar { value: Q::from_u64(2) }
        );
        // Compiled from the operands the listing's texts propose, held to the recorded values:
        // the 188 strikes settled on one fixing, one value reproduced.
        match term.basis.as_ref().expect("a basis") {
            WallAuthority::Compiled { evidence, .. } => {
                assert!(evidence.last().is_some_and(|e| e == "1 recorded values reproduced"), "{evidence:?}");
            }
            WallAuthority::VenueEnforced { .. } | WallAuthority::Inferred { .. } => {
                panic!("the term is compiled from the listing's corpus")
            }
        }
    }
    // The same mean, from the fixture's own values: it rounds to what every market states.
    let ticks: Vec<(String, u64, String)> = serde_json::from_str(RELAYED).expect("the relayed values");
    let window: Vec<Q> = ticks
        .iter()
        .filter(|(index, ms, _)| index == "BRTI" && *ms >= close_ms - 60_000 && *ms < close_ms)
        .map(|(_, _, value)| reading::quantity::quantity(value).expect("a decimal"))
        .collect();
    assert_eq!(window.len(), 60);
    let sum = window.iter().fold(Q::zero(), |acc, v| acc.add(v));
    let mean = sum.over(Sign::Pos, &PosQ::whole(PosMag::from_u64(60).expect("positive")));
    let cents = mean.mul(&Q::from_u64(100)).floored();
    let stated = reading::quantity::quantity(
        markets(&fixture)[0]["expiration_value"].as_str().expect("the stated value"),
    )
    .expect("a decimal");
    let low = cents.floor.to_q().over(Sign::Pos, &PosQ::whole(PosMag::from_u64(100).expect("positive")));
    assert!(matches!(cents.part, exact::num::Part::UnderHalf | exact::num::Part::Whole));
    assert!(low == stated);

    // Disputing the awards also retracts the issuer-level forecast score.
    let bytes = serde_json::to_vec(&fixture["events_settled"]).expect("event");
    let mut awards = codec::declared_frame("kalshi", "rest/events_settled", "", 1, &bytes).expect("frame");
    awards.retain(|event| matches!(event, view::Event::Determination { .. }));
    let seq = view.cut_u64();
    for event in &mut awards {
        if let view::Event::Determination { value, .. } = event {
            *value = if *value == Q::zero() { Q::one() } else { Q::zero() };
        }
        view.apply(seq, Stamp { monotonic_ns: seq, wall_ns: 1_797_134_400_000_000_000 }, event);
    }
    one.apply_transition(&view, &awards).expect("dispute");
    assert_eq!(one.census().observed.determinations, 0);
    assert!(one.census().observed.tick_zero_settled.is_empty());

    // Adversarial: one second of BRTI inside the window relayed a dollar higher. The mean moves
    // by a sixtieth of a dollar, past the stated value's rounding, so no window reproduces what
    // the markets state and none of them reads a fixing.
    let (_, one) = ladder_on_ticks(&fixture, |index, ms, value| {
        if index == "BRTI" && ms == close_ms - 30_000 {
            let moved = reading::quantity::quantity(value).expect("a decimal").add(&Q::one());
            reading::semantic::determination::number_text(&moved)
        } else {
            value.to_owned()
        }
    });
    let census = one.census();
    eprintln!("{:?}", census.observed);
    assert_eq!(census.observed.explained, 0);
    assert!(one
        .lowered()
        .expect("lowered")
        .claims
        .iter()
        .all(|c| c.observation_term.is_none()));

    // Adversarial: no series on the tape. Nothing is tracked, so nothing is read.
    let (_, one) = ladder(&fixture);
    assert_eq!(one.census().observed.series, 0);
    assert!(one
        .lowered()
        .expect("lowered")
        .claims
        .iter()
        .all(|c| c.observation_term.is_none()));
}

/// Whether two lowerings state the same claims and the same factors, whatever their order.
fn same_relation(a: &LoweredJointRelation, b: &LoweredJointRelation) -> Result<(), String> {
    use reading::semantic::egraph::{JointFactor, LoweredClaim};
    let claim = |x: &LoweredClaim, y: &LoweredClaim| {
        x.claim == y.claim
            && x.clause == y.clause
            && x.edge == y.edge
            && x.construction == y.construction
            && x.basis == y.basis
            && x.observation == y.observation
            && x.fixed == y.fixed
            && x.slots == y.slots
            && x.programs == y.programs
            && match (&x.observation_term, &y.observation_term) {
                (Some(p), Some(q)) => p.fixing == q.fixing && p.basis == q.basis,
                (None, None) => true,
                (Some(_), None) | (None, Some(_)) => false,
            }
    };
    let factor = |x: &JointFactor, y: &JointFactor| {
        x.declared_by == y.declared_by
            && x.claims == y.claims
            && x.observation == y.observation
            && x.allowed == y.allowed
            && x.authorities == y.authorities
    };
    if a.claims.len() != b.claims.len() {
        return Err(format!("{} claims against {}", a.claims.len(), b.claims.len()));
    }
    for x in &a.claims {
        if !b.claims.iter().any(|y| claim(x, y)) {
            return Err(format!("claim {} differs", x.claim.code));
        }
    }
    for (what, xs, ys) in [
        ("certified", &a.factors, &b.factors),
        ("credal", &a.credal_factors, &b.credal_factors),
    ] {
        if xs.len() != ys.len() {
            return Err(format!("{} {what} factors against {}", xs.len(), ys.len()));
        }
        for x in xs {
            if !ys.iter().any(|y| factor(x, y)) {
                return Err(format!("a {what} factor over {} claims differs", x.claims.len()));
            }
        }
    }
    if a.unlowered.len() != b.unlowered.len() {
        return Err(format!("{} unlowered against {}", a.unlowered.len(), b.unlowered.len()));
    }
    if a.coordinate_classes != b.coordinate_classes {
        return Err("the coordinate classes differ".into());
    }
    Ok(())
}

/// A lowering's bytes hold each program once: first a table of every program it names, by its
/// digest, then its lists, each use of a program as that digest. Read back, programs named
/// alike are one allocation. On the real KXHIGHNY fold. Adversarial: a table entry whose graph
/// is not its digest's, an entry the lists never name, and a use naming a program the table
/// lacks are each refused.
#[test]
fn a_lowering_s_program_table_holds_each_program_once_and_refuses_what_it_does_not_hold() {
    use reading::formula::{Graph, Program};
    use reading::semantic::egraph::LoweredReading;
    use reading::semantic::wire::{form, relation_bytes, relation_of};
    use view::encoding::Encoded;
    let (_, one) = folded(REPLY.as_bytes());
    let lowered = one.lowered().expect("lowered");
    let programs = lowered.programs();
    let named: usize = lowered.claims.iter().map(|c| c.programs.len()).sum();
    assert!(named > programs.len(), "claims name programs others name too");
    let stated = form();
    let bytes = relation_bytes(&lowered);
    let body = |table: &[([u8; 32], Graph)]| {
        let mut out = Vec::new();
        table.to_vec().encode(&mut out);
        lowered.coordinate_classes.encode(&mut out);
        lowered.claims.encode(&mut out);
        lowered.factors.encode(&mut out);
        lowered.credal_factors.encode(&mut out);
        lowered.walls.encode(&mut out);
        lowered.credal_walls.encode(&mut out);
        lowered.normative_programs.encode(&mut out);
        lowered.unlowered.encode(&mut out);
        out
    };
    let whole: Vec<([u8; 32], Graph)> =
        programs.iter().map(|(id, p)| (*id, p.graph().clone())).collect();
    assert_eq!(body(&whole), bytes, "the bytes are the table, then the lists");
    let back = relation_of(&bytes, &stated).expect("read back");
    assert_eq!(relation_bytes(&back), bytes);
    let mut first = BTreeMap::<[u8; 32], &Program>::new();
    for c in &back.claims {
        let read = match &c.reading {
            LoweredReading::Collapsed { program } => vec![program],
            LoweredReading::Competing { alternatives, .. } => alternatives.iter().map(|a| &a.program).collect(),
        };
        for p in c.programs.iter().chain(read) {
            let held = *first.entry(*p.id()).or_insert(p);
            assert!(held.shares(p), "a program named twice is one allocation");
        }
    }
    eprintln!(
        "{} bytes: {} programs held once, {named} named by {} claims",
        bytes.len(),
        programs.len(),
        lowered.claims.len()
    );
    let mut misnamed = whole.clone();
    misnamed[0].0[0] ^= 1;
    assert!(relation_of(&body(&misnamed), &stated).is_err(), "an entry under another's digest");
    let unnamed = Graph {
        requirements: Vec::new(),
        flows: Vec::new(),
    };
    let mut extra = whole.clone();
    extra.push((*Program::new(unnamed.clone()).id(), unnamed));
    assert!(relation_of(&body(&extra), &stated).is_err(), "an entry nothing names");
    assert!(relation_of(&body(&whole[1..]), &stated).is_err(), "a use the table lacks");
}


/// The catalog's bytes carry System One's lowering and its changes whole. Over the real KXHIGHNY
/// reply served seven markets to a frame and then the real combinations reply, a catalog logs the
/// scope of each frame's take, and two clients hold the lowering only through the wire's bytes:
/// one asks after every frame, one after every fifth. Each brings its relation to the catalog's
/// cut by the decoded scope and the decoded lowering of it, and at every cut either asks, its
/// relation is the whole lowering. The real BTC hour's ladder beside its relayed values carries
/// observation terms through the bytes, and every lowering read back writes the bytes it was
/// read from. Adversarial: bytes in another form, cut short, or a cut older than the log's
/// horizon are refused or sent to the whole lowering.
#[test]
fn the_catalog_s_bytes_carry_the_lowering_and_its_changes() {
    use reading::semantic::wire::{form, relation_bytes, relation_of, scope_bytes, scope_of, ChangeLog};
    let reply: Value = serde_json::from_str(REPLY).expect("the reply");
    let markets = reply["markets"].as_array().expect("markets");
    let (mut view, mut one) = folded_on(&[]);
    let stated = form();
    let whole_bytes = relation_bytes(&one.lowered().expect("lowered"));
    let mut every = relation_of(&whole_bytes, &stated).expect("the opening lowering");
    let mut fifth = relation_of(&whole_bytes, &stated).expect("the opening lowering");
    let mut catalog = relation_of(&whole_bytes, &stated).expect("the opening lowering");
    // The first take starts the record; the opening lowering already holds what it names.
    one.take_changed().expect("the declarations' changes");
    // classified(measured_machine): a log of four takes, so the fifth client's gaps outrun it
    let mut log = ChangeLog::new(0, 4).expect("a log");
    let mut bodies: Vec<Vec<u8>> = markets
        .chunks(7)
        .map(|chunk| serde_json::to_vec(&json!({ "markets": chunk, "cursor": "" })).expect("a frame"))
        .collect();
    bodies.push(COMBINATIONS.as_bytes().to_vec());
    let catch_up = |one: &SystemOne, log: &ChangeLog, held: &mut LoweredJointRelation, from: u64| -> bool {
        let Some(scope) = log.since(from) else {
            return false;
        };
        let replaced = one.lower_changed(&scope).expect("the changed clauses lowered");
        let scope = scope_of(&scope_bytes(&scope), &stated).expect("the scope read back");
        let replaced = relation_of(&relation_bytes(&replaced), &stated).expect("the change read back");
        held.replace(&scope, replaced);
        true
    };
    let mut fifth_at = 0u64;
    let mut whole_asks = 0;
    for (i, body) in bodies.iter().enumerate() {
        let cut = u64::try_from(i).expect("a cut") + 1;
        frame(&mut view, &mut one, "kalshi", "rest/markets", body);
        log.take(&mut one, &mut catalog, cut).expect("a take recorded");
        let whole = one.lowered().expect("lowered");
        same_relation(&catalog, &whole).expect("the catalog's own relation is the whole lowering");
        assert!(catch_up(&one, &log, &mut every, cut - 1), "the log reaches one frame back");
        same_relation(&every, &whole).expect("the client asking every frame holds the whole lowering");
        if cut % 5 == 0 || i + 1 == bodies.len() {
            if !catch_up(&one, &log, &mut fifth, fifth_at) {
                // Past the log's horizon: the catalog answers with the whole lowering.
                fifth = relation_of(&relation_bytes(&whole), &stated).expect("the whole lowering");
                whole_asks += 1;
            }
            same_relation(&fifth, &whole).expect("the client asking every fifth frame holds it too");
            fifth_at = cut;
        }
    }
    assert!(whole_asks > 0, "a gap past the horizon was sent the whole lowering");
    let last = one.lowered().expect("lowered");
    assert!(last.factors.iter().any(|f| matches!(f.allowed, Allowed::Function { .. })));
    let bytes = relation_bytes(&last);
    assert_eq!(relation_bytes(&relation_of(&bytes, &stated).expect("read back")), bytes);

    // Adversarial: another form, bytes cut short.
    let mut other = stated;
    other[0] ^= 1;
    assert!(relation_of(&bytes, &other).is_err());
    assert!(relation_of(&bytes[..bytes.len() - 1], &stated).is_err());
}

/// The catalog's bytes carry each claim's fixing: real KXBTCD strikes of one hour beside the CF
/// Benchmarks values Kalshi relayed for it, lowered with the fixing each reads, then written and
/// read back with every term whole.
#[test]
fn the_catalog_s_bytes_carry_each_claim_s_fixing() {
    use reading::semantic::wire::{form, relation_bytes, relation_of};
    let stated = form();
    let ticks: Vec<(String, u64, String)> = serde_json::from_str(RELAYED).expect("the relayed values");
    let (mut view, mut one) = folded_on(&[]);
    let events: Vec<view::Event> = ticks.iter().map(|(index, ms, value)| relayed(index, *ms, value)).collect();
    one.apply_transition(&view, &events).expect("the fold takes the ticks");
    let mut ladder: Value = serde_json::from_str(LADDER).expect("the ladder");
    // classified(measured_machine): two dozen of the hour's 188 strikes, each lowered with its 192 programs
    let strikes = 24;
    ladder["events_settled"]["events"][0]["markets"]
        .as_array_mut()
        .expect("the event's markets")
        .truncate(strikes);
    let series = serde_json::to_vec(&ladder["series"]).expect("the series reply");
    frame(&mut view, &mut one, "kalshi", "rest/series", &series);
    let event = serde_json::to_vec(&ladder["events_settled"]).expect("the event reply");
    frame(&mut view, &mut one, "kalshi", "rest/events_settled", &event);
    let lowered = one.lowered().expect("lowered");
    let terms = lowered.claims.iter().filter(|c| c.observation_term.is_some()).count();
    assert!(terms > 0, "the hour's claims read their fixing");
    let bytes = relation_bytes(&lowered);
    let back = relation_of(&bytes, &stated).expect("read back");
    assert_eq!(back.claims.iter().filter(|c| c.observation_term.is_some()).count(), terms);
    assert_eq!(relation_bytes(&back), bytes);
    eprintln!("{} bytes for {} claims, {terms} with their fixing", bytes.len(), lowered.claims.len());
}

fn check_decision_counts(one: &mut SystemOne) {
    let full = one.census();
    let kept = one.decision_census();
    assert_eq!(kept.listings, full.listings);
    assert_eq!(kept.unread, full.unread);
    assert_eq!(kept.determinations, full.determinations);
    assert_eq!(kept.trials, full.trials);
    assert_eq!(kept.untried, full.untried);
    assert_eq!(kept.constructions, full.constructions);
    assert_eq!(kept.explained_constructions, full.explained_constructions);
    assert_eq!(kept.unexplained_constructions, full.unexplained_constructions);
    assert_eq!(kept.readings, full.readings);
    assert_eq!(kept.without_program, full.without_program);
    assert_eq!(kept.unexplained, full.unexplained);
    assert_eq!(kept.refuted_kinds, full.refuted_kinds);
}

/// The fold's changes, taken after every frame and laid over one kept relation, give at every
/// frame the relation a whole lowering gives there. The real KXHIGHNY reply is served seven
/// markets to a frame (its 120 markets in the venue's order, so a day's six arrive across
/// frames, constructions gain coordinates and programs as they go, and every earlier claim's
/// factors are restated or left alone as the frame requires), then the real combinations reply
/// with its declared factors. At each of the frames the kept relation equals the whole one:
/// same claims, same factors in `Γ` and in `K`, same classes. A take right after a take names
/// no clause, and a relation that misses a frame's changes is not the whole one.
#[test]
fn the_changes_taken_after_each_frame_keep_a_relation_equal_to_the_whole_lowering() {
    let reply: Value = serde_json::from_str(REPLY).expect("the reply");
    let markets = reply["markets"].as_array().expect("markets");
    let (mut view, mut one) = folded_on(&[]);
    let mut kept = reading::semantic::publication::Publication::start(&mut one).expect("snapshot");
    let mut frames = 0;
    let mut restated = 0;
    let mut step = |view: &mut view::Folded, one: &mut SystemOne, kept: &mut reading::semantic::publication::Publication, body: Vec<u8>| {
        frame(view, one, "kalshi", "rest/markets", &body);
        check_decision_counts(one);
        // A scope may contain an unchanged sibling. Independently compare
        // all its readings and incident factors, retaining each multiplicity
        // and distinguishing a certified factor from a credal one.
        let incidence = |relation: &LoweredJointRelation| {
            use view::encoding::Encoded;
            let mut by_claim = BTreeMap::<_, Vec<Vec<u8>>>::new();
            for row in &relation.claims {
                let mut bytes = vec![0];
                row.encode(&mut bytes);
                by_claim.entry(row.claim.clone()).or_default().push(bytes);
            }
            for (tag, factors) in [(1, &relation.factors), (2, &relation.credal_factors)] {
                for factor in factors {
                    let mut bytes = vec![tag];
                    factor.encode(&mut bytes);
                    for claim in &factor.claims {
                        by_claim.entry(claim.clone()).or_default().push(bytes.clone());
                    }
                }
            }
            for rows in by_claim.values_mut() {
                rows.sort_unstable();
            }
            by_claim
        };
        let prior = kept.delta().revision;
        let before = incidence(kept.snapshot());
        let scope = kept.update(one).expect("the frame's changes");
        let after = incidence(kept.snapshot());
        let affected: BTreeSet<_> = before.keys().chain(after.keys())
            .filter(|key| before.get(*key) != after.get(*key)).cloned().collect();
        assert_eq!(kept.delta().changed_claims, affected);
        assert_eq!(kept.delta().parent, Some(prior));
        assert_eq!(kept.delta().revision, prior + 1);
        let mut totals = BTreeMap::new();
        for placement in one.placements().expect("placements") {
            if placement.determined {
                let name = format!("programs induced from the settled determinations of {}", placement.construction);
                *totals.entry(name).or_insert(0u64) += 1;
            }
        }
        for claim in &kept.snapshot().claims {
            if let Some(WallAuthority::Inferred { kind, pairs, .. }) = &claim.basis {
                if let Some(total) = totals.get(kind) {
                    assert_eq!(total, pairs, "all confirmations at this cut");
                }
            }
            let key = (claim.claim.registry.as_bytes().to_vec(), claim.claim.code.as_bytes().to_vec());
            assert!(kept.delta().readings(&key).any(|row| std::ptr::eq(row, claim)));
        }
        let current = kept.snapshot();
        let all = || current.factors.iter().chain(&current.credal_factors);
        let participants: std::collections::BTreeSet<_> = all().flat_map(|f| &f.claims).collect();
        for participant in participants {
            let key = (participant.registry.as_bytes().to_vec(), participant.code.as_bytes().to_vec());
            let expected = all().filter(|f| f.claims.contains(participant));
            assert!(kept.delta().factors(&key).map(std::ptr::from_ref).eq(expected.map(std::ptr::from_ref)));
        }
        let mut connected = scope.clone();
        one.expand_scope(&mut connected);
        same_relation(&kept.project(&connected), &one.lower_changed(&connected).expect("scope"))
            .expect("indexed component equals an independent lowering");
        restated += kept.delta().lowered_claims;
        let whole = one.lowered().expect("lowered");
        same_relation(kept.snapshot(), &whole).expect("the kept relation is the whole lowering");
        let rows = |factors: &[reading::semantic::egraph::JointFactor]| {
            factors.iter().map(|factor| match &factor.allowed {
                Allowed::Function { .. } => 0,
                Allowed::Rows(values) => values.len(),
            }).sum::<usize>()
        };
        assert_eq!(kept.totals().factor_rows, rows(&whole.factors));
        assert_eq!(kept.totals().credal_factor_rows, rows(&whole.credal_factors));
        assert_eq!(kept.totals().unlowered.values().sum::<usize>(), whole.unlowered.len());
        let delta = kept.delta().clone();
        let held = kept.snapshot().clone();
        assert!(kept.update(one).expect("no change").is_empty());
        assert!(std::sync::Arc::ptr_eq(&held, kept.snapshot()));
        assert!(std::sync::Arc::ptr_eq(&delta, kept.delta()));
        frames += 1;
    };
    for chunk in markets.chunks(7) {
        let body = serde_json::to_vec(&json!({ "markets": chunk, "cursor": "" })).expect("a frame");
        step(&mut view, &mut one, &mut kept, body);
    }
    // Adversarial: a relation that misses one frame's changes is not the whole lowering.
    let stale = one.lowered().expect("lowered");
    step(&mut view, &mut one, &mut kept, COMBINATIONS.as_bytes().to_vec());
    assert!(same_relation(&stale, &one.lowered().expect("lowered")).is_err());
    let keys = &kept.profile()["producer"]["text_keys"];
    assert!(keys["reused"].as_u64().unwrap() > 0);
    assert!(keys["recomputed"].as_u64().unwrap() > 0);
    let kept = kept.snapshot();
    eprintln!(
        "{frames} frames, {restated} claims restated in all, {} claims and {} + {} factors at the end",
        kept.claims.len(),
        kept.factors.len(),
        kept.credal_factors.len()
    );
    assert_eq!(frames, 19);
    assert!(kept.claims.len() >= 120);
    assert!(!kept.credal_factors.is_empty());
    assert!(kept.factors.iter().any(|f| f.declared_by.is_some()));
}

/// The real KXXRPD hour closing at 06:00Z on 14 December 2026: 72 markets, each stating 0.7857
/// (the control reads its first twelve).
const XRP: &str = include_str!("../fixtures/kalshi_kxxrpd_event_reply.json");

/// XRP's index moves less in a minute than its last written place, so at 0.7857 the mean over
/// [close − 60 s, close) and over (close − 60 s, close] both round to what the markets state: its
/// own settlements leave two windows, and alone it reads neither. The same issuer's KXBTCD hour,
/// folded beside it, identifies [close − 60 s, close) by its own values, and the XRP markets then
/// read that window, at their own four places, as the one their issuer's identified groups read:
/// credal, with their own counts. Without the BTC hour they read nothing.
#[test]
fn an_issuer_s_identified_window_chooses_among_windows_a_group_cannot_tell_apart() {
    use exact::schema::ParamValue;
    let key = |registry: &[u8], code: &[u8]| (registry.to_vec(), code.to_vec());
    let ticks: Vec<(String, u64, String)> = serde_json::from_str(RELAYED).expect("the relayed values");
    // Each hour's first markets: every market of an hour states its one fixing, so a few show
    // which windows reproduce it as well as all of them do.
    // classified(measured_machine): twelve markets an hour keep the gate's floor under 15 s
    const KEPT: usize = 12;
    let trimmed = |hour: &str| -> Value {
        let mut fixture: Value = serde_json::from_str(hour).expect("a fixture");
        if let Some(events) = fixture["events_settled"]["events"].as_array_mut() {
            for event in events {
                if let Some(markets) = event["markets"].as_array_mut() {
                    markets.truncate(KEPT);
                }
            }
        }
        fixture
    };
    // The venue's declarations, the relayed values, each hour's series, then each hour's event.
    let fold = |hours: &[&str]| -> SystemOne {
        let (mut view, mut one) = folded_on(&[]);
        let events: Vec<view::Event> = ticks
            .iter()
            .map(|(index, ms, value)| relayed(index, *ms, value))
            .collect();
        one.apply_transition(&view, &events).expect("the fold takes the ticks");
        let fixtures: Vec<Value> = hours.iter().map(|hour| trimmed(hour)).collect();
        for fixture in &fixtures {
            let series = serde_json::to_vec(&fixture["series"]).expect("the series reply");
            frame(&mut view, &mut one, "kalshi", "rest/series", &series);
        }
        let mut kept = reading::semantic::publication::Publication::start(&mut one).unwrap();
        for fixture in &fixtures {
            let event = serde_json::to_vec(&fixture["events_settled"]).expect("the event reply");
            frame(&mut view, &mut one, "kalshi", "rest/events_settled", &event);
            kept.update(&mut one).unwrap();
            same_relation(kept.snapshot(), &one.lowered().unwrap()).unwrap();
        }
        one
    };
    let xrp = trimmed(XRP);
    let xrp_tickers: BTreeSet<String> = markets(&xrp)
        .iter()
        .map(|m| m["ticker"].as_str().expect("a ticker").to_owned())
        .collect();
    let xrp_terms = |one: &SystemOne| -> Vec<Option<reading::semantic::observed::ReadFixing>> {
        one.lowered()
            .expect("lowered")
            .claims
            .into_iter()
            .filter(|c| xrp_tickers.contains(&c.claim.code))
            .map(|c| c.observation_term)
            .collect()
    };

    // Alone: two windows survive, and no fixing is read.
    let alone = fold(&[XRP]);
    let census = alone.census().observed;
    eprintln!("XRP alone: {census:?}");
    assert_eq!(census.ambiguous, 1);
    assert_eq!(census.chosen_by_issuer, 0);
    let terms = xrp_terms(&alone);
    assert_eq!(terms.len(), KEPT);
    assert!(terms.iter().all(Option::is_none));

    // Beside the BTC hour: BTC's own window chooses XRP's.
    let both = fold(&[LADDER, XRP]);
    let census = both.census().observed;
    eprintln!("BTC and XRP: {census:?}");
    assert_eq!(census.chosen_by_issuer, 1);
    let terms = xrp_terms(&both);
    assert_eq!(terms.len(), KEPT);
    for term in &terms {
        let term = term.as_ref().expect("XRP reads a fixing");
        assert_eq!(term.fixing.series.id, "XRPUSD_RTI");
        let mean = &term.fixing.operators[0];
        let ParamValue::Quantity { quantity } = &mean.params[&key(b"parameter", b"interval")] else {
            panic!("a closure that is no name");
        };
        assert_eq!(quantity.id().code(), b"start_closed_end_open");
        assert!(
            mean.params[&key(b"parameter", b"seconds")] == ParamValue::Scalar { value: Q::from_u64(60) }
        );
        assert!(
            term.fixing.operators[1].params[&key(b"parameter", b"places")]
                == ParamValue::Scalar { value: Q::from_u64(4) }
        );
        match term.basis.as_ref().expect("counts") {
            WallAuthority::Inferred { kind, pairs, disagreements, .. } => {
                assert_eq!(
                    kind.split(" for ").next(),
                    Some("observation term its issuer's groups read, among those reproducing the values recorded"),
                    "{kind}"
                );
                assert_eq!((*pairs, *disagreements), (1, 0), "one release per strike ladder");
            }
            WallAuthority::VenueEnforced { .. } | WallAuthority::Compiled { .. } => {
                panic!("a term induced from recorded values is credal")
            }
        }
    }
}

#[test]
fn inherited_revision_reaches_indexed_valuation_through_a_shadowed_parent() -> Result<(), String> {
    use exact::name::{Agreement, Quantity, Scoped};
    use exact::schema::{Param, ParamValue};
    use reading::semantic::publication::Publication;
    use view::Event;

    let events = codec::declared_frame("kalshi", "rest/markets", "", 1, REPLY.as_bytes())
        .expect("recorded markets");
    let listing = events.iter().find(|e| matches!(e, Event::ListingDeclared { .. })).ok_or("listing")?;
    let Event::ListingDeclared { listing: target, params, .. } = listing else {
        return Err("expected listing".into());
    };
    let key = (target.id().registry().to_vec(), target.id().code().to_vec());
    let (quantity, parent) = params.iter().find_map(|p| {
        if let ParamValue::Agreement { agreement } = &p.value {
            return Some((p.quantity.clone(), agreement.clone()));
        }
        None
    }).ok_or("market parent")?;
    // Reuse the nearer link's quantity so the resolved parameters hide
    // the second link, while the inheritance walk still visits its target.
    let ancestor = Agreement::of(Scoped::of(b"issuer", b"amendments"));
    let link = Event::AgreementTerms {
        agreement: parent,
        params: vec![Param { quantity, value: ParamValue::Agreement { agreement: ancestor.clone() } }],
    };
    let text = params.iter().find(|p| matches!(p.value, ParamValue::Inline { .. })).ok_or("text")?;
    let amendment = Event::AgreementTerms {
        agreement: ancestor,
        params: vec![Param {
            quantity: Quantity::of(Scoped::of(b"term", b"additional wording")),
            value: text.value.clone(),
        }],
    };
    let (mut view, mut one) = folded(REPLY.as_bytes());
    let (mut replay, mut cold) = folded(REPLY.as_bytes());
    let mut kept = Publication::start(&mut one)?;
    let mut subscriber = Publication::attach(view.cut_u64(), kept.delta().revision, kept.snapshot().as_ref().clone())?;
    let apply = |view: &mut view::Folded, one: &mut SystemOne, event: &Event| {
        let seq = view.cut_u64();
        view.apply(seq, Stamp { monotonic_ns: seq, wall_ns: 1_797_134_400_000_000_000 }, event);
        one.apply(view, event)?;
        Ok::<_, String>(view.declaration_changed_at(event, seq))
    };
    for (event, changed) in [(listing, false), (&link, true), (&link, false), (&amendment, true), (&amendment, false)] {
        let prior = kept.delta().clone();
        assert_eq!(apply(&mut view, &mut one, event)?, changed);
        apply(&mut replay, &mut cold, event)?;
        let mut scope = kept.update(&mut one)?;
        one.expand_scope(&mut scope);
        let from = subscriber.through();
        let to = view.cut_u64();
        let held = subscriber.delta().clone();
        let revision = if scope.is_empty() { held.revision } else { to };
        assert!(subscriber.advance(to, to, revision, &scope, kept.project(&scope)).is_err());
        if !scope.is_empty() {
            let mut conflict = kept.project(&scope);
            if let Some(first) = conflict.claims.first().cloned() {
                conflict.claims.push(first);
                assert!(subscriber.advance(from, to, revision, &scope, conflict).is_err());
            }
        }
        assert_eq!(subscriber.through(), from);
        assert!(std::sync::Arc::ptr_eq(&held, subscriber.delta()));
        subscriber.advance(from, to, revision, &scope, kept.project(&scope))?;
        let whole = cold.lowered()?;
        same_relation(kept.snapshot(), &whole)?;
        same_relation(subscriber.snapshot(), &whole)?;
        if !changed {
            assert!(std::sync::Arc::ptr_eq(&prior, kept.delta()));
        } else if std::ptr::eq(event, &amendment) {
            let before = prior.readings(&key).next().ok_or("initial valuation")?;
            let after = subscriber.delta().readings(&key).next().ok_or("revised valuation")?;
            assert!(subscriber.delta().changed_claims.contains(&before.claim));
            assert!(before.clause != after.clause);
        }
    }
    Ok(())
}

/// These six settled siblings share an earlier event. Its receipt cannot
/// move the second page into the first one's witness selection.
#[test]
fn inherited_evidence_does_not_backdate_a_listing_or_a_redeclaration() -> Result<(), String> {
    use exact::schema::ParamValue;
    use view::Event;
    let reply: Value = serde_json::from_str(REPLY).unwrap();
    let day = &reply["markets"].as_array().unwrap()[..6];
    let events = codec::declared_frame("kalshi", "rest/markets", "", 1, REPLY.as_bytes()).unwrap();
    let (target, params) = events.iter().find_map(|event| {
        let Event::ListingDeclared { listing, params, .. } = event else { return None };
        Some((listing, params))
    }).ok_or("first market")?;
    let agreement = params.iter().find_map(|p| {
        let ParamValue::Agreement { agreement } = &p.value else { return None };
        Some(agreement.clone())
    }).ok_or("event parent")?;
    let flag = params.iter().find(|p| matches!(p.value, ParamValue::Flag { .. })).ok_or("market flag")?;
    let parent = Event::AgreementTerms { agreement, params: vec![flag.clone()] };
    let (mut view, mut one) = folded_on(&[]);
    let before = view.cut_u64();
    view.apply(before, Stamp { monotonic_ns: before, wall_ns: 1_797_134_400_000_000_000 }, &parent);
    one.apply_transition(&view, [&parent])?;
    let first = view.cut_u64();
    let page = |rows: &[Value]| serde_json::to_vec(&json!({"markets": rows,"cursor": ""})).unwrap();
    for rows in [&day[..3], &day[3..], &day[..3]] {
        frame(&mut view, &mut one, "kalshi", "rest/markets", &page(rows));
        let listing = view.listing(target).ok_or("retained market")?;
        assert!(listing.records.first() == Some(&exact::num::Mag::from_u64(first)));
        assert!(listing.records.contains(&exact::num::Mag::from_u64(before)));
        let mut cold = SystemOne::new("system-one test")?;
        cold.read_view(&view)?;
        assert_eq!(one.graph().canonical_digest()?, cold.graph().canonical_digest()?);
        same_relation(&one.lowered()?, &cold.lowered()?)?;
    }
    Ok(())
}

#[test]
fn a_parent_can_supply_the_first_text_without_a_second_listing() -> Result<(), String> {
    use exact::schema::ParamValue;
    let (mut view, mut one) = folded_on(&[]);
    let mut event = codec::declared_frame("kalshi", "rest/markets", "", 1, REPLY.as_bytes())
        .expect("recorded markets").into_iter()
        .find(|e| matches!(e, view::Event::ListingDeclared { .. })).ok_or("listing")?;
    let view::Event::ListingDeclared { params, .. } = &mut event else { return Err("expected listing".into()) };
    let agreement = params.iter().find_map(|p| {
        if let ParamValue::Agreement { agreement } = &p.value {
            return Some(agreement.clone());
        }
        None
    }).ok_or("event parent")?;
    let (texts, rest) = std::mem::take(params).into_iter()
        .partition(|p| matches!(p.value, ParamValue::Inline { .. }));
    *params = rest;
    let mut apply = |one: &mut SystemOne, event| {
        let seq = view.cut_u64();
        view.apply(seq, Stamp { monotonic_ns: seq, wall_ns: 1_797_134_400_000_000_000 }, &event);
        one.apply_transition(&view, std::slice::from_ref(&event))
    };
    apply(&mut one, event)?;
    assert_eq!(one.decision_census().unread.get("NoText"), Some(&1));
    apply(&mut one, view::Event::AgreementTerms { agreement, params: texts })?;
    check_decision_counts(&mut one);
    assert!(one.decision_census().unread.is_empty());
    assert_eq!(one.decision_census().listings, 1);
    Ok(())
}

#[test]
fn preliminary_and_disputed_awards_supply_no_training_trials() -> Result<(), String> {
    let (mut view, mut one) = folded_on(&[]);
    let mut events = codec::declared_frame("kalshi", "rest/markets", "", 1, REPLY.as_bytes())
        .expect("recorded frame");
    let mut awards = Vec::new();
    for event in &mut events {
        if matches!(event, view::Event::Determination { .. }) {
            awards.push(event.clone());
            if let view::Event::Determination { preliminary, .. } = event {
                *preliminary = true;
            }
        }
    }
    let mut apply = |one: &mut SystemOne, batch: &[view::Event]| {
        let seq = view.cut_u64();
        let stamp = Stamp { monotonic_ns: seq, wall_ns: 1_797_134_400_000_000_000 };
        for event in batch {
            view.apply(seq, stamp, event);
        }
        one.apply_transition(&view, batch)
    };
    apply(&mut one, &events)?;
    assert_eq!(one.census().trials, 0);
    assert_eq!(one.census().untried.get("Preliminary"), Some(&120));
    check_decision_counts(&mut one);
    apply(&mut one, &awards)?;
    check_decision_counts(&mut one);
    assert_eq!(one.census().trials, 120);
    let first = awards.first_mut().ok_or("expected an award")?;
    if let view::Event::Determination { value, .. } = first {
        *value = if *value == Q::zero() { Q::one() } else { Q::zero() };
    }
    for _ in 0..2 {
        apply(&mut one, std::slice::from_ref(first))?;
        check_decision_counts(&mut one);
        assert_eq!(one.census().trials, 119);
        assert_eq!(one.census().untried.get("Disputed"), Some(&1));
        assert!(one.lowered()?.credal_factors.iter().flat_map(|f| &f.authorities)
            .any(|a| matches!(a, WallAuthority::Inferred { pairs: 295, .. })));
    }
    Ok(())
}

#[test]
fn late_publication_completes_the_recorded_window_once() -> Result<(), String> {
    let fixture: Value = serde_json::from_str(LADDER).expect("recorded event");
    let (view, mut one) = ladder(&fixture);
    let ticks: Vec<(String, u64, String)> = serde_json::from_str(RELAYED).expect("recorded relay");
    let (missing, rest): (Vec<_>, Vec<_>) = ticks.iter()
        .filter(|(series, _, _)| series == "BRTI")
        .partition(|(_, ms, _)| *ms == 1_797_227_970_000);
    assert_eq!(missing.len(), 1);
    for batch in [rest, missing.clone(), missing] {
        let events: Vec<_> = batch.into_iter().map(|(s, t, v)| relayed(s, *t, v)).collect();
        one.apply_transition(&view, &events)?;
        let expected = if events.len() == 1 { 188 } else { 0 };
        assert_eq!(one.lowered()?.claims.iter().filter(|c| c.observation_term.is_some()).count(), expected);
    }
    assert_eq!(one.census().observed.determinations, 188);
    let mut kept = reading::semantic::publication::Publication::start(&mut one)?;
    let before = kept.snapshot().clone();
    let other: Vec<_> = ticks.iter().filter(|(id, _, _)| id != "BRTI")
        .map(|(id, time, value)| relayed(id, *time, value)).collect();
    one.apply_transition(&view, &other)?;
    assert_eq!(one.census().observed.series, 23);
    assert!(kept.update(&mut one)?.is_empty());
    assert!(std::sync::Arc::ptr_eq(&before, kept.snapshot()));

    // A second publisher using the identical series name and values
    // destroys the unique attribution, even though every number agrees.
    use exact::name::{Party, Quantity, Scoped};
    let duplicate: Vec<_> = ticks.iter().filter(|(id, _, _)| id == "BRTI")
        .map(|(id, time, value)| {
            let mut tick = relayed(id, *time, value);
            if let view::Event::StreamTick { party, quantity, .. } = &mut tick {
                *party = Party::of(Scoped::of(b"publisher", b"other publisher"));
                *quantity = Quantity::of(Scoped::of(b"other publisher", id.as_bytes()));
            }
            tick
        }).collect();
    one.apply_transition(&view, &duplicate)?;
    assert!(!kept.update(&mut one)?.is_empty());
    assert_eq!(kept.delta().changed_claims.len(), 188);
    assert!(kept.snapshot().claims.iter().all(|claim| claim.observation_term.is_none()));
    same_relation(kept.snapshot(), &one.lowered()?)
}

#[test]
fn declared_contract_boundaries_invalidate_on_the_first_crossing_in_either_direction() {
    let mut clock = reading::semantic::live::TermClock::default();
    let (view, _) = folded_on(&[]);
    let mut term = view.all_structural_venue_terms()
        .find(|term| matches!(term.rule, view::terms::VenueTermRule::ContractSpec(_)))
        .expect("recorded contract specification").clone();
    let start = 1_797_134_400_000_000_000;
    let end = start + 10;
    term.effective_from = Some(view::terms::utc_from_wall_ns(start));
    term.effective_until = Some(view::terms::utc_from_wall_ns(end));
    let event = view::Event::VenueTermDeclared(term.clone());
    assert!(!clock.receipt(start - 1, &[event]));
    assert!(clock.receipt(start, &[]));
    assert!(!clock.receipt(end - 1, &[]));
    assert!(clock.receipt(end, &[]));
    assert!(!clock.receipt(end, &[]));
    assert!(clock.receipt(end - 1, &[]));
    term.effective_until = None;
    assert!(!clock.receipt(end - 1, &[view::Event::VenueTermDeclared(term)]));
    assert!(!clock.receipt(end, &[]));
    assert!(clock.receipt(start - 1, &[]));
}

#[test]
fn governing_conflict_and_late_authority_change_the_fixing_without_a_quote() -> Result<(), String> {
    use reading::semantic::publication::Publication;
    use view::terms::PaysOn;

    let fixture: Value = serde_json::from_str(include_str!(
        "../../../../rows/evidence/fixtures/polymarket-us/catalog/equity_windows.json"
    )).unwrap();
    let market = &fixture["payload"]["markets"][0];
    let payload = serde_json::to_vec(&fixture["payload"]).unwrap();
    let url = market["contractTermsUrl"].as_str().unwrap();
    let slug = market["slug"].as_str().unwrap();
    let body = include_bytes!("../../../../rows/evidence/sources/e64e28d630bcfa0a87b766ed275ade18b6542f16f77b48814690d590340f64d6.pdf");
    let rival = include_bytes!("../../../../rows/evidence/sources/710608ce3ce35b339267bb4a666066744c7635f99322f12cb74dff82984f2236.pdf");
    let issued = governing_record(url, body);
    // Counterfactual republication at the same URL, followed by the issuer
    // identifying which edition supersedes which without changing the PDF.
    let other = governing_record(url, rival);
    let mut corrected: Value = serde_json::from_slice(&issued).unwrap();
    corrected["supersedes_sha256_hex"] = serde_json::from_slice::<Value>(&other).unwrap()["sha256_hex"].clone();
    let restored = serde_json::to_vec(&corrected).unwrap();
    let start = || {
        let (mut view, mut one) = folded_on(&[]);
        frame(&mut view, &mut one, "polymarket-us", "rest/markets", &payload);
        (view, one)
    };
    let (mut view, mut one) = start();
    let (mut replay, mut cold) = start();
    let mut publication = Publication::start(&mut one)?;
    let mut subscriber = Publication::attach(view.cut_u64(), publication.delta().revision, publication.snapshot().as_ref().clone())?;
    let mut compiler = reading::outcome::Compiler::default();
    let listing = view.resolved_listing_by_code("polymarket-us", slug).unwrap();
    let key = view::scoped_key(listing.agreement.id());
    let claim = ClaimKey {
        registry: String::from_utf8(key.0.clone()).unwrap(),
        code: slug.to_owned(),
    };
    for (record, bound) in [(&issued, true), (&other, false), (&issued, false), (&restored, true)] {
        let previous = view.cut_u64();
        frame(&mut view, &mut one, "issuer", "http/governing", record);
        frame(&mut replay, &mut cold, "issuer", "http/governing", record);
        let mut scope = publication.update(&mut one)?;
        one.expand_scope(&mut scope);
        let revision = if scope.is_empty() { subscriber.delta().revision } else { view.cut_u64() };
        subscriber.advance(previous, view.cut_u64(), revision, &scope, publication.project(&scope))?;
        same_relation(subscriber.snapshot(), &cold.lowered()?)?;
        let listing = view.listing(&listing.agreement).unwrap();
        let law = compiler.compile(&view, &listing)?;
        let replayed = reading::outcome::Compiler::default().compile(
            &replay, &replay.listing(&listing.agreement).unwrap()
        )?;
        assert!(law.law == replayed.law);
        assert!(law.pay(exact::schema::Side::Sell, &Q::one(), &Q::zero())? == Q::one());
        assert_eq!(law.measurement().is_some(), bound);
        let observed = one.observation_term(&claim);
        assert_eq!(observed.is_some(), bound);
        assert!(observed == cold.observation_term(&claim));
        if let Some(fixing) = &observed {
            assert!(law.measurement().unwrap().pays_on == PaysOn::Observation(fixing.fixing.clone()));
        }
        for reading in subscriber.delta().readings(&key) {
            assert!(reading.observation_term == observed);
        }
    }
    Ok(())
}

/// The native fixture is document_reader output on the archived issuer's
/// BTC terms (GOVERNING[0]) and a second, abstaining retained source.
#[test]
fn native_document_links_bind_only_the_retained_edition_and_replay() -> Result<(), String> {
    use reading::semantic::{native, publication::Publication};
    use sha2::{Digest, Sha256};
    use std::{path::Path, sync::Arc};
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/native");
    let manifest = root.join("manifest.json");
    let build = |pin: Option<&Path>| native::open("system-one test", Arc::new(|_| Err("inline archive".into())), pin);
    let mut one = build(Some(&manifest))?;
    let mut replay = build(Some(&manifest))?;
    let mut bare = build(None)?;
    assert_eq!(one.document_pin(), Some(Sha256::digest(include_bytes!("../fixtures/native/manifest.json")).into()));
    assert_eq!(bare.document_pin(), None);
    assert!(build(Some(&root.join("absent"))).is_err());
    let (mut view, _) = folded_on(&[]);
    let mut fixture: Value = serde_json::from_str(LADDER).unwrap();
    // Isolate a single contract for the source-conflict intervention.
    let market = markets(&fixture)[0].clone();
    fixture["events_settled"]["events"][0]["markets"] = json!([market]);
    let series = serde_json::to_vec(&fixture["series"]).unwrap();
    let event = serde_json::to_vec(&fixture["events_settled"]).unwrap();
    let (mut second, _) = folded_on(&[]);
    let (mut plain, _) = folded_on(&[]);
    for (v, reader) in [(&mut view, &mut one), (&mut second, &mut replay), (&mut plain, &mut bare)] {
        frame(v, reader, "kalshi", "rest/series", &series);
    }
    let mut published = Publication::start(&mut one)?;
    for (url, body) in GOVERNING {
        let doc = governing_record(url, body);
        for (v, reader) in [(&mut view, &mut one), (&mut second, &mut replay), (&mut plain, &mut bare)] {
            frame(v, reader, "issuer", "http/governing", &doc);
        }
        published.update(&mut one)?;
        same_relation(published.snapshot(), &replay.lowered()?)?;
    }
    for (v, reader) in [(&mut view, &mut one), (&mut second, &mut replay), (&mut plain, &mut bare)] {
        frame(v, reader, "kalshi", "rest/events_settled", &event);
    }
    published.update(&mut one)?;
    same_relation(published.snapshot(), &replay.lowered()?)?;
    let baseline = bare.lowered()?;
    let after = published.snapshot();
    let row = after.claims.first().ok_or("no lowered reading")?;
    let evidence: Vec<_> = one.document_evidence(&row.claim).collect();
    assert_eq!(evidence.len(), 5);
    assert_eq!(one.document_spans(&row.claim).count(), 58);
    for e in &evidence {
        for endpoint in [e.head,e.tail] {
            assert!(one.document_spans(&row.claim).any(|s|s.bytes==endpoint && s.page==e.page && s.document==e.document));
        }
    }
    assert_eq!(bare.document_evidence(&row.claim).count(), 0);
    for e in &evidence {
        assert_eq!(e.document.as_slice(), view::source::sha256_digest(GOVERNING[0].1).bytes());
        assert!(e.operands().iter().all(|s| !s.is_empty()));
        eprintln!("native {:?} {} {:?}", e.operands()[0],e.relation,e.operands()[1]);
    }
    let old = baseline.claims.iter().find(|c| c.claim == row.claim).unwrap();
    assert_ne!(old.edge, row.edge);
    assert!(old.basis == row.basis && old.programs == row.programs);
    assert!(baseline.factors == after.factors);
    let (url,_) = GOVERNING[0];
    let dispute = governing_record(url,GOVERNING[1].1);
    frame(&mut view,&mut one,"issuer","http/governing",&dispute);
    assert_eq!(one.document_evidence(&row.claim).count(),0);
    assert_eq!(one.document_spans(&row.claim).count(),0);
    assert!(published.profile()["producer"]["sources"]["proposals"] == 5);
    published.update(&mut one)?;
    assert!(published.profile()["producer"]["document_bindings"]["invalidated"].as_u64().unwrap()>0);
    Ok(())
}


/// PMUS's crypto markets of 2026-12-16T16:00Z as PMUS served them (every one settled at the value
/// Kalshi's ladders state for the same instant: 42775.96 for BTC, 1312.72 for ETH).
const PMUS_1600Z: &str = include_str!("../../../../rows/evidence/fixtures/polymarket-us/settled_20261216T1600Z.json");

/// The two governing documents every non-BTC/ETH Kalshi crypto ladder names (XRP, SOL, DOGE, HYPE).
const GOVERNING_CRYPTO: [(&str, &[u8]); 2] = [
    (
        "https://assets.kalshi.com/contract_terms/CRYPTO.pdf",
        include_bytes!("../fixtures/kalshi_contract_terms_CRYPTO.pdf"),
    ),
    (
        "https://assets.kalshi.com/regulatory/product-certifications/CRYPTO.pdf",
        include_bytes!("../fixtures/kalshi_product_certification_CRYPTO.pdf"),
    ),
];

/// The product terms each of those markets cites as its `contractTermsUrl`, as PMUS serves them.
const PMUS_PRODUCT_TERMS: [(&str, &[u8]); 3] = [
    ("https://www.polymarketexchange.com/files/product-terms/CPC.pdf", include_bytes!("../fixtures/pmus_product_terms_CPC.pdf")),
    ("https://www.polymarketexchange.com/files/product-terms/CPCETH.pdf", include_bytes!("../fixtures/pmus_product_terms_CPCETH.pdf")),
    ("https://www.polymarketexchange.com/files/product-terms/CPCXRP.pdf", include_bytes!("../fixtures/pmus_product_terms_CPCXRP.pdf")),
];

/// The same PMUS markets a day later, still open: every date moved to 17 December, no settlement.
fn pmus_open_next_day(markets: &[Value]) -> Result<Vec<Value>, String> {
    let mut out = Vec::new();
    for market in markets {
        let text = serde_json::to_string(market).map_err(|e| e.to_string())?
            .replace("2026-12-16", "2026-12-17").replace("Dec 16", "Dec 17");
        let mut open: Value = serde_json::from_str(&text).map_err(|e| e.to_string())?;
        open["status"] = json!("MARKET_STATUS_OPEN");
        open["closed"] = json!(false);
        open["assetPriceTerms"]["settlementPrice"] = Value::Null;
        out.push(open);
    }
    Ok(out)
}

/// PMUS's crypto markets pay on the fixing Kalshi's ladders read, by declaration, from the
/// tape's first receipt: the listing's own index (its `indexSymbol`), averaged over
/// `[T - 60 s, T)`, rounded to the listing's places. On the real markets of 16 December 16:00Z
/// moved to the next day's open hour, each PMUS BTC strike, the 15-minute Up/Down closing at
/// 16:00Z and the hour's Up/Down read exactly the Fixing the KXBTCD and KXBTC15M markets of that
/// hour read through the edition's witness; ETH's strikes read KXETHD's. PMUS's reads are the
/// venue's terms (no settlement needed); Kalshi's are inferred from its settlements. The
/// recorded values agree: BRTI's relayed mean over [15:59:00, 16:00:00) rounds to 42775.96, the
/// value every PMUS BTC market and every Kalshi BTC ladder of that instant states.
///
/// Adversarial: the Up/Down closing at 16:15Z reads another fixing (another instant); XRP's
/// 15-minute Up/Down rounds to its five places where Kalshi's XRP ladders round to four, so the
/// two are not one observation; a BTC strike naming ETHUSD_RTI reads ETHUSD_RTI's fixing; and
/// without the witness, PMUS still reads its declared fixing while Kalshi reads none.
#[test]
fn pmus_crypto_markets_pay_on_the_fixing_kalshi_reads_from_the_first_receipt() -> Result<(), String> {
    use reading::semantic::egraph::WallAuthority;
    let settled: Value = serde_json::from_str(PMUS_1600Z).map_err(|e| e.to_string())?;
    let settled = settled["markets"].as_array().ok_or("markets")?.clone();
    let mut open = pmus_open_next_day(&settled)?;
    let mut renamed = open.iter().find(|m| m["slug"] == json!("cpc-btc-above-hr-2026-12-17-1600z-42800")).ok_or("42800")?.clone();
    renamed["slug"] = json!("cpc-btc-above-hr-2026-12-17-1600z-42800-renamed");
    renamed["assetPriceTerms"]["indexSymbol"] = json!("ETHUSD_RTI");
    open.push(renamed);
    let mut unrelayed = open.iter().find(|m| m["slug"] == json!("cpc-btc-above-hr-2026-12-17-1600z-42800")).ok_or("42800")?.clone();
    unrelayed["slug"] = json!("cpc-btc-above-hr-2026-12-17-1600z-42800-unrelayed");
    unrelayed["assetPriceTerms"]["indexSymbol"] = json!("TONUSD_RTI");
    open.push(unrelayed);
    let reply = serde_json::to_vec(&json!({"markets": open})).map_err(|e| e.to_string())?;
    let pmus = |view: &mut view::Folded, one: &mut SystemOne| {
        for (url, body) in PMUS_PRODUCT_TERMS {
            frame(view, one, "issuer", "http/governing", &governing_record(url, body));
        }
        frame(view, one, "polymarket-us", "rest/markets", &reply);
        Ok(())
    };
    let opened = open_edition()?;
    let lowered = fresh_tape_and(opened, pmus)?.lowered()?;
    let claim = |code: &str| lowered.claims.iter().find(|c| c.claim.code == code).ok_or(format!("{code}: lowered"));
    let term = |code: &str| -> Result<reading::semantic::observed::ReadFixing, String> {
        claim(code)?.observation_term.clone().ok_or(format!("{code}: reads no fixing"))
    };
    let declared = |code: &str| -> Result<view::terms::Fixing, String> {
        let read = term(code)?;
        assert!(matches!(read.basis, Some(WallAuthority::VenueEnforced { .. })), "{code}: the venue's terms");
        Ok(read.fixing)
    };

    // Split each fixing into its pre-rounding underlying statistic and its declared/read rounding.
    let split = |f: &view::terms::Fixing| -> Result<(view::terms::PublishedSeries, Vec<view::terms::Operator>, Option<view::terms::FixingRounding>), String> {
        let (ops, round) = view::terms::FixingRounding::split_fixing(f).map_err(str::to_owned)?;
        Ok((f.series.clone(), ops, round))
    };
    let same_raw = |a: &view::terms::Fixing, b: &view::terms::Fixing| -> Result<bool, String> {
        let (sa, oa, _) = split(a)?;
        let (sb, ob, _) = split(b)?;
        Ok(sa == sb && oa == ob)
    };
    // Every BTC strike of the hour pays on KXBTCD's pre-rounding BRTI fixing, with BOTH PMUS
    // (CPC.pdf) and Kalshi (compiled from real even-digit .xx5 ties in the v2 witness) at HalfUp.
    let kxbtcd = term("KXBTCD-26DEC1711-T42799.99")?;
    assert!(matches!(kxbtcd.basis, Some(WallAuthority::Compiled { .. })), "Kalshi's term, compiled from its own text");
    let pmus_btc_round = Some(view::terms::FixingRounding { places: 2, mode: exact::amount::NearestRule::HalfUp });
    assert_eq!(split(&kxbtcd.fixing)?.2, pmus_btc_round);
    for strike in [42500, 42600, 42700, 42800, 42900, 43000] {
        let pmus = declared(&format!("cpc-btc-above-hr-2026-12-17-1600z-{strike}"))?;
        assert!(same_raw(&pmus, &kxbtcd.fixing)?, "PMUS {strike} pays on KXBTCD's raw fixing");
        assert_eq!(split(&pmus)?.2, pmus_btc_round, "PMUS {strike} declares half-up rounding");
        let kalshi = term(&format!("KXBTCD-26DEC1711-T{}.99", strike - 1))?;
        assert!(same_raw(&kalshi.fixing, &pmus)?, "KXBTCD T{}.99 reads the same raw fixing", strike - 1);
    }
    // The 15-minute Up/Down closing at 16:00Z is KXBTC15M's contract, and the hour's Up/Down closes
    // on the same pre-rounding fixing as the hour's ladders.
    let kxbtc15m = term("KXBTC15M-26DEC171100-00")?;
    assert!(same_raw(&declared("cpc-btc-updown-15m-2026-12-17-1545z")?, &kxbtc15m.fixing)?);
    assert!(same_raw(&declared("cpc-btc-updown-1h-2026-12-17-1500z")?, &kxbtcd.fixing)?);
    assert!(kxbtc15m.fixing == kxbtcd.fixing, "one observation at 16:00Z");
    // ETH's strikes pay on KXETHD's pre-rounding fixing.
    let kxethd = term("KXETHD-26DEC1711-T1309.99").or_else(|_| {
        let any = lowered.claims.iter().find(|c| c.claim.code.split('-').take(2).eq(["KXETHD", "26DEC1711"])).ok_or("KXETHD")?;
        any.observation_term.clone().ok_or_else(|| "KXETHD reads no fixing".to_owned())
    })?;
    for strike in [1290, 1300, 1310, 1320, 1330] {
        let pmus = declared(&format!("cpceth-eth-above-hr-2026-12-17-1600z-{strike}"))?;
        assert!(same_raw(&pmus, &kxethd.fixing)?, "ETH {strike}");
        assert_eq!(split(&pmus)?.2, pmus_btc_round, "PMUS ETH {strike} declares half-up");
    }
    assert!(same_raw(&declared("cpceth-eth-updown-15m-2026-12-17-1545z")?, &kxethd.fixing)?);

    // Adversarial.
    assert!(!same_raw(&declared("cpc-btc-updown-15m-2026-12-17-1600z")?, &kxbtcd.fixing)?, "16:15Z is another instant");
    let xrp = declared("cpcxrp-xrp-updown-15m-2026-12-17-1545z")?;
    let kxxrp15m = term("KXXRP15M-26DEC171100-00")?;
    assert!(same_raw(&xrp, &kxxrp15m.fixing)?, "XRP shares raw fixing across venues");
    assert!(xrp != kxxrp15m.fixing && split(&xrp)?.2.map(|r| r.places) == Some(5) && split(&kxxrp15m.fixing)?.2.map(|r| r.places) == Some(4), "XRP: five places against four");
    let renamed = declared("cpc-btc-above-hr-2026-12-17-1600z-42800-renamed")?;
    assert!(renamed.series.id == "ETHUSD_RTI" && !same_raw(&renamed, &kxbtcd.fixing)?, "the listing names the series");
    // An index no publisher relays on this tape is still the listing's term; the observation head
    // refuses to price it by name until the series is recorded.
    assert!(declared("cpc-btc-above-hr-2026-12-17-1600z-42800-unrelayed")?.series.id == "TONUSD_RTI");

    let bare = fresh_tape_and(SystemOne::new("system-one test")?, pmus)?.lowered()?;
    let bare_term = |code: &str| bare.claims.iter().find(|c| c.claim.code == code).and_then(|c| c.observation_term.clone());
    assert!(bare_term("cpc-btc-above-hr-2026-12-17-1600z-42800").is_some_and(|t| same_raw(&t.fixing, &kxbtcd.fixing) == Ok(true)), "PMUS needs no witness");
    assert!(bare_term("KXBTCD-26DEC1711-T42799.99").is_none(), "Kalshi without the witness reads none");

    // The recorded values: BRTI's relayed mean over [15:59:00, 16:00:00) on 2026-12-16 rounds to
    // the value both venues state for 16:00Z (`42775.96`).
    let relayed_1600z: Vec<(String, i64, String)> = serde_json::from_str(include_str!(
        "../../../../rows/evidence/fixtures/witness/relayed_20261216T1600Z.json"
    ))
    .map_err(|e| e.to_string())?;
    let end_ms = 1_797_436_800_000i64;
    let mut sum = Q::zero();
    let mut held = 0u64;
    for (id, ms, val) in &relayed_1600z {
        if id == "BRTI" && *ms >= end_ms - 60_000 && *ms < end_ms {
            sum = sum.add(&reading::quantity::quantity(val).ok_or("a decimal")?);
            held += 1;
        }
    }
    assert_eq!(held, 60, "sixty whole-second BRTI ticks in [15:59:00, 16:00:00)");
    let stated = |slug: &str| -> Result<Q, String> {
        let market = settled.iter().find(|m| m["slug"] == json!(slug)).ok_or(slug.to_owned())?;
        reading::quantity::quantity(market["assetPriceTerms"]["settlementPrice"]["value"].as_str().ok_or("stated")?).ok_or("a decimal".into())
    };
    let pmus_value = stated("cpc-btc-above-hr-2026-12-16-1600z-42800")?;
    assert!(pmus_value == Q::from_u64(4_277_596).over(exact::num::Sign::Pos, &exact::num::PosQ::whole(exact::num::PosMag::from_u64(100).ok_or("100")?)));
    let lo = pmus_value.sub(&Q::from_u64(1).over(exact::num::Sign::Pos, &exact::num::PosQ::whole(exact::num::PosMag::from_u64(200).ok_or("200")?)));
    let hi = pmus_value.add(&Q::from_u64(1).over(exact::num::Sign::Pos, &exact::num::PosQ::whole(exact::num::PosMag::from_u64(200).ok_or("200")?)));
    let mean = sum.over(exact::num::Sign::Pos, &exact::num::PosQ::whole(exact::num::PosMag::from_u64(60).ok_or("60")?));
    assert!(mean.compare(&lo) != exact::num::Cmp::Less && mean.compare(&hi) == exact::num::Cmp::Less, "the relayed mean rounds to 42775.96");
    for slug in ["cpc-btc-updown-15m-2026-12-16-1545z", "cpc-btc-updown-1h-2026-12-16-1500z"] {
        assert!(stated(slug)? == pmus_value, "{slug} settled on the same value");
    }
    Ok(())
}


/// A strike of Kalshi's and one of PMUS's on one pre-rounding fixing join in one certified factor
/// through exact rounding pullback: Kalshi's KXBTCD "above 42799.99" (nearest, ties unspecified)
/// implies PMUS's "at or above 42800" (half-up: 42799.995 rounds up to 42800), so (Kalshi=1,
/// PMUS=0) is impossible while the exact half-cent tie admits (Kalshi=0, PMUS=1). Against PMUS's
/// next strike up (42900), (Kalshi=0, PMUS_42900=1) is impossible while (Kalshi=1, PMUS_42900=0)
/// occurs. Cross-precision XRP (Kalshi 4 dp vs PMUS 5 dp) joins on the same pre-rounding fixing.
#[test]
fn a_kalshi_and_a_pmus_strike_on_one_fixing_are_one_certified_event() -> Result<(), String> {
    use reading::semantic::egraph::NormativeOutcome;
    let settled: Value = serde_json::from_str(PMUS_1600Z).map_err(|e| e.to_string())?;
    let open = pmus_open_next_day(settled["markets"].as_array().ok_or("markets")?)?;
    let reply = serde_json::to_vec(&json!({"markets": open})).map_err(|e| e.to_string())?;
    let xrp_sep: Value = serde_json::from_str(include_str!(
        "../fixtures/kalshi_kxxrpd_separating_trial.json"
    ))
    .map_err(|e| e.to_string())?;
    let xrp_sep_market = serde_json::to_vec(&xrp_sep["kalshi_events"]).map_err(|e| e.to_string())?;
    let xrp_sep_ticks: Vec<view::Event> = xrp_sep["xrp_ticks_ms"]
        .as_array()
        .ok_or("xrp_ticks_ms")?
        .iter()
        .map(|pair| {
            let ms = pair[0].as_u64().ok_or("ms")?;
            let val = pair[1].as_str().ok_or("val")?;
            Ok(relayed("XRPUSD_RTI", ms, val))
        })
        .collect::<Result<_, String>>()?;
    let xrp_lo = ClaimKey { registry: "kalshi market".into(), code: "KXXRPD-26DEC1711-T0.7199".into() };
    let xrp_hi = ClaimKey { registry: "kalshi market".into(), code: "KXXRPD-26DEC1711-T0.7399".into() };
    let xrp_p = ClaimKey { registry: "polymarket-us market".into(), code: "cpcxrp-xrp-updown-15m-2026-12-17-1545z".into() };
    let both_cut0 = |view: &mut view::Folded, one: &mut SystemOne| {
        for (url, body) in GOVERNING {
            frame(view, one, "issuer", "http/governing", &governing_record(url, body));
        }
        for (url, body) in GOVERNING_CRYPTO {
            frame(view, one, "issuer", "http/governing", &governing_record(url, body));
        }
        for (url, body) in PMUS_PRODUCT_TERMS {
            frame(view, one, "issuer", "http/governing", &governing_record(url, body));
        }
        frame(view, one, "polymarket-us", "rest/markets", &reply);
        Ok(())
    };
    // 1. Cut-0 check with v2 witness: KXBTCD compiles HalfUp (certifying BOTH same-strike BTC
    // directions `{(0,0), (1,1)}`) and KXXRPD compiles Compiled (certifying 4dp vs 5dp XRP) at cut 0!
    let opened = open_edition()?;
    let lowered = fresh_tape_and(opened, both_cut0)?.lowered()?;
    let kalshi = ClaimKey { registry: "kalshi market".into(), code: "KXBTCD-26DEC1711-T42799.99".into() };
    let pmus = ClaimKey { registry: "polymarket-us market".into(), code: "cpc-btc-above-hr-2026-12-17-1600z-42800".into() };
    let next = ClaimKey { registry: "polymarket-us market".into(), code: "cpc-btc-above-hr-2026-12-17-1600z-42900".into() };
    let factor = lowered.factors.iter()
        .find(|f| f.claims.contains(&kalshi) && f.claims.contains(&pmus))
        .ok_or("no certified factor joins Kalshi KXBTCD and PMUS BTC on one fixing")?;
    assert!(factor.authorities.iter().all(WallAuthority::certified), "certified");
    let Allowed::Rows(rows) = &factor.allowed else { return Err("rows".into()) };
    let at = |claim: &ClaimKey| factor.claims.iter().position(|c| c == claim).ok_or("a member");
    let (k, p, n) = (at(&kalshi)?, at(&pmus)?, at(&next)?);
    assert!(!rows.is_empty());
    let cash = |v: u64| NormativeOutcome::Cash(Q::from_u64(v));
    // With real .xx5 ties in the v2 witness, BOTH venues are HalfUp at 2 dp: exact identity `{(0,0), (1,1)}`!
    assert!(rows.iter().all(|row| row[k] == row[p]), "HalfUp on both venues certifies BOTH directions");
    assert!(rows.iter().any(|row| row[k] == cash(1) && row[p] == cash(1)));
    assert!(rows.iter().any(|row| row[k] == cash(0) && row[p] == cash(0)));
    // PMUS next strike up (42900) => Kalshi > 42799.99: (Kalshi=0, PMUS_42900=1) is impossible.
    assert!(rows.iter().all(|row| !(row[k] == cash(0) && row[n] == cash(1))), "PMUS 42900=1 implies Kalshi 42799.99=1");
    assert!(rows.iter().any(|row| row[k] == cash(1) && row[n] == cash(0)), "the next strike up is another event");
    // Adversarial: 16:15Z window does not join the 16:00Z factor.
    let later = ClaimKey { registry: "polymarket-us market".into(), code: "cpc-btc-updown-15m-2026-12-17-1600z".into() };
    assert!(!factor.claims.contains(&later), "16:15Z is another window");
    // Cross-precision XRP (Kalshi 4 dp vs PMUS 5 dp HalfUp) joins at cut 0 on one pre-rounding fixing.
    let xrp_factor = lowered.factors.iter()
        .find(|f| f.claims.contains(&xrp_lo) && f.claims.contains(&xrp_hi) && f.claims.contains(&xrp_p))
        .ok_or("no certified factor joins Kalshi 4dp and PMUS 5dp XRP on one pre-rounding fixing")?;
    assert!(xrp_factor.authorities.iter().all(WallAuthority::certified), "XRP cross-precision factor is certified");
    let Allowed::Rows(xrp_rows) = &xrp_factor.allowed else { return Err("xrp rows".into()) };
    let xrp_at = |claim: &ClaimKey| xrp_factor.claims.iter().position(|c| c == claim).ok_or("xrp member");
    let (xl, xh, xp) = (xrp_at(&xrp_lo)?, xrp_at(&xrp_hi)?, xrp_at(&xrp_p)?);
    // PMUS >= 0.72248 (5dp HalfUp) => Kalshi > 0.7199 (4dp): (Kalshi_lo=0, PMUS=1) impossible.
    assert!(xrp_rows.iter().all(|row| !(row[xl] == cash(0) && row[xp] == cash(1))), "PMUS XRP >= 0.72248 implies Kalshi > 0.7199");
    assert!(xrp_rows.iter().any(|row| row[xl] == cash(1) && row[xp] == cash(0)), "gap (0.71995, 0.722475) admits Kalshi_lo=1, PMUS=0");
    // Kalshi > 0.7399 (4dp) => PMUS >= 0.72248 (5dp HalfUp): (Kalshi_hi=1, PMUS=0) impossible.
    assert!(xrp_rows.iter().all(|row| !(row[xh] == cash(1) && row[xp] == cash(0))), "Kalshi > 0.7399 implies PMUS >= 0.72248");

    // 2. Adversarial (Point 4): on a fresh tape with ONLY two non-separating KXXRPD hours
    // (`0.7857` and `0.7200`, where `[T-60, T)` and `(T-60, T]` agree), KXXRPD borrows its
    // issuer's window (`WallAuthority::Inferred`) and MUST refuse certified Γ until the real
    // separating KXXRPD-26DEC1520 trial arrives and promotes it to `WallAuthority::Compiled`.
    let rel1: Vec<(String, u64, String)> = serde_json::from_str(include_str!(
        "../../../../rows/evidence/fixtures/witness/relayed_20261214T0600Z.json"
    ))
    .map_err(|e| e.to_string())?;
    let rel2: Vec<(String, u64, String)> = serde_json::from_str(include_str!(
        "../../../../rows/evidence/fixtures/witness/relayed_20261216T1600Z.json"
    ))
    .map_err(|e| e.to_string())?;
    let seed_ticks: Vec<view::Event> = rel1
        .iter()
        .chain(rel2.iter())
        .filter(|(id, _, _)| id == "BRTI" || id == "XRPUSD_RTI")
        .map(|(id, ms, val)| relayed(id, *ms, val))
        .collect();
    let seed_events: [&[u8]; 6] = [
        include_bytes!("../../../../rows/evidence/fixtures/witness/series_KXBTCD.json"),
        include_bytes!("../../../../rows/evidence/fixtures/witness/series_KXXRPD.json"),
        include_bytes!("../../../../rows/evidence/fixtures/witness/events_settled_KXBTCD-26DEC1401.json"),
        include_bytes!("../../../../rows/evidence/fixtures/witness/events_settled_KXBTCD-26DEC1611.json"),
        include_bytes!("../../../../rows/evidence/fixtures/witness/events_settled_KXXRPD-26DEC1401.json"),
        include_bytes!("../../../../rows/evidence/fixtures/witness/events_settled_KXXRPD-26DEC1611.json"),
    ];
    let _ = fresh_tape_and(SystemOne::new("system-one test")?, |view, one| {
        let stamp = view::Stamp { monotonic_ns: 7_000_000, wall_ns: 1_797_437_000_000_000_000 };
        for ev in &seed_ticks {
            view.apply(7_000_000, stamp, ev);
        }
        one.apply_transition(view, &seed_ticks)?;
        for (idx, bytes) in seed_events.iter().enumerate() {
            let chan = if idx < 2 { "rest/series" } else { "rest/events_settled" };
            frame(view, one, "kalshi", chan, bytes);
        }
        both_cut0(view, one)?;
        let unseparated = one.lowered()?;
        assert!(
            !unseparated.factors.iter().any(|f| f.claims.contains(&xrp_lo) && f.claims.contains(&xrp_p)),
            "unidentified borrowed-window KXXRPD must stay Inferred and refuse certified Γ"
        );
        let stamp2 = view::Stamp { monotonic_ns: 8_000_000, wall_ns: 1_797_382_900_000_000_000 };
        for ev in &xrp_sep_ticks {
            view.apply(8_000_000, stamp2, ev);
        }
        one.apply_transition(view, &xrp_sep_ticks)?;
        frame(view, one, "kalshi", "rest/events_settled", &xrp_sep_market);
        let separated = one.lowered()?;
        assert!(
            separated.factors.iter().any(|f| {
                f.claims.contains(&xrp_lo)
                    && f.claims.contains(&xrp_p)
                    && f.authorities.iter().all(WallAuthority::certified)
            }),
            "separating KXXRPD trial must dynamically promote KXXRPD to Compiled and certify Γ"
        );
        Ok(())
    })?;
    Ok(())
}

/// Real Kalshi KXBTC15M half-cent tie (`KXBTC15M-26DEC160445-45`, 2026-12-16T09:45:00Z, exact 60s
/// BRTI mean = 43813.7850, both Kalshi `expiration_value` and PMUS `settlementPrice` = 43813.79)
/// refutes HalfEven and HalfDown, upgrading KXBTC15M automatically from `TieOpen` to `HalfUp`
/// (`WallAuthority::Compiled`) and certifying BOTH cross-venue directions (`{(0, 0), (1, 1)}`)
/// against PMUS `cpc-btc-updown-15m` at the same strike. Also verifies hand-listed PMUS yearly
/// `marketType: "futures"` markets enter System One cleanly rather than being dropped.
#[test]
fn a_real_kalshi_half_cent_tie_identifies_half_up_and_certifies_both_cross_venue_directions() -> Result<(), String> {
    use exact::amount::NearestRule;
    use reading::semantic::egraph::NormativeOutcome;
    use view::terms::FixingRounding;

    let tie_fixture: Value = serde_json::from_str(include_str!(
        "../fixtures/kalshi_pmus_half_cent_tie_20261216T0945Z.json"
    ))
    .map_err(|e| e.to_string())?;
    let settled_pmus: Value = serde_json::from_str(PMUS_1600Z).map_err(|e| e.to_string())?;
    let open = pmus_open_next_day(settled_pmus["markets"].as_array().ok_or("markets")?)?;
    let reply = serde_json::to_vec(&json!({"markets": open})).map_err(|e| e.to_string())?;
    let range_fixture = include_bytes!("../../../../rows/evidence/fixtures/polymarket-us/range_and_one_touch.json");
    let kalshi_tie_bytes = serde_json::to_vec(&tie_fixture["kalshi_events"]).map_err(|e| e.to_string())?;
    let ticks: Vec<view::Event> = tie_fixture["brti_ticks_ms"]
        .as_array()
        .ok_or("brti_ticks_ms")?
        .iter()
        .map(|pair| {
            let ms = pair[0].as_u64().ok_or("ms")?;
            let val = pair[1].as_str().ok_or("val")?;
            Ok(relayed("BRTI", ms, val))
        })
        .collect::<Result<_, String>>()?;

    let kalshi = ClaimKey { registry: "kalshi market".into(), code: "KXBTC15M-26DEC171100-00".into() };
    let pmus = ClaimKey { registry: "polymarket-us market".into(), code: "cpc-btc-updown-15m-2026-12-17-1545z".into() };
    let yearly = ClaimKey { registry: "polymarket-us market".into(), code: "cpc-btc-pricerange-yr-12-31-2026-42500".into() };
    let cash = |v: u64| NormativeOutcome::Cash(Q::from_u64(v));

    // 0. Cut-0 verification on the pinned v2 witness: KXBTC15M already compiles HalfUp and
    // certifies exact 2-row identity {(0, 0), (1, 1)} against PMUS, while hand-listed PMUS yearly
    // `marketType: "futures"` Range enters System One `placements()` without binding automated terms.
    let _ = fresh_tape_and(open_edition()?, |view, one| {
        for (url, body) in GOVERNING {
            frame(view, one, "issuer", "http/governing", &governing_record(url, body));
        }
        for (url, body) in GOVERNING_CRYPTO {
            frame(view, one, "issuer", "http/governing", &governing_record(url, body));
        }
        for (url, body) in PMUS_PRODUCT_TERMS {
            frame(view, one, "issuer", "http/governing", &governing_record(url, body));
        }
        frame(view, one, "polymarket-us", "rest/markets", &reply);
        frame(view, one, "polymarket-us", "rest/markets", range_fixture);
        let cut0 = one.lowered()?;
        let kx0 = cut0
            .claims
            .iter()
            .find(|c| c.claim == kalshi)
            .and_then(|c| c.observation_term.as_ref())
            .ok_or("KXBTC15M at cut 0")?;
        assert!(kx0.basis.as_ref().is_some_and(WallAuthority::certified));
        assert_eq!(
            FixingRounding::split_fixing(&kx0.fixing).map_err(str::to_owned)?.1,
            Some(FixingRounding { places: 2, mode: NearestRule::HalfUp })
        );
        assert!(
            one.placements()?.iter().any(|p| p.claim == &yearly),
            "hand-listed PMUS yearly range market must enter System One placements"
        );
        assert!(
            !cut0.claims.iter().any(|c| c.claim == yearly),
            "hand-listed PMUS yearly range market must not bind automated simple-average declared terms"
        );
        Ok(())
    })?;

    // 1. Dynamic pre-tie -> post-tie control on a fresh non-tie SystemOne seeded with the two
    // non-tie KXBTC15M settlements (`26DEC140100` & `26DEC161100`): before the real half-cent tie
    // arrives, KXBTC15M stays `TieOpen` admitting `(Kalshi=0, PMUS=1)`; after folding the real
    // `KXBTC15M-26DEC160445-45` tie (`43813.7850 -> 43813.79`), it upgrades automatically to
    // `HalfUp` and collapses the certified factor to `{(0, 0), (1, 1)}`.
    let rel1: Vec<(String, u64, String)> = serde_json::from_str(include_str!(
        "../../../../rows/evidence/fixtures/witness/relayed_20261214T0600Z.json"
    ))
    .map_err(|e| e.to_string())?;
    let rel2: Vec<(String, u64, String)> = serde_json::from_str(include_str!(
        "../../../../rows/evidence/fixtures/witness/relayed_20261216T1600Z.json"
    ))
    .map_err(|e| e.to_string())?;
    let pre_tie_ticks: Vec<view::Event> = rel1
        .iter()
        .chain(rel2.iter())
        .filter(|(id, _, _)| id == "BRTI")
        .map(|(id, ms, val)| relayed(id, *ms, val))
        .collect();
    let _ = fresh_tape_and(SystemOne::new("system-one test")?, |view, one| {
        let seed_stamp = view::Stamp { monotonic_ns: 7_000_000, wall_ns: 1_797_437_000_000_000_000 };
        for ev in &pre_tie_ticks {
            view.apply(7_000_000, seed_stamp, ev);
        }
        one.apply_transition(view, &pre_tie_ticks)?;
        frame(view, one, "kalshi", "rest/series", include_bytes!("../../../../rows/evidence/fixtures/witness/series_KXBTC15M.json"));
        frame(view, one, "kalshi", "rest/events_settled", include_bytes!("../../../../rows/evidence/fixtures/witness/events_settled_KXBTC15M-26DEC140100.json"));
        frame(view, one, "kalshi", "rest/events_settled", include_bytes!("../../../../rows/evidence/fixtures/witness/events_settled_KXBTC15M-26DEC161100.json"));
        for (url, body) in GOVERNING {
            frame(view, one, "issuer", "http/governing", &governing_record(url, body));
        }
        for (url, body) in GOVERNING_CRYPTO {
            frame(view, one, "issuer", "http/governing", &governing_record(url, body));
        }
        for (url, body) in PMUS_PRODUCT_TERMS {
            frame(view, one, "issuer", "http/governing", &governing_record(url, body));
        }
        frame(view, one, "polymarket-us", "rest/markets", &reply);

        let before = one.lowered()?;
        let kx_before = before
            .claims
            .iter()
            .find(|c| c.claim == kalshi)
            .and_then(|c| c.observation_term.as_ref())
            .ok_or("KXBTC15M before tie")?;
        assert_eq!(
            FixingRounding::split_fixing(&kx_before.fixing).map_err(str::to_owned)?.1,
            Some(FixingRounding { places: 2, mode: NearestRule::TieOpen })
        );
        let factor_before = before
            .factors
            .iter()
            .find(|f| f.claims.contains(&kalshi) && f.claims.contains(&pmus))
            .ok_or("certified factor before tie")?;
        let Allowed::Rows(rows_before) = &factor_before.allowed else { return Err("rows before".into()) };
        let kb = factor_before.claims.iter().position(|c| c == &kalshi).ok_or("k before")?;
        let pb = factor_before.claims.iter().position(|c| c == &pmus).ok_or("p before")?;
        assert!(rows_before.iter().any(|r| r[kb] == cash(0) && r[pb] == cash(1)), "before tie, TieOpen admits (0, 1)");

        // 2. Fold the real 2026-12-16T09:45:00Z BRTI ticks (mean = 43813.7850) + settled
        // KXBTC15M-26DEC160445-45 (`expiration_value = 43813.79`).
        let stamp = view::Stamp { monotonic_ns: 9_000_000, wall_ns: 1_797_414_400_000_000_000 };
        for ev in &ticks {
            view.apply(9_000_000, stamp, ev);
        }
        one.apply_transition(view, &ticks)?;
        frame(view, one, "kalshi", "rest/events_settled", &kalshi_tie_bytes);

        // 3. After the real even-digit .xx5 tie, KXBTC15M upgrades automatically to HalfUp
        // (WallAuthority::Compiled) and certifies BOTH cross-venue directions: exact identity
        // {(0, 0), (1, 1)} with zero tie disagreement!
        let after = one.lowered()?;
        let kx_after = after
            .claims
            .iter()
            .find(|c| c.claim == kalshi)
            .and_then(|c| c.observation_term.as_ref())
            .ok_or("KXBTC15M after tie")?;
        assert!(kx_after.basis.as_ref().is_some_and(WallAuthority::certified));
        assert_eq!(
            FixingRounding::split_fixing(&kx_after.fixing).map_err(str::to_owned)?.1,
            Some(FixingRounding { places: 2, mode: NearestRule::HalfUp })
        );
        let factor_after = after
            .factors
            .iter()
            .find(|f| f.claims.contains(&kalshi) && f.claims.contains(&pmus))
            .ok_or("certified factor after tie")?;
        assert!(factor_after.authorities.iter().all(WallAuthority::certified));
        let Allowed::Rows(rows_after) = &factor_after.allowed else { return Err("rows after".into()) };
        let ka = factor_after.claims.iter().position(|c| c == &kalshi).ok_or("k after")?;
        let pa = factor_after.claims.iter().position(|c| c == &pmus).ok_or("p after")?;
        assert!(rows_after.iter().all(|r| r[ka] == r[pa]), "both venues HalfUp => exact identity at same strike");
        assert!(rows_after.iter().any(|r| r[ka] == cash(0) && r[pa] == cash(0)));
        assert!(rows_after.iter().any(|r| r[ka] == cash(1) && r[pa] == cash(1)));
        Ok(())
    })?;
    Ok(())
}

#[test]
fn depends_scoped_withholding_eliminates_global_kill_switches_and_boot_from_view_matches_read_view(
) -> Result<(), String> {
    use exact::name::{Agreement, Quantity, Scoped, Source};
    use exact::schema::{Param, ParamValue};
    use reading::semantic::depends::{keys_of, scope_keys, tick_keys, Index};
    use reading::semantic::live::TermClock;

    let rel1: Vec<(String, u64, String)> = serde_json::from_str(include_str!(
        "../../../../rows/evidence/fixtures/witness/relayed_20261214T0600Z.json"
    ))
    .map_err(|e| e.to_string())?;
    let brti_ticks: Vec<view::Event> = rel1
        .iter()
        .filter(|(id, _, _)| id == "BRTI")
        .map(|(id, ms, val)| relayed(id, *ms, val))
        .collect();

    let (mut view, mut one) = folded(REPLY.as_bytes());
    let seed_stamp = Stamp { monotonic_ns: view.cut_u64(), wall_ns: 1_797_437_000_000_000_000 };
    let tick_seq = view.cut_u64();
    for ev in &brti_ticks {
        view.apply(tick_seq, seed_stamp, ev);
    }
    one.apply_transition(&view, &brti_ticks)?;
    frame(&mut view, &mut one, "kalshi", "rest/series", include_bytes!("../../../../rows/evidence/fixtures/witness/series_KXBTC15M.json"));
    frame(&mut view, &mut one, "kalshi", "rest/events_settled", include_bytes!("../../../../rows/evidence/fixtures/witness/events_settled_KXBTC15M-26DEC140100.json"));

    let lowered = one.lowered()?;
    let census = one.decision_census().clone();
    let index = Index::of(&lowered);
    let kxhighny_claims: BTreeSet<ClaimKey> = lowered
        .claims
        .iter()
        .filter(|c| c.claim.code.split_once('-').map(|(p, _)| p) == Some("KXHIGHNY"))
        .map(|c| c.claim.clone())
        .collect();
    let kxbtc_claims: BTreeSet<ClaimKey> = lowered
        .claims
        .iter()
        .filter(|c| c.claim.code.split_once('-').map(|(p, _)| p) == Some("KXBTC15M"))
        .map(|c| c.claim.clone())
        .collect();
    assert!(!kxhighny_claims.is_empty() && !kxbtc_claims.is_empty());

    // 1. Non-ContractSpec / non-TradingClose VenueTermDeclared (e.g. fee/margin/reward) emits 0 keys
    //    and withholds 0 claims (no venue-wide Origin kill-switch).
    let non_spec_term = view
        .venue_terms()
        .values()
        .find(|t| {
            t.origin == "kalshi"
                && !matches!(
                    t.rule,
                    view::terms::VenueTermRule::ContractSpec(_)
                        | view::terms::VenueTermRule::TradingClose { .. }
                )
        })
        .ok_or("expected real non-ContractSpec kalshi VenueTermRecord")?
        .clone();
    let mut clock = TermClock::at(&view);
    let non_spec_ev = view::Event::VenueTermDeclared(non_spec_term);
    let (crossed_fee, fee_scopes) = clock.receipt_scopes(seed_stamp.wall_ns + 1, std::slice::from_ref(&non_spec_ev));
    assert!(!crossed_fee && fee_scopes.is_empty(), "non-ContractSpec term must not trigger TermClock scopes");
    let mut fee_keys = Vec::new();
    keys_of(&view, view.cut_u64(), &non_spec_ev, &mut fee_keys);
    assert!(fee_keys.is_empty(), "non-ContractSpec VenueTermDeclared must emit 0 depend keys");
    let (moved_fee, _) = index.moved(&fee_keys);
    assert!(moved_fee.is_empty(), "fee/margin/reward VenueTermDeclared must withhold 0 claims");

    // 2. Unseen unrelated publisher series tick emits 0 keys and withholds 0 claims (no Key::Everything).
    let mut unrelated_tick_keys = Vec::new();
    tick_keys(
        &census.watch,
        &(b"unseen-publisher".to_vec(), "UNRELATED_SERIES_999".to_owned(), 1_797_999_999_000),
        &mut unrelated_tick_keys,
    );
    assert!(unrelated_tick_keys.is_empty(), "unrelated unseen series must emit 0 depend keys");
    let (moved_unrelated, _) = index.moved(&unrelated_tick_keys);
    assert!(moved_unrelated.is_empty());

    // 3. Adversarial soundness: an unseen rival publisher emitting "BRTI" MUST withhold BRTI
    //    constructions (via watch.mentioned_constructions) while keeping KXHIGHNY untouched!
    let mut rival_keys = Vec::new();
    tick_keys(
        &census.watch,
        &(b"other publisher".to_vec(), "BRTI".to_owned(), 1_797_999_999_000),
        &mut rival_keys,
    );
    let (moved_rival, _) = index.moved(&rival_keys);
    assert!(
        kxbtc_claims.iter().all(|c| moved_rival.contains(c)),
        "rival BRTI publisher must withhold all KXBTC15M claims"
    );
    assert!(
        kxhighny_claims.is_disjoint(&moved_rival),
        "rival BRTI publisher must not withhold unrelated KXHIGHNY claims"
    );

    // 4. Non-UTF-8 ids never trigger global withholding.
    let bad_agreement = Agreement::of(Scoped::of(b"kalshi", &[0xff, 0xfe]));
    let bad_source = Source::of(Scoped::of(b"issuer", &[0xff, 0xfe]));
    let non_utf8_events = [
        view::Event::AgreementTerms { agreement: bad_agreement.clone(), params: Vec::new() },
        view::Event::SettlementFinalized { listing: bad_agreement.clone() },
        view::Event::SourceUnavailable {
            source: bad_source,
            status_code: 404,
            detail: "not found".to_owned(),
            observed_utc: None,
        },
    ];
    let bad_cut = view.cut_u64();
    let mut bad_keys = Vec::new();
    for ev in &non_utf8_events {
        view.apply(bad_cut, seed_stamp, ev);
    }
    for ev in &non_utf8_events {
        keys_of(&view, bad_cut, ev, &mut bad_keys);
    }
    let (moved_bad, _) = index.moved(&bad_keys);
    assert!(moved_bad.is_empty(), "non-UTF-8 ids with no descendants must withhold 0 claims");

    // 5. Parent AgreementTerms withholds ONLY its descendants/family, never unrelated series on the same origin.
    let btc_parent = lowered
        .claims
        .iter()
        .find(|c| kxbtc_claims.contains(&c.claim))
        .and_then(|c| c.depends.ancestors.first().cloned())
        .ok_or("KXBTC15M claim must have a parent ancestor")?;
    let parent_ag = Agreement::of(Scoped::of(&btc_parent.0, &btc_parent.1));
    let parent_ev = view::Event::AgreementTerms {
        agreement: parent_ag,
        params: vec![Param {
            quantity: Quantity::of(Scoped::of(b"kalshi", b"test_note")),
            value: ParamValue::Quantity {
                quantity: Quantity::of(Scoped::of(b"kalshi/note", b"updated")),
            },
        }],
    };
    let parent_cut = view.cut_u64();
    view.apply(parent_cut, seed_stamp, &parent_ev);
    let mut parent_keys = Vec::new();
    keys_of(&view, parent_cut, &parent_ev, &mut parent_keys);
    let (moved_parent, _) = index.moved(&parent_keys);
    assert!(
        kxbtc_claims.iter().all(|c| moved_parent.contains(c)),
        "parent AgreementTerms must withhold its descendants and family"
    );
    assert!(
        kxhighny_claims.is_disjoint(&moved_parent),
        "parent AgreementTerms must not wipe unrelated KXHIGHNY claims on the same origin"
    );

    // 6. Scoped ContractSpec VenueTermDeclared + TermClock crossing withholds ONLY matching listings.
    let mut scoped_spec = view
        .all_structural_venue_terms()
        .find(|t| matches!(t.rule, view::terms::VenueTermRule::ContractSpec(_)))
        .ok_or("expected recorded ContractSpec")?
        .clone();
    scoped_spec.origin = "kalshi".to_owned();
    scoped_spec.id = "test_scoped_kxhighny".to_owned();
    let target_code = kxhighny_claims.iter().next().ok_or("one kxhighny claim")?.code.clone();
    scoped_spec.scope = view::TermScope {
        role: None,
        when: vec![view::TermCondition {
            term: "listing_code".to_owned(),
            values: vec![target_code.clone()],
        }],
    };
    let boundary_ns = seed_stamp.wall_ns + 1_000;
    scoped_spec.effective_from = Some(view::terms::utc_from_wall_ns(boundary_ns));
    scoped_spec.effective_until = None;
    let spec_ev = view::Event::VenueTermDeclared(scoped_spec);
    let (crossed_before, decl_scopes) = clock.receipt_scopes(boundary_ns - 1, &[spec_ev]);
    assert!(!crossed_before && !decl_scopes.is_empty());
    let (crossed_at, crossed_scopes) = clock.receipt_scopes(boundary_ns, &[]);
    assert!(crossed_at && !crossed_scopes.is_empty());
    let mut spec_keys = Vec::new();
    scope_keys(&view, &crossed_scopes, &mut spec_keys);
    let (moved_spec, _) = index.moved(&spec_keys);
    assert!(
        moved_spec.iter().any(|c| c.code == target_code),
        "scoped ContractSpec crossing must withhold targeted listing"
    );
    assert!(
        kxbtc_claims.is_disjoint(&moved_spec),
        "scoped ContractSpec crossing must not withhold unrelated KXBTC15M claims"
    );

    // 7. SystemOne::boot_from_view matches read_view identically, carries origin_cut, and fails closed
    //    on zero, mismatched, or repeated boot.
    let origin = view.cut_u64();
    let mut booted = SystemOne::new("system-one test")?;
    assert!(booted.boot_from_view(&view, 0).is_err(), "zero origin_cut must fail closed");
    assert!(booted.boot_from_view(&view, origin + 1).is_err(), "mismatched origin_cut must fail closed");
    booted.boot_from_view(&view, origin)?;
    assert_eq!(booted.origin_cut(), origin);
    assert_eq!(booted.decision_census().origin_cut, origin);
    assert!(booted.boot_from_view(&view, origin).is_err(), "second boot_from_view must fail closed");

    let mut via_read = SystemOne::new("system-one test")?;
    via_read.read_view(&view)?;
    assert_eq!(via_read.origin_cut(), 0);
    assert_eq!(via_read.decision_census().origin_cut, 0);
    same_relation(&booted.lowered()?, &via_read.lowered()?)
}

#[test]
fn semgen_content_digest_matches_projected_scope_and_flips_only_on_rival_publisher_refutation(
) -> Result<(), String> {
    use exact::name::{Party, Quantity, Scoped};
    use reading::semantic::depends::semgen_for_claims;
    use reading::semantic::publication::Publication;

    let rel1: Vec<(String, u64, String)> = serde_json::from_str(include_str!(
        "../../../../rows/evidence/fixtures/witness/relayed_20261214T0600Z.json"
    ))
    .map_err(|e| e.to_string())?;
    let brti_ticks: Vec<view::Event> = rel1
        .iter()
        .filter(|(id, _, _)| id == "BRTI")
        .map(|(id, ms, val)| relayed(id, *ms, val))
        .collect();

    let (mut view, mut one) = folded(REPLY.as_bytes());
    let seed_stamp = Stamp { monotonic_ns: view.cut_u64(), wall_ns: 1_797_437_000_000_000_000 };
    let tick_seq = view.cut_u64();
    for ev in &brti_ticks {
        view.apply(tick_seq, seed_stamp, ev);
    }
    one.apply_transition(&view, &brti_ticks)?;
    frame(&mut view, &mut one, "kalshi", "rest/series", include_bytes!("../../../../rows/evidence/fixtures/witness/series_KXBTC15M.json"));
    frame(&mut view, &mut one, "kalshi", "rest/events_settled", include_bytes!("../../../../rows/evidence/fixtures/witness/events_settled_KXBTC15M-26DEC140100.json"));

    let mut kept = Publication::start(&mut one)?;
    let before_map = semgen_for_claims(kept.snapshot(), None);
    let btc_claims: BTreeSet<ClaimKey> = before_map
        .keys()
        .filter(|c| c.code.split_once('-').map(|(p, _)| p) == Some("KXBTC15M"))
        .cloned()
        .collect();
    let ny_claims: BTreeSet<ClaimKey> = before_map
        .keys()
        .filter(|c| c.code.split_once('-').map(|(p, _)| p) == Some("KXHIGHNY"))
        .cloned()
        .collect();
    assert!(!btc_claims.is_empty() && !ny_claims.is_empty());

    // 1. Projected connected scope produces bit-for-bit identical SemGen digests to full relation.
    let sample_btc = btc_claims.iter().next().ok_or("one btc claim")?;
    let mut scope: BTreeSet<_> = kept
        .snapshot()
        .claims
        .iter()
        .filter(|row| row.claim == *sample_btc)
        .map(|row| row.clause.clone())
        .collect();
    one.expand_scope(&mut scope);
    let projected = kept.project(&scope);
    let proj_map = semgen_for_claims(&projected, None);
    assert_eq!(proj_map.get(sample_btc), before_map.get(sample_btc));

    // 2. Rival publisher emits "BRTI" with ZERO listing rule changes: every KXBTC15M SemGen
    //    state_digest flips immediately, while every KXHIGHNY state_digest stays identical.
    let rival_ticks: Vec<view::Event> = brti_ticks
        .iter()
        .cloned()
        .map(|mut ev| {
            if let view::Event::StreamTick { party, quantity, .. } = &mut ev {
                *party = Party::of(Scoped::of(b"publisher", b"other publisher"));
                *quantity = Quantity::of(Scoped::of(b"other publisher", b"BRTI"));
            }
            ev
        })
        .collect();
    let rival_seq = view.cut_u64();
    for ev in &rival_ticks {
        view.apply(rival_seq, seed_stamp, ev);
    }
    one.apply_transition(&view, &rival_ticks)?;
    let changed = kept.update(&mut one)?;
    assert!(!changed.is_empty());
    let after_map = semgen_for_claims(kept.snapshot(), None);
    for claim in &btc_claims {
        assert_ne!(
            before_map.get(claim),
            after_map.get(claim),
            "rival BRTI publisher must flip KXBTC15M SemGen digest for {claim:?}"
        );
    }
    for claim in &ny_claims {
        assert_eq!(
            before_map.get(claim),
            after_map.get(claim),
            "rival BRTI publisher must leave unrelated KXHIGHNY SemGen digest intact for {claim:?}"
        );
    }
    Ok(())
}

#[test]
fn evict_ended_absorbs_sufficient_statistics_retracts_dead_clauses_and_matches_chunked_boot(
) -> Result<(), String> {
    use reading::semantic::root;
    use view::Event;

    // 1. Fold real Kalshi KXHIGHNY settled markets (120 ended listings) plus two LIVE open
    //    siblings on the exact same construction & parent event (by cloning a settled listing
    //    declaration under two new codes without any determination).
    let (mut view, mut full_ref) = folded(REPLY.as_bytes());
    let sample = view
        .resolved_listings()
        .next()
        .ok_or("expected settled Kalshi listing in fixture")?;
    let live_a = exact::name::Agreement::of(exact::name::Scoped::of(
        sample.agreement.id().registry(),
        b"KXHIGHNY-LIVE-A",
    ));
    let live_b = exact::name::Agreement::of(exact::name::Scoped::of(
        sample.agreement.id().registry(),
        b"KXHIGHNY-LIVE-B",
    ));
    let stamp = Stamp {
        monotonic_ns: view.cut_u64() + 1,
        wall_ns: 1_797_438_000_000_000_000,
    };
    let live_events = vec![
        Event::ListingDeclared {
            listing: live_a.clone(),
            constituting_source: sample.constituting_source.clone(),
            params: sample.params.clone(),
            legs: Vec::new(),
        },
        Event::ListingDeclared {
            listing: live_b.clone(),
            constituting_source: sample.constituting_source.clone(),
            params: sample.params.clone(),
            legs: Vec::new(),
        },
    ];
    let live_seq = view.cut_u64();
    for ev in &live_events {
        view.apply(live_seq, stamp, ev);
    }
    full_ref.apply_transition(&view, &live_events)?;

    let origin = view.cut_u64();
    assert!(origin > 0);

    // 2. Boot with `evict_ended = true` via chunked `boot_from_view` AND via `read_view`:
    //    both MUST produce byte-identical lowered relations and decision censuses, with ALL 120
    //    settled claims evicted from `LoweredJointRelation` while BOTH live siblings retain the
    //    exact induced payout program and authority counts learned from all 120 settled trials.
    let mut booted = SystemOne::new("system-one test")?;
    booted.set_evict_ended(true)?;
    booted.boot_from_view(&view, origin)?;
    assert!(booted.evict_ended());
    assert_eq!(booted.evicted_ended_count(), 120);
    assert!(
        booted.set_evict_ended(false).is_err(),
        "set_evict_ended on non-fresh fold must fail closed"
    );

    let mut via_read = SystemOne::new("system-one test")?;
    via_read.set_evict_ended(true)?;
    via_read.read_view(&view)?;
    assert_eq!(via_read.evicted_ended_count(), 120);

    let booted_lowered = booted.lowered()?;
    let read_lowered = via_read.lowered()?;
    same_relation(&booted_lowered, &read_lowered)?;

    assert_eq!(
        booted_lowered.claims.len(),
        2,
        "only the 2 live siblings may remain in LoweredJointRelation; all 120 settled claims must be retracted"
    );
    let live_codes: BTreeSet<&str> = booted_lowered
        .claims
        .iter()
        .map(|row| row.claim.code.as_str())
        .collect();
    assert_eq!(live_codes, BTreeSet::from(["KXHIGHNY-LIVE-A", "KXHIGHNY-LIVE-B"]));

    // Sufficient statistics from all 120 settled trials are preserved identically, while all 120
    // dead contracts are actually purged out of SystemOne.listings, Observed.listings, and capped
    // in Construction.trials!
    assert_eq!(
        booted.decision_census().listings,
        2,
        "only the 2 live siblings may remain in SystemOne.listings; all 120 settled listings must be purged"
    );
    assert!(
        booted.observed_listing_count() <= 26,
        "Observed.listings must purge settled contracts beyond the 2 live + 8/unidentified-group exemplars (got {}, unpurged={})",
        booted.observed_listing_count(),
        full_ref.observed_listing_count()
    );
    assert!(
        booted.observed_listing_count() * 4 < full_ref.observed_listing_count(),
        "Observed.listings must shrink >4x after purging ended contracts"
    );
    assert!(
        booted.max_retained_construction_trials() <= 16,
        "redundant confirming Trial payloads must be capped (got {})",
        booted.max_retained_construction_trials()
    );
    assert_eq!(booted.decision_census().trials, full_ref.decision_census().trials);
    assert_eq!(
        booted.decision_census().explained_constructions,
        full_ref.decision_census().explained_constructions
    );
    assert!(booted.decision_census().evict_ended);
    assert!(!full_ref.decision_census().evict_ended);
    // Streaming Meaning root write_to matches root::write byte-for-byte AND shrinks dramatically
    // relative to the unpurged fold!
    let mut streamed_root = Vec::new();
    root::write_to(&booted, &mut streamed_root).map_err(|e| e.to_string())?;
    let root_bytes_check = root::write(&booted);
    assert_eq!(
        streamed_root, root_bytes_check,
        "streaming root::write_to must match root::write byte-for-byte"
    );
    let full_root_bytes = root::write(&full_ref);
    assert!(
        streamed_root.len() * 3 < full_root_bytes.len(),
        "purged Meaning root must be >3x smaller than unpurged fold (purged={}, full={})",
        streamed_root.len(),
        full_root_bytes.len()
    );
    // Live sibling programs match the full non-evicting fold identically.
    let ref_lowered = full_ref.lowered()?;
    for code in ["KXHIGHNY-LIVE-A", "KXHIGHNY-LIVE-B"] {
        let ev_row = booted_lowered
            .claims
            .iter()
            .find(|c| c.claim.code == code)
            .ok_or("missing live claim in evicted relation")?;
        let ref_row = ref_lowered
            .claims
            .iter()
            .find(|c| c.claim.code == code)
            .ok_or("missing live claim in reference relation")?;
        assert!(
            ev_row.programs == ref_row.programs,
            "live sibling programs must match non-evicting fold identically"
        );
        assert!(
            ev_row.basis == ref_row.basis,
            "live sibling authority basis must match non-evicting fold identically"
        );
    }

    // 3. Adversarial root compatibility check: restoring an `evict_ended = true` root into an
    //    `evict_ended = false` fold MUST fail closed, while restoring into `evict_ended = true`
    //    succeeds with identical lowered relation.
    let root_bytes = root::write(&booted);
    let wrong_fresh = SystemOne::new("system-one test")?;
    assert!(
        root::read(wrong_fresh, &root_bytes).is_err(),
        "restoring evict_ended=true root into evict_ended=false fold must fail closed"
    );
    let mut right_fresh = SystemOne::new("system-one test")?;
    right_fresh.set_evict_ended(true)?;
    let restored = root::read(right_fresh, &root_bytes)?;
    same_relation(&restored.lowered()?, &booted_lowered)?;

    // 4. Live settlement transition: ending `live_a` with a final determination absorbs its
    //    trial FIRST, retracts `live_a` from CredalEGraph & LoweredJointRelation, and leaves
    //    `live_b` intact with the incremented trial count (zero dangling anchors).
    let sample_fix = view
        .payout_fix(&sample.agreement)
        .ok_or("expected payout fix on settled fixture")?
        .clone();
    let end_a = Event::Determination {
        listing: live_a.clone(),
        value: sample_fix.value.clone(),
        unit: sample_fix.unit.clone(),
        basis: sample_fix.basis,
        label: sample_fix.label.clone(),
        stated_underlying: sample_fix.stated_underlying.clone(),
        preliminary: false,
    };
    let end_seq = view.cut_u64();
    view.apply(end_seq, stamp, &end_a);
    let trials_before = booted.decision_census().trials;
    booted.apply_transition(&view, [&end_a])?;
    assert_eq!(booted.evicted_ended_count(), 121);
    assert_eq!(
        booted.decision_census().trials,
        trials_before + 1,
        "newly settled live listing must absorb its trial before retracting its live clause"
    );
    let after_end = booted.lowered()?;
    assert_eq!(after_end.claims.len(), 1);
    assert_eq!(after_end.claims[0].claim.code, "KXHIGHNY-LIVE-B");
    assert_eq!(
        booted.decision_census().listings,
        1,
        "settling live_a must purge live_a out of SystemOne.listings immediately"
    );
    assert_eq!(
        booted.graph().clause_count(),
        1,
        "dead clause for live_a must be completely deleted from CredalEGraph"
    );

    // Adversarial late restatement control: re-delivering an event on already-purged `live_a`
    // must stay a zero-work no-op and never resurrect `live_a` into listings or CredalEGraph.
    booted.apply_transition(&view, [&end_a])?;
    assert_eq!(booted.decision_census().listings, 1);
    assert_eq!(booted.graph().clause_count(), 1);

    // 5. Finalized lifecycle on `live_b` retracts the last live clause cleanly to 0 claims
    //    and leaves the learned Construction intact even with 0 live members.
    let fin_b = Event::LifecycleSignal {
        origin: "kalshi".into(),
        target: live_b.clone(),
        kind: view::LifecycleKind::Finalized,
        detail: "settled".into(),
        effective_at: None,
    };
    let fin_seq = view.cut_u64();
    view.apply(fin_seq, stamp, &fin_b);
    booted.apply_transition(&view, [&fin_b])?;
    assert_eq!(booted.evicted_ended_count(), 122);
    assert_eq!(booted.decision_census().listings, 0);
    assert!(
        booted.decision_census().explained_constructions >= 1,
        "learned Construction must survive even after every open contract expires"
    );
    let empty_after = booted.lowered()?;
    assert!(empty_after.claims.is_empty());
    assert_eq!(booted.graph().clause_count(), 0);
    Ok(())
}

#[test]
fn teach_without_keeping_matches_kept_taught_counts_on_real_fixture() -> Result<(), String> {
    let run = |keep: bool| -> Result<SystemOne, String> {
        let (mut view, mut one) = folded_on(&[]);
        if keep {
            one.keep_lessons();
        }
        let fixture: Value = serde_json::from_str(LADDER).map_err(|e| e.to_string())?;
        let series = serde_json::to_vec(&fixture["series"]).map_err(|e| e.to_string())?;
        let event = serde_json::to_vec(&fixture["events_settled"]).map_err(|e| e.to_string())?;
        frame(&mut view, &mut one, "kalshi", "rest/series", &series);
        frame(&mut view, &mut one, "kalshi", "rest/events_settled", &event);
        Ok(one)
    };
    let mut kept = run(true)?;
    let unkept = run(false)?;
    assert_eq!(
        unkept.census().lessons,
        kept.census().lessons,
        "non-keeping fast path must record identical taught counts without cloning BindingTarget edges"
    );
    assert!(
        !kept.take_lessons().is_empty() || kept.census().lessons.is_empty(),
        "kept lessons queue must match recorded counts"
    );
    same_relation(&unkept.lowered()?, &kept.lowered()?)?;
    Ok(())
}

#[test]
fn multi_metric_series_disagreement_refutes_only_its_scoped_parent_kind() -> Result<(), String> {
    use exact::name::{Agreement, Quantity, Scoped};
    use exact::schema::{Param, ParamValue};
    use view::Event;

    let base_reply: Value = serde_json::from_str(REPLY).map_err(|e| e.to_string())?;
    let base_markets = base_reply["markets"]
        .as_array()
        .ok_or("REPLY missing markets")?;
    let mut all_markets = base_markets.clone();
    let kxhighny_events: BTreeSet<String> = base_markets
        .iter()
        .filter_map(|m| m["event_ticker"].as_str().map(str::to_owned))
        .collect();

    // Clone two real Kalshi markets into a separate multi-metric series `KXMULTI` under the exact
    // same `kalshi` issuer pool (with distinct rules text so verbatim observation never merges
    // them with KXHIGHNY), where siblings under one `kalshi event` state DIFFERENT underlying
    // values ("10" vs "99") — reproducing the live `refuted_kinds` scenario.
    let mut multi_a = base_markets[0].clone();
    multi_a["event_ticker"] = json!("KXMULTI-26DEC19");
    multi_a["ticker"] = json!("KXMULTI-26DEC19-A");
    multi_a["rules_primary"] = json!("If Team Alpha scores above 15 on Dec 19, 2026, resolve Yes.");
    multi_a["expiration_value"] = json!("10");
    let mut multi_b = base_markets[1].clone();
    multi_b["event_ticker"] = json!("KXMULTI-26DEC19");
    multi_b["ticker"] = json!("KXMULTI-26DEC19-B");
    multi_b["rules_primary"] = json!("If total yards are between 80 and 120 on Dec 19, 2026, resolve Yes.");
    multi_b["expiration_value"] = json!("99");
    // Open second multi-metric event whose siblings must NOT unify via parent evidence.
    let mut multi_open_a = base_markets[0].clone();
    multi_open_a["event_ticker"] = json!("KXMULTI-26DEC20");
    multi_open_a["ticker"] = json!("KXMULTI-26DEC20-A");
    multi_open_a["rules_primary"] = json!("If Team Alpha scores above 15 on Dec 20, 2026, resolve Yes.");
    multi_open_a["status"] = json!("active");
    multi_open_a["result"] = json!("");
    multi_open_a["expiration_value"] = json!("");
    multi_open_a["settlement_value_dollars"] = Value::Null;
    let mut multi_open_b = base_markets[1].clone();
    multi_open_b["event_ticker"] = json!("KXMULTI-26DEC20");
    multi_open_b["ticker"] = json!("KXMULTI-26DEC20-B");
    multi_open_b["rules_primary"] = json!("If total yards are between 80 and 120 on Dec 20, 2026, resolve Yes.");
    multi_open_b["status"] = json!("active");
    multi_open_b["result"] = json!("");
    multi_open_b["expiration_value"] = json!("");
    multi_open_b["settlement_value_dollars"] = Value::Null;

    all_markets.extend([multi_a, multi_b, multi_open_a, multi_open_b]);
    let combined_reply = serde_json::to_vec(&json!({ "markets": all_markets }))
        .map_err(|e| e.to_string())?;

    let link_event = |event_code: &str, series_code: &str| Event::AgreementTerms {
        agreement: Agreement::of(Scoped::of(b"kalshi event", event_code.as_bytes())),
        params: vec![Param {
            quantity: Quantity::of(Scoped::of(b"parameter", b"series")),
            value: ParamValue::Agreement {
                agreement: Agreement::of(Scoped::of(b"kalshi series", series_code.as_bytes())),
            },
        }],
    };
    let mut links: Vec<Event> = kxhighny_events
        .iter()
        .map(|ev| link_event(ev, "KXHIGHNY"))
        .collect();
    links.push(link_event("KXMULTI-26DEC19", "KXMULTI"));
    links.push(link_event("KXMULTI-26DEC20", "KXMULTI"));

    let run = |links_first: bool| -> Result<SystemOne, String> {
        let (mut view, mut one) = folded_on(&[]);
        let apply_links = |view: &mut view::Folded, one: &mut SystemOne| -> Result<(), String> {
            let seq = view.cut_u64();
            let stamp = Stamp {
                monotonic_ns: seq,
                wall_ns: 1_797_134_400_000_000_000,
            };
            for ev in &links {
                view.apply(seq, stamp, ev);
            }
            one.apply_transition(view, &links)
        };
        if links_first {
            apply_links(&mut view, &mut one)?;
            frame(&mut view, &mut one, "kalshi", "rest/markets", &combined_reply);
        } else {
            frame(&mut view, &mut one, "kalshi", "rest/markets", &combined_reply);
            apply_links(&mut view, &mut one)?;
        }
        Ok(one)
    };

    let before_order = run(true)?;
    let after_order = run(false)?;
    // Exactly 2 kinds are refuted: (1) KXHIGHNY's series-level parent across 20 distinct days,
    // and (2) KXMULTI's event-level parent whose siblings stated "10" vs "99". KXHIGHNY's
    // event-level parent stays unrefuted (disagreements = 0).
    assert_eq!(
        before_order.census().refuted_kinds,
        2,
        "only KXMULTI's scoped event kind and multi-day series kind may be refuted"
    );
    assert_eq!(after_order.census().refuted_kinds, 2);

    let lowered_before = before_order.lowered()?;
    let lowered_after = after_order.lowered()?;
    same_relation(&lowered_before, &lowered_after)?;

    // Positive control: KXHIGHNY still produces its parent-unified credal factors across every day
    // (joining buckets and tails under one event with zero disagreements).
    let kxhighny_parent_factors: Vec<_> = lowered_before
        .credal_factors
        .iter()
        .filter(|f| {
            f.observation.is_none()
                && f.claims.iter().all(|c| c.code.split('-').next() == Some("KXHIGHNY"))
                && f.authorities.iter().any(|a| {
                    matches!(a, WallAuthority::Inferred { pairs, disagreements: 0, .. } if *pairs > 0)
                })
        })
        .collect();
    assert_eq!(
        kxhighny_parent_factors.len(),
        kxhighny_events.len(),
        "KXMULTI disagreement must NOT poison KXHIGHNY's parent-unified credal factors"
    );

    // Adversarial control: KXMULTI emits ZERO parent-unified credal factors.
    let kxmulti_parent_factors = lowered_before
        .credal_factors
        .iter()
        .filter(|f| {
            f.observation.is_none()
                && f.claims.iter().any(|c| c.code.split('-').next() == Some("KXMULTI"))
        })
        .count();
    assert_eq!(
        kxmulti_parent_factors, 0,
        "refuted KXMULTI scoped kind must emit zero parent-unified credal factors"
    );
    Ok(())
}

#[test]
fn production_semantic_walls_emit_non_negative_and_fixing_order_walls() -> Result<(), String> {
    let settled: Value = serde_json::from_str(PMUS_1600Z).map_err(|e| e.to_string())?;
    let settled = settled["markets"].as_array().ok_or("markets")?.clone();
    let open = pmus_open_next_day(&settled)?;
    let template = open
        .iter()
        .find(|m| m["slug"] == json!("cpc-btc-above-hr-2026-12-17-1600z-42800"))
        .ok_or("template 42800")?
        .clone();

    let make_touch = |slug: &str, dir: &str, start: &str, end: &str, strike: &str| {
        let mut m = template.clone();
        m["slug"] = json!(slug);
        m["question"] = json!(format!("BTC {dir} {strike} over {start}..{end}"));
        m["description"] = json!(format!(
            "Rolling 60-second 20% trimmed mean of BRTI over {start} to {end} vs {strike}."
        ));
        if let Some(sides) = m["marketSides"].as_array_mut() {
            for s in sides {
                s["identifier"] = json!(slug);
            }
        }
        m["assetPriceTerms"]["marketType"] = json!("ASSET_PRICE_MARKET_TYPE_ONE_TOUCH");
        m["assetPriceTerms"]["direction"] = json!(dir);
        m["assetPriceTerms"]["windowStart"] = json!(start);
        m["assetPriceTerms"]["windowEnd"] = json!(end);
        m["assetPriceTerms"]["strike"]["value"] = json!(strike);
        m
    };

    let touch_hi_yr = make_touch(
        "cpc-btc-reach-yr-2026-45000",
        "ASSET_PRICE_DIRECTION_UP",
        "2026-12-01T00:00:00Z",
        "2027-01-01T00:00:00Z",
        "45000",
    );
    let touch_hi_dec = make_touch(
        "cpc-btc-reach-dec-2026-45000",
        "ASSET_PRICE_DIRECTION_UP",
        "2026-12-10T00:00:00Z",
        "2026-12-20T00:00:00Z",
        "45000",
    );
    let touch_lo_dec = make_touch(
        "cpc-btc-dip-dec-2026-45000",
        "ASSET_PRICE_DIRECTION_DOWN",
        "2026-12-10T00:00:00Z",
        "2026-12-20T00:00:00Z",
        "45000",
    );

    let run = |reverse: bool| -> Result<LoweredJointRelation, String> {
        let mut list = vec![
            template.clone(),
            touch_hi_yr.clone(),
            touch_hi_dec.clone(),
            touch_lo_dec.clone(),
        ];
        if reverse {
            list.reverse();
        }
        let reply = serde_json::to_vec(&json!({"markets": list})).map_err(|e| e.to_string())?;
        let opened = SystemOne::new("system-one test")?;
        let one = fresh_tape_and(opened, |view, one| {
            for (url, body) in PMUS_PRODUCT_TERMS {
                frame(view, one, "issuer", "http/governing", &governing_record(url, body));
            }
            frame(view, one, "polymarket-us", "rest/markets", &reply);
            Ok(())
        })?;
        one.lowered()
    };

    let fwd = run(false)?;
    let rev = run(true)?;
    same_relation(&fwd, &rev)?;

    // 1. Cross-horizon fixing-order binary SemanticWalls emit in production (`walls > 0`) and
    //    lower into certified Γ factors:
    //    `touch_hi_yr >= touch_hi_dec`, `touch_hi_dec >= touch_lo_dec`, `touch_hi_yr >= touch_lo_dec`.
    let binary_walls: Vec<_> = fwd.walls.iter().filter(|w| w.coords.len() == 2).collect();
    assert_eq!(
        binary_walls.len(),
        3,
        "expected exactly 3 certified cross-horizon ordering walls (yr>=dec, dec_max>=dec_min, yr_max>=dec_min), got {}",
        binary_walls.len()
    );
    assert!(
        binary_walls
            .iter()
            .all(|w| matches!(w.authority, WallAuthority::Compiled { .. })),
        "cross-horizon ordering walls on certified fixings must carry Compiled authority"
    );

    let ck = |code: &str| ClaimKey {
        registry: "polymarket-us market".into(),
        code: code.into(),
    };
    let yr_k = ck("cpc-btc-reach-yr-2026-45000");
    let dec_k = ck("cpc-btc-reach-dec-2026-45000");
    let dip_k = ck("cpc-btc-dip-dec-2026-45000");
    let hr_k = ck("cpc-btc-above-hr-2026-12-17-1600z-42800");
    let cash = |v: u64| NormativeOutcome::Cash(Q::from_u64(v));

    let yr_dec_factor = fwd
        .factors
        .iter()
        .find(|f| f.claims.contains(&yr_k) && f.claims.contains(&dec_k))
        .ok_or("missing certified Γ factor coupling nested running_max touch_hi_yr >= touch_hi_dec")?;
    assert!(yr_dec_factor.authorities.iter().all(WallAuthority::certified));
    let Allowed::Rows(rows) = &yr_dec_factor.allowed else {
        return Err("expected Rows".into());
    };
    let i_yr = yr_dec_factor.claims.iter().position(|c| c == &yr_k).ok_or("yr")?;
    let i_dec = yr_dec_factor.claims.iter().position(|c| c == &dec_k).ok_or("dec")?;
    assert!(
        rows.iter().all(|r| !(r[i_yr] == cash(0) && r[i_dec] == cash(1))),
        "nested running_max must forbid (yr_reach=0, dec_reach=1)"
    );
    assert!(
        rows.iter().any(|r| r[i_yr] == cash(1) && r[i_dec] == cash(0)),
        "yr_reach=1 with dec_reach=0 must stay admissible"
    );

    // 3. Overlapping running_max >= running_min: if max < 45000 (reach=0) then min <= max < 45000
    //    so dip (min <= 45000) MUST pay 1! Hence (dec_reach=0, dec_dip=0) is strictly forbidden!
    let max_min_factor = fwd
        .factors
        .iter()
        .find(|f| f.claims.contains(&dec_k) && f.claims.contains(&dip_k))
        .ok_or("missing certified Γ factor coupling overlapping running_max >= running_min")?;
    let Allowed::Rows(mm_rows) = &max_min_factor.allowed else {
        return Err("expected Rows".into());
    };
    let j_max = max_min_factor.claims.iter().position(|c| c == &dec_k).ok_or("max")?;
    let j_min = max_min_factor.claims.iter().position(|c| c == &dip_k).ok_or("min")?;
    assert!(
        mm_rows.iter().all(|r| !(r[j_max] == cash(0) && r[j_min] == cash(0))),
        "overlapping max >= min at equal strike must forbid (reach=0, dip=0)"
    );

    // 4. Adversarial control: `touch_hi_yr` uses 20% trimmed mean whereas `above-hr` uses simple
    //    untrimmed mean — different base statistics MUST NOT be joined by a bogus ordering wall!
    assert!(
        !fwd.factors.iter().any(|f| f.claims.contains(&yr_k) && f.claims.contains(&hr_k)),
        "20%-trimmed running_max must NEVER emit an unsound ordering wall against untrimmed simple mean"
    );
    Ok(())
}
