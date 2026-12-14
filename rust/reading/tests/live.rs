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
use serde_json::{json, Value};
use view::{Stamp, View};

const REPLY: &str = include_str!("fixtures/kalshi_kxhighny_markets_reply.json");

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
    let mut view = view::Folded::default();
    let mut one = SystemOne::new("system-one test").expect("a version");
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

/// The two governing documents every KXBTCD market names, as Kalshi served them on 14 December
/// 2026: the contract terms and the product certification.
const GOVERNING: [(&str, &[u8]); 2] = [
    (
        "https://assets.kalshi.com/contract_terms/BTC.pdf",
        include_bytes!("fixtures/kalshi_contract_terms_BTC.pdf"),
    ),
    (
        "https://assets.kalshi.com/regulatory/product-certifications/BTC.pdf",
        include_bytes!("fixtures/kalshi_product_certification_BTC.pdf"),
    ),
];

/// The record capture writes of one governing fetch (`issuer`, `http/governing`), carrying the
/// document's bytes as a permanent record does.
fn governing_record(url: &str, body: &[u8]) -> Vec<u8> {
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
                for (layer, bytes) in spans {
                    let body = lesson.bodies.get(layer).expect("a span's layer is carried");
                    assert!(bytes.end <= body.len());
                    layers_read.insert(layer.to_owned());
                }
            }
        }
    }
    // A lesson's slots are the bytes its own market's text writes.
    assert!(!layers_read.is_empty());
    // Taken once: the next take is empty until another settlement teaches.
    assert!(one.take_lessons().is_empty());
}

/// The lessons the fold drew from real settlements train the reader: through GLiNER2.5 and the
/// compositional heads, their loss is finite, and three optimizer steps on its gradient lower what the reader, read without
/// dropout, makes of them.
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
    // One lesson of each task the settlements taught.
    let mut batch = Vec::new();
    let mut bodies = BTreeMap::<String, String>::new();
    let tasks: BTreeSet<String> = lessons.iter().map(|l| l.choice.task.clone()).collect();
    for task in &tasks {
        let lesson = lessons.iter().find(|l| &l.choice.task == task).ok_or("a lesson")?;
        batch.push(lesson.choice.clone());
        for (layer, text) in &lesson.bodies {
            bodies.insert(layer.clone(), text.clone());
        }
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
    for _ in 0..3 {
        let loss = loss_of(&model)?;
        assert!(value(&loss)?.is_finite());
        let grads = GradientsParams::from_grads(loss.backward(), &model);
        assert!(!grads.is_empty());
        // classified(measured_machine): a learning rate that moves fresh heads in three steps
        model = optimizer.step(3e-4, model, grads);
    }
    let after = scored(&model)?;
    eprintln!("lesson loss {before} -> {after} over {} tasks", tasks.len());
    assert!(after.is_finite() && after < before, "{before} -> {after}");
    Ok(())
}

const COMBINATIONS: &str = include_str!("fixtures/kalshi_combinations_reply.json");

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
        // The legs, then the combination itself.
        assert!(f.claims.len() == 3 || f.claims.len() == 4, "{}", f.claims.len());
    }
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
