use super::*;
const ROUNDED: &str = include_str!("../fixtures/formula/rounded.txt");
const DATED: &str = include_str!("../fixtures/formula/dated.txt");

#[test]
fn same_cut_valuation_is_idempotent_and_retracts_the_entire_schedule() {
    use exact::{
        name::{Agreement, Quantity, Scoped, Source},
        schema::{Param, ParamValue},
        text::Text,
    };
    use reading::{
        corpus::{Closure, Corpus, Rulebook},
        governing::Public,
    };
    use view::{scoped_key, Event, Stamp, View};
    // Direct layer intervention: public issuer CUSIP and supplied terms only.
    let id = Agreement::of(Scoped::of(b"CUSIP", b"56653C3Y9"));
    let key = scoped_key(id.id());
    let source = Source::of(Scoped::of(b"SEC layer", b"000110465926110265"));
    let event = Event::ListingDeclared {
        listing: id.clone(),
        constituting_source: source.clone(),
        params: vec![Param {
            quantity: Quantity::of(Scoped::of(b"term", b"pricing supplement")),
            value: ParamValue::Inline {
                source: source.clone(),
                text: Text::from_bytes(DATED.as_bytes()),
            },
        }],
        legs: vec![],
    };
    let mut view = View::new();
    view.apply(
        0,
        Stamp {
            wall_ns: 0,
            monotonic_ns: 0,
        },
        &event,
    );
    let mut corpus = Corpus::default();
    let mut public = Public::default();
    let doc = Document::field(
        b"SEC layer",
        b"000110465926110265",
        Arc::from(DATED.as_bytes()),
    )
    .expect("issuer layer");
    let version = doc.version().clone();
    let compile = |_: &Rulebook<'_>, s: &Closure<'_>| {
        let d = s.document(&version).map_err(|e| e.to_string())?;
        let text = SourceText::read(d).map_err(|e| e.to_string())?;
        Grammar::published()?
            .extract(&text)?
            .history(&units(), None)
    };
    let first = public
        .refresh_with(&view, &corpus, std::slice::from_ref(&id), &[], compile)
        .expect("inquiry");
    assert!(first.faults.contains_key(&key) && first.conditional.contains_key(&key));
    assert!(public.get(&key).is_none());
    let affected = corpus.file(doc.clone(), vec![]).expect("direct document");
    let changed = affected
        .iter()
        .map(|s| scoped_key(s.id()))
        .collect::<Vec<_>>();
    let delta = public
        .refresh_with(&view, &corpus, &[], &changed, compile)
        .expect("bind");
    assert_eq!(delta.updated, std::slice::from_ref(&key));
    let r = public.get(&key).expect("projection");
    assert!(r.cut == view.cut());
    let world = point(&r.graph, "-0.50");
    assert_eq!(public.evaluate(&world).expect("valuation")[&key].len(), 19);
    assert!(public
        .refresh_with(&view, &corpus, &[id], &[], compile)
        .expect("same")
        .updated
        .is_empty());
    assert!(public.refresh(&View::new(), &corpus, &[], &[]).is_err());
    corpus.withdraw(&version);
    let delta = public
        .refresh_with(&view, &corpus, &[], &changed, compile)
        .expect("withdraw");
    assert_eq!(delta.retired, std::slice::from_ref(&key));
    assert!(public.get(&key).is_none());
    assert!(public
        .evaluate(&world)
        .expect("no stale valuation")
        .is_empty());
}
const INDICATIVE: &str = include_str!("../fixtures/formula/indicative.txt");
const PRICED: &str = include_str!("../fixtures/formula/priced.txt");
const STEP: &str = include_str!("../fixtures/formula/step_coupon.txt");

#[test]
fn one_security_two_versions_same_total_different_cash_dates() {
    let initial = read(INDICATIVE);
    let priced = read(PRICED);
    let a = initial.history(&units(), None).expect("initial schedule");
    let b = priced.history(&units(), None).expect("priced schedule");
    assert_eq!(a.ports(), b.ports());
    assert_eq!(a.ports().len(), 108);
    // No history supplied. The graph must itself find a separating path
    // across 36 observations and three simultaneous underlyings.
    let diff = a
        .separate(&b, &[], &Bindings::new())
        .expect("audit")
        .expect("non-equivalent");
    assert!(diff.left != diff.right);
    // At $220.06 the printed IWM trigger is met, but exactly 80% of
    // $275.08 is $220.064. A recovery next month catches up the arrears.
    let mut h = point(&a, "-0.10");
    let dates = &priced.layout.dates;
    assert!(h
        .insert(coordinate(dates[0].observation, "IWM"), q("-5502/27508"))
        .is_some());
    let diff = a
        .separate(&b, &[], &h)
        .expect("closed path")
        .expect("timing");
    assert!(!diff
        .left
        .keys()
        .any(|k| k.due == Clock::Scheduled(dates[0].payment)));
    amount(&b, &h, dates[0].payment, "9.75");
    amount(&b, &h, dates[1].payment, "9.75");
    amount(&a, &h, dates[1].payment, "19.50");
    let total = |rows: &reading::formula::Awards| rows.values().fold(Q::zero(), |s, x| s.add(x));
    assert!(total(&diff.left) == total(&diff.right));
    let variant = read(&PRICED.replace(": | ", ": | | "))
        .history(&units(), None)
        .expect("spacer column");
    assert!(b
        .separate(&variant, &[], &Bindings::new())
        .expect("same schedule")
        .is_none());
}
#[test]
fn a_coupon_observation_can_be_ineligible_for_the_call() {
    let t = read(STEP);
    let g = t.history(&units(), None).expect("dated contingent income");
    let rows = &t.layout.dates;
    assert_eq!(rows.len(), 24);
    assert_eq!(rows.iter().filter(|r| r.callable).count(), 23);
    assert!(!rows[23].callable && rows[23].parameters.is_empty());
    let mut h = point(&g, "-0.5");
    for name in &t.layout.names {
        h.insert(coordinate(rows[23].observation, name), Q::one());
    }
    amount(&g, &h, rows[23].payment, "1008.34");
    assert!(read(&STEP.replace(
        "August 14, 2028* | | | August 21, 2028**",
        "August 13, 2028* | | | August 21, 2028**"
    ))
    .history(&units(), None)
    .is_err());
}
#[test]
fn published_layer_addresses_survive_extraction() {
    use sha2::{Digest, Sha256};
    let data: serde_json::Value =
        serde_json::from_str(include_str!("../fixtures/formula/receipts.json"))
            .expect("source receipts");
    for (label, raw) in [
        ("extrema", EXTREMA),
        ("monitor", MONITOR),
        ("digital", DIGITAL),
        ("delivery", DELIVERY),
        ("monthly", MONTHLY),
        ("rounded", ROUNDED),
        ("dated", DATED),
        ("priced", PRICED),
        ("indicative", INDICATIVE),
        ("step_coupon", STEP),
    ] {
        assert_eq!(
            data[label]["terms"],
            reading::safetensors::hex(&Sha256::digest(raw.as_bytes()).into())
        );
    }
}
#[test]
fn printed_native_barrier_changes_delivery_at_a_tradable_cent() {
    let t = read(ROUNDED);
    t.check().expect("rounded barrier");
    let mut u = units();
    let security = (b"Bloomberg".to_vec(), b"F UN".to_vec());
    u.securities.insert("F UN".into(), security.clone());
    let graph = t.history(&u, None).expect("ordinary");
    assert_eq!(t.layout.dates.len(), 13);
    assert_eq!(t.layout.dates.iter().position(|r| r.callable), Some(5));
    assert!(read(&ROUNDED.replace(
        "sixth Coupon Observation Date",
        "fifth Coupon Observation Date"
    ))
    .history(&u, None)
    .is_err());
    let close = coordinate(t.layout.dates[12].observation, "F UN");
    let mut prior = point(&graph, "-0.5");
    prior.remove(&close);
    let wrong = read(&ROUNDED.replace("$8.31 | 82.9876", "$8.3145 | 82.9876"))
        .history(&u, None)
        .expect("counterfactual");
    let w = graph
        .separate(&wrong, &[], &prior)
        .expect("audit")
        .expect("barrier interval");
    let p = Q::one().add(&w.history[&close]).mul(&q("12.05"));
    assert!(!p.sub(&q("8.31")).is_negative() && p.sub(&q("8.3145")).is_negative());
    prior.insert(close, q("-374/1205"));
    let w = graph
        .separate(&wrong, &[], &prior)
        .expect("audit")
        .expect("cent tie");
    let cash = |a: &reading::formula::Awards| {
        a.iter()
            .filter(|(k, _)| k.asset == u.cash)
            .fold(Q::zero(), |s, (_, q)| s.add(q))
    };
    assert!(cash(&w.left) == q("1011") && cash(&w.right) == q("8.206956"));
    assert!(w
        .right
        .iter()
        .any(|(k, v)| k.asset == security && *v == q("82")));
}
#[test]
fn changing_strikes_and_payment_only_tail_bind_to_their_dates() {
    let t = read(DATED);
    t.check().expect("step down");
    let g = t.history(&units(), None).expect("schedule");
    let schedule = &t.layout.dates;
    assert_eq!(schedule.len(), 18);
    assert!(!schedule[17].callable);
    let all = point(&g, "-0.50");
    let payouts = g.evaluate(&all).expect("no call");
    assert_eq!(payouts.len(), 19);
    assert!(payouts.values().fold(Q::zero(), |s, x| s.add(x)) == q("680"));
    for (i, r) in schedule.iter().enumerate().take(17) {
        let mut path = all.clone();
        let strike = r.parameters["call-level"].clone();
        for name in &t.layout.names {
            path.insert(coordinate(r.observation, name), strike.sub(&Q::one()));
        }
        let paid = g.evaluate(&path).expect("at dated threshold");
        assert_eq!(paid.len(), i + 1);
        amount(&g, &path, r.payment, "1010");
        let name = t.layout.names.first().expect("population");
        path.insert(coordinate(r.observation, name), strike.sub(&q("1.000001")));
        assert_eq!(g.evaluate(&path).expect("strictly below").len(), 19);
    }
    assert!(read(&DATED.replace(
        "$10.00 per $1,000 Principal Amount per month",
        "$10.01 per $1,000 Principal Amount per month"
    ))
    .check()
    .is_err());
    assert!(read(&DATED.replace(
        "N/A | | | March 30, 2028** | | | N/A",
        "March 30, 2028 | | | March 30, 2028** | | | N/A"
    ))
    .history(&units(), None)
    .is_err());
}
