//! Counterfactual changes of one cited dependency on recorded declarations.
use exact::{
    name::{Quantity, Scoped, Source},
    num::Q,
    schema::{Param, ParamValue},
};
use reading::{
    corpus::{Corpus, Document, Rulebook},
    formula::{Bindings, ValueExpr},
    governing::{
        declaration,
        disagreement::{substitute, Effects, Lessons},
        Input,
    },
    quantity::quantity,
};
use std::{collections::BTreeMap, sync::Arc};
use view::{Event, Stamp, View};
fn q(x: &str) -> Q {
    quantity(x).unwrap()
}
#[test]
fn a_prefix_consequence_does_not_invent_its_unit_amount() {
    let doc: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/polymarket-us/catalog/rest_events_price_range.json"
    ))
    .unwrap();
    let mut v = View::new();
    let data = serde_json::to_vec(&doc["payload"]).unwrap();
    for event in codec::declared_frame("polymarket-us", "rest/events", "", 0, &data).unwrap() {
        v.apply(
            0,
            Stamp {
                wall_ns: 1,
                monotonic_ns: 1,
            },
            &event,
        );
    }
    let mut n = 0;
    let mut fired = 0;
    let corpus = Corpus::default();
    for b in Rulebook::listings(&v) {
        let r = declaration(&b, &b.close(&corpus)).unwrap();
        n += 1;
        let mut facts = Bindings::from([(r.basis.reported.clone().unwrap(), q("46123.45"))]);
        let scale = r
            .basis
            .inputs
            .iter()
            .find(|(_, r)| **r == Input::UnitAmount)
            .unwrap()
            .0;
        assert!(r.basis.project(&r.graph, &facts).is_err());
        facts.insert(scale.clone(), q("2"));
        let Effects::Identified(a) = r.basis.project(&r.graph, &facts).unwrap() else {
            panic!()
        };
        if !a.is_empty() {
            assert!(a.values().next() == Some(&q("2")));
            fired += 1;
        }
    }
    assert_eq!(n, 28);
    assert_eq!(fired, 1);
}
fn load(page: &[u8]) -> View {
    let mut view = View::new();
    for ev in codec::declared_frame("kalshi", "rest/markets", "", 1, page).unwrap() {
        view.apply(
            0,
            Stamp {
                monotonic_ns: 1,
                wall_ns: 1,
            },
            &ev,
        );
    }
    view
}
#[test]
fn a_range_is_one_operand_not_a_scalar_prefix() {
    let v = load(include_bytes!("fixtures/operands.json"));
    let c = Corpus::default();
    let mut count = 0;
    for b in Rulebook::listings(&v) {
        let r = declaration(&b, &b.close(&c)).unwrap();
        let p = r.basis.reported.as_ref().unwrap();
        let facts = |price: &str| Bindings::from([(p.clone(), q(price))]);
        let effect = |price: &str| r.basis.project(&r.graph, &facts(price)).unwrap();
        match b.listing.agreement.id().code() {
            b"KXINX-25APR10H1600-B4637" => {
                assert!(matches!(effect("5268.05"),Effects::Identified(x) if x.is_empty()));
                assert!(matches!(effect("4625"),Effects::Identified(x) if !x.is_empty()));
                assert!(matches!(effect("4649.9999"), Effects::Disputed(_)));
            }
            b"KXETH-25JUL0600-B2050" => {
                assert!(matches!(effect("2059.9899995"), Effects::Disputed(_)));
                assert!(matches!(effect("2059"),Effects::Identified(x) if !x.is_empty()));
                assert!(matches!(effect("2060"),Effects::Identified(x) if x.is_empty()));
            }
            // Keep issuer disagreements reproducible: no precision rule is supplied.
            b"KXXRP-25OCT2609-B2.6299500" => {
                assert!(matches!(effect("2.63991"),Effects::Identified(x) if x.is_empty()));
                assert!(v.payout_fix(&b.listing.agreement).unwrap().value == Q::one());
            }
            b"WTI-24JUN17-B79.5" => {
                assert!(matches!(effect("79.72"),Effects::Identified(x) if !x.is_empty()));
                assert!(v.payout_fix(&b.listing.agreement).unwrap().value.is_zero());
            }
            _ => panic!(),
        }
        count += 1;
    }
    assert_eq!(count, 4);
}
#[test]
fn a_score_total_has_no_direction() {
    let v = load(include_bytes!("fixtures/kalshi_settled_markets.json"));
    let c = Corpus::default();
    let mut n = 0;
    for b in Rulebook::listings(&v) {
        let r = declaration(&b, &b.close(&c)).unwrap();
        if !r
            .basis
            .inputs
            .values()
            .any(|i| matches!(i, Input::Participant { .. }))
        {
            continue;
        }
        assert!(r.basis.reported.is_none());
        let mut scores = BTreeMap::from([("LSU".into(), q("15")), ("Arkansas".into(), Q::zero())]);
        // Same score sum and same reported magnitude in both directions.
        let a = r.graph.evaluate(&r.basis.scores(&scores).unwrap()).unwrap();
        assert_eq!(
            a.is_empty(),
            v.payout_fix(&b.listing.agreement).unwrap().value.is_zero()
        );
        scores.insert("LSU".into(), Q::zero());
        scores.insert("Arkansas".into(), q("15"));
        assert_ne!(
            a.is_empty(),
            r.graph
                .evaluate(&r.basis.scores(&scores).unwrap())
                .unwrap()
                .is_empty()
        );
        scores.insert("Outside".into(), q("15"));
        assert!(r.basis.scores(&scores).is_err());
        n += 1;
    }
    assert_eq!(n, 2);
}
#[test]
fn published_definition_disambiguates_while_an_outcome_only_scores() {
    let mut v = load(include_bytes!("fixtures/kalshi_settled_interval_tie.json"));
    let mut c = Corpus::default();
    let b = Rulebook::listings(&v).next().unwrap();
    let r = declaration(&b, &b.close(&c)).unwrap();
    let p = r.basis.reported.as_ref().unwrap();
    let h = Bindings::from([(p.clone(), q("43"))]);
    let Effects::Disputed(diff) = r.basis.project(&r.graph, &h).unwrap() else {
        panic!()
    };
    assert!(diff.left.is_empty() && !diff.right.is_empty());
    let hypothesis = |v: Q| {
        substitute(
            &r.graph,
            &r.basis
                .inputs
                .iter()
                .filter(|(_, x)| matches!(x, Input::Boundary { .. }))
                .map(|(k, _)| (k.clone(), ValueExpr::Const { value: v.clone() }))
                .collect(),
        )
        .unwrap()
    };
    let excluded = hypothesis(Q::zero());
    let included = hypothesis(Q::one());
    let label = v.payout_fix(&b.listing.agreement).unwrap();
    let mut observations = Lessons::default();
    let y = BTreeMap::from([(r.graph.flows[0].key.clone(), label.value.clone())]);
    let receipt = b.listing.agreement.id().code().to_vec();
    for _ in 0..2 {
        observations
            .observe(receipt.clone(), h.clone(), y.clone())
            .unwrap();
    }
    assert!(observations
        .observe(receipt.clone(), h.clone(), BTreeMap::new())
        .is_err());
    let (separator, loss) = observations.compare(&excluded, &included, &[]).unwrap();
    assert!(separator.is_some());
    assert_eq!(loss[0].contradicted.len(), 1);
    assert_eq!(loss[1].distinguished.len(), 1);
    let bytes = include_bytes!("fixtures/temperature.pdf");
    let url = b"https://assets.kalshi.com/contract_terms/GLOBALTEMPERATURE.pdf";
    let doc = Document::field(b"url", url, Arc::from(bytes.as_slice())).unwrap();
    let link = Event::ListingDeclared {
        listing: b.listing.agreement.clone(),
        constituting_source: b.listing.constituting_source.clone(),
        params: vec![Param {
            quantity: Quantity::of(Scoped::of(b"quantity", b"contract_terms_url")),
            value: ParamValue::Source {
                source: Source::of(Scoped::of(b"url", url)),
            },
        }],
        legs: vec![],
    };
    v.apply(
        1,
        Stamp {
            monotonic_ns: 2,
            wall_ns: 2,
        },
        &link,
    );
    v.apply(
        2,
        Stamp {
            monotonic_ns: 3,
            wall_ns: 3,
        },
        &view::RetainedSourceDocument::from_bytes(doc.version().source.clone(), bytes.to_vec())
            .into_event(),
    );
    c.receive(doc.clone());
    let b = Rulebook::listings(&v).next().unwrap();
    let g = declaration(&b, &b.close(&c)).unwrap();
    assert_eq!(g.basis.inputs.len(), 1);
    assert!(g.graph.evaluate(&h).unwrap() == y);
    assert!(g.graph.flows[0]
        .evidence
        .iter()
        .any(|p| &p.original().version == doc.version()));
    assert!(!g.basis.overrides.is_empty());
    let full = g.basis.with_overrides(&g.graph).unwrap();
    let mut status = Bindings::new();
    let mut amounts = vec![];
    for f in &g.basis.overrides {
        let guard = reading::formula::Statement::Predicate(f.when.clone());
        for name in guard.inputs() {
            status.insert(name.to_owned(), Q::one());
        }
        if let ValueExpr::Input { name } = &f.amount {
            amounts.push(name.clone());
        } else {
            panic!("no cited amount")
        }
    }
    assert!(g.basis.project(&g.graph, &status).is_err());
    for p in &amounts {
        status.insert(p.clone(), q("0.99"));
    }
    let Effects::Identified(fair) = g.basis.project(&g.graph, &status).unwrap() else {
        panic!()
    };
    assert!(fair.values().next() == Some(&q("0.99")));
    status.extend(h.clone());
    assert!(full.evaluate(&status).unwrap() == fair);
    let witness = g.graph.separate(&full, &[], &status).unwrap().unwrap();
    assert!(witness.left == y && witness.right == fair);
    for v in status.values_mut() {
        *v = Q::zero();
    }
    status.extend(h.clone());
    assert!(full.evaluate(&status).unwrap() == y);
    c.withdraw(doc.version());
    assert_eq!(declaration(&b, &b.close(&c)).unwrap().basis.inputs.len(), 3);
}

#[test]
fn native_event_evidence_distinguishes_truth_from_the_cash_consequence() {
    let rows = include_str!("fixtures/combination/seven.jsonl");
    let mut event: serde_json::Value = serde_json::from_str(rows.lines().nth(1).unwrap()).unwrap();
    let view = load(&serde_json::to_vec(&event).unwrap());
    let book = Rulebook::listings(&view).next().unwrap();
    let c = Corpus::default();
    let m = declaration(&book, &book.close(&c)).unwrap();
    assert_eq!(m.basis.answer, Some(true));
    assert!(m.basis.reported.is_none());
    let (key, role) = m.basis.inputs.first_key_value().unwrap();
    assert_eq!(role, &Input::Proposition);
    assert!(m.basis.project(&m.graph, &Bindings::new()).is_err());
    let project = |value: &str| {
        m.basis
            .project(&m.graph, &Bindings::from([(key.clone(), q(value))]))
    };
    assert!(matches!(project("0"),Ok(Effects::Identified(a)) if a.is_empty()));
    assert!(
        matches!(project("1"),Ok(Effects::Identified(a)) if a.len()==1 && a.values().next()==Some(&Q::one()))
    );
    assert!(project("0.5").is_err());
    assert!(m.graph.flows[0].evidence.len() >= 3);
    // The same event description, with no declared consequence, cannot award cash.
    event["market"]["rules_primary"] =
        "Pittsburgh wins the Houston vs Pittsburgh Pro Football game".into();
    let view = load(&serde_json::to_vec(&event).unwrap());
    let book = Rulebook::listings(&view).next().unwrap();
    assert!(declaration(&book, &book.close(&c)).is_err());
}

#[test]
fn written_and_structured_strikes_switch_as_whole_guards() {
    let raw = include_str!("fixtures/combination/seven.jsonl")
        .lines()
        .nth(2)
        .unwrap();
    let view = load(raw.as_bytes());
    let book = Rulebook::listings(&view).next().unwrap();
    let c = Corpus::default();
    let m = declaration(&book, &book.close(&c)).unwrap();
    let key = m.basis.reported.as_ref().expect("passing touchdowns");
    let project = |value: &str| {
        m.basis
            .project(&m.graph, &Bindings::from([(key.clone(), q(value))]))
            .unwrap()
    };
    assert!(matches!(project("0.5"),Effects::Identified(a) if a.is_empty()));
    assert!(matches!(project("0.75"), Effects::Disputed(_)));
    assert!(matches!(project("1"),Effects::Identified(a) if a.len()==1));
}
