//! All 21 challenges from the first 44 report days. Keep cases where
//! issuer determination conflicts with the original station calculation.
use exact::{
    name::{Quantity, Scoped, Source},
    num::Q,
    schema::{Param, ParamValue},
};
use reading::{
    corpus::{Corpus, Document, Rulebook},
    formula::{Bindings, Statement, ValueExpr},
    governing::{declaration, disagreement::Effects},
};
use std::sync::Arc;
use view::{Event, RetainedSourceDocument, Stamp, View};
#[test]
fn price_on_review_is_separate_from_the_published_measurement() {
    let mut view = View::new();
    let mut corpus = Corpus::default();
    let stamp = Stamp {
        monotonic_ns: 1,
        wall_ns: 1,
    };
    let mut count = [0; 3];
    let mut docs = vec![];
    for (url, body) in [
        (
            "https://assets.kalshi.com/contract_terms/GLOBALTEMPERATURE.pdf",
            include_bytes!("fixtures/temperature.pdf").as_slice(),
        ),
        (
            "https://assets.kalshi.com/contract_terms/RAINGLOBALPERIOD.pdf",
            include_bytes!("fixtures/precipitation.pdf").as_slice(),
        ),
    ] {
        let doc = Document::field(b"url", url.as_bytes(), Arc::from(body)).unwrap();
        view.apply(
            0,
            stamp,
            &RetainedSourceDocument::from_bytes(doc.version().source.clone(), body.to_vec())
                .into_event(),
        );
        docs.push(doc.version().source.clone());
        corpus.receive(doc);
    }
    for (d, bytes) in [
        (
            "2026-11-22",
            include_bytes!("fixtures/2026-11-22.json").as_slice(),
        ),
        (
            "2026-12-04",
            include_bytes!("fixtures/2026-12-04.json").as_slice(),
        ),
    ] {
        let url = format!("https://weather.com/kalshi/api/climate/primary?date={d}");
        let event = RetainedSourceDocument::from_bytes(
            Source::of(Scoped::of(b"url", url.as_bytes())),
            bytes.to_vec(),
        )
        .into_event();
        view.apply(1, stamp, &event);
        for o in codec::release::decode(&event, 1, stamp).unwrap() {
            view.record_observation(Arc::new(o)).unwrap();
        }
    }
    let mut grades = std::collections::BTreeMap::new();
    for mut event in codec::declared_frame(
        "kalshi",
        "rest/markets",
        "",
        1,
        include_bytes!("fixtures/adjudication.json"),
    )
    .unwrap()
    {
        if let Event::Determination {
            listing,
            value,
            label,
            ..
        } = &event
        {
            grades.insert(
                view::scoped_key(listing.id()),
                (label.clone(), value.clone()),
            );
        }
        if let Event::ListingDeclared {
            listing, params, ..
        } = &mut event
        {
            let series = std::str::from_utf8(listing.id().code())
                .unwrap()
                .split('-')
                .next()
                .unwrap();
            let source = match series {
                "KXHIGHTHOU" | "KXHIGHTSAN" | "KXLOWTSAN" => &docs[0],
                "KXRAIN" | "KXRAINDPHIL" | "KXRAINORL" => &docs[1],
                _ => panic!(),
            };
            params.push(Param {
                quantity: Quantity::of(Scoped::of(b"quantity", b"contract_terms_url")),
                value: ParamValue::Source {
                    source: source.clone(),
                },
            });
            view.apply(2, stamp, &event);
        }
    }
    for book in Rulebook::listings(&view) {
        let k = view::scoped_key(book.listing.agreement.id());
        let m = declaration(&book, &book.close(&corpus)).unwrap();
        let b = &m.basis;
        let s = b.series.as_ref().expect("identified station");
        let (label, paid) = &grades[&k];
        assert!(!b.overrides.is_empty(), "{:?}", s);
        if label == "scalar" {
            // Two interventions in the same declared fair-price branch, without
            // giving the model the realized payout or inventing a missing fixing.
            let mut w = Bindings::new();
            let mut prices = vec![];
            for f in &b.overrides {
                for n in Statement::Predicate(f.when.clone()).inputs() {
                    w.insert(n.to_owned(), Q::one());
                }
                let ValueExpr::Input { name } = &f.amount else {
                    panic!()
                };
                prices.push(name.clone());
            }
            assert!(b.project(&m.graph, &w).is_err());
            for q in ["0.01", "0.99"] {
                let x = reading::quantity::quantity(q).unwrap();
                for n in &prices {
                    w.insert(n.clone(), x.clone());
                }
                let Effects::Identified(a) = b.project(&m.graph, &w).unwrap() else {
                    panic!()
                };
                assert_eq!(a.len(), 1);
                assert!(a.values().next() == Some(&x));
            }
            count[0] += 1;
        } else if s.subject == "HOU" {
            let row = &view.observations(s)[0];
            assert_eq!(row.literal, "88");
            let h = b.report(row).unwrap();
            let ordinary = m.graph.evaluate(&h).unwrap();
            assert_ne!(ordinary.is_empty(), paid.is_zero());
            let adjudicated = Bindings::from([(
                b.reported.clone().unwrap(),
                reading::quantity::quantity("86").unwrap(),
            )]);
            assert_eq!(
                m.graph.evaluate(&adjudicated).unwrap().is_empty(),
                paid.is_zero()
            );
            count[1] += 1;
        } else {
            if s.subject == "KPHL" {
                let row = &view.observations(s)[0];
                assert_eq!(row.literal, "T");
                assert!(b.conversions["T"].is_zero());
                assert!(m
                    .graph
                    .evaluate(&b.report(row).unwrap())
                    .unwrap()
                    .is_empty());
            } else {
                assert_eq!(s.subject, "KMCO");
                assert_eq!(s.period, "2026-11-07");
            }
            count[2] += 1;
        }
    }
    assert_eq!(count, [17, 2, 2]);
}
