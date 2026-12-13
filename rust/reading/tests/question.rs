//! Original questions and strike-label controls, FORECASTX product 853047310
//! and 854925908. The numeric occurrence for a strike can repeat in a date.
use exact::{
    name::{Quantity, Scoped},
    num::Q,
    schema::{Param, ParamValue},
};
use reading::{
    corpus::{Corpus, Rulebook},
    formula::Bindings,
    governing::{declaration, disagreement::Effects, question::derive, Input, Public},
    quantity::quantity,
};
use view::{Stamp, View};
#[test]
fn ordered_sides_and_date_attachment() {
    let high = "Will the highest temperature in Atlanta exceed 54 F on December 13, 2026?";
    let low = "Will the lowest temperature in Atlanta be below 38 F on December 13, 2026?";
    for (s, v, y) in [
        (high, "54", [false, false, true]),
        (low, "38", [true, false, false]),
    ] {
        let guard = derive(s, &quantity(v).unwrap()).unwrap();
        assert_eq!(guard.cells, y);
        assert_eq!(&s[guard.operand], v);
        assert_eq!(guard.context.1, " F on December 13, 2026?");
        assert!(derive(s, &quantity("13").unwrap()).is_err());
        assert!(derive(&s.replace(v, "54-55"), &quantity("54").unwrap()).is_err());
    }
}

#[test]
fn native_question_needs_a_cited_side_and_checks_the_scalar_strike() {
    // alphard_ibkr_union 90169, including the native session calendars.
    let mut view = View::new();
    let ingest = |v: &mut View, origin: &str, channel: &str, data: &[u8]| {
        let cut = v.cut_u64();
        let stamp = Stamp {
            monotonic_ns: cut,
            wall_ns: 1_797_134_400_000_000_000,
        };
        for event in codec::declared_frame(origin, channel, "", 1, data).unwrap() {
            v.apply(cut, stamp, &event);
        }
    };
    ingest(
        &mut view,
        "ibkr",
        "tws/v228",
        include_bytes!("../../../rows/evidence/fixtures/ibkr/cfbtc-contract.pb"),
    );
    let mut corpus = Corpus::default();
    let dir = codec::terms::locate_sources_dir().unwrap();
    let bundle = codec::provenance::load_scoped_bundle(&dir, |_| false).unwrap();
    let origin = codec::provenance::DOCUMENT_ORIGIN;
    let source = "ibkr_api_event_contracts";
    for f in &bundle.frames {
        if f.origin == "ibkr" || (f.origin == origin && f.channel != source) {
            ingest(&mut view, &f.origin, &f.channel, &f.payload);
        }
    }
    let before = Rulebook::listings(&view).next().unwrap();
    let question = before.close(&corpus).documents[0].clone();
    corpus.file(question, vec![]).unwrap();
    let read = |b: &Rulebook<'_>| declaration(b, &b.close(&corpus));
    let key = view::scoped_key(before.listing.agreement.id());
    let mut live = Public::default();
    let initial = live.observe(&before, &before.close(&corpus)).unwrap();
    assert_eq!(initial.faults[&key], "missing side");
    let mapping = bundle.frames.iter().find(|f| f.channel == source).unwrap();
    let changed = [(origin.as_bytes().to_vec(), source.as_bytes().to_vec())];
    ingest(&mut view, origin, source, &mapping.payload);
    let admitted = live.refresh(&view, &corpus, &[], &changed).unwrap();
    assert_eq!(admitted.bases[&key].answer, Some(true));
    let mut book = Rulebook::listings(&view).next().unwrap();
    let reading = live.get(&key).unwrap();
    assert!(reading.graph == read(&book).unwrap().graph);
    let conditional = Public::default()
        .observe(&book, &book.close(&Corpus::default()))
        .unwrap();
    let pending = &conditional.conditional[&key];
    assert!(pending.graph == reading.graph);
    assert!(pending.sources == reading.sources);
    let schedule = "forecastex_cfbtc";
    for document in [schedule, source] {
        assert!(reading
            .sources
            .iter()
            .any(|v| v.source.id().code() == document.as_bytes()));
    }
    let cells = |b: &Rulebook<'_>| {
        let m = read(b).unwrap();
        let port = m.basis.reported.as_ref().unwrap();
        let mut facts = Bindings::new();
        for (key, role) in &m.basis.inputs {
            if *role == Input::UnitAmount {
                facts.insert(key.clone(), Q::one());
            }
        }
        [45699, 45700, 45701].map(|price| {
            facts.insert(port.clone(), Q::from_u64(price));
            match m.basis.project(&m.graph, &facts).unwrap() {
                Effects::Identified(amounts) => Some(!amounts.is_empty()),
                Effects::Disputed(_) => None,
            }
        })
    };
    assert_eq!(cells(&book), [Some(false), Some(true), Some(true)]);

    let label = |scope: &[u8], code: &[u8]| ParamValue::Quantity {
        quantity: Quantity::of(Scoped::of(scope, code)),
    };
    let opposite = label(b"side", b"NO");
    book.listing.params.push(Param {
        quantity: Quantity::of(Scoped::of(b"term", b"side")),
        value: opposite.clone(),
    });
    assert!(matches!(read(&book), Err(e) if e == "competing declarations"));
    book.listing.params.pop();
    let replace = |b: &mut Rulebook<'_>, name: &[u8], value| {
        b.listing
            .params
            .iter_mut()
            .find(|p| p.quantity.id().code() == name)
            .unwrap()
            .value = value;
    };
    replace(&mut book, b"side", label(b"right", b"YES"));
    assert!(matches!(read(&book), Err(e) if e == "unbound orientation"));
    replace(&mut book, b"side", opposite);
    assert_eq!(cells(&book), [Some(true), Some(false), Some(false)]);
    replace(&mut book, b"strike", label(b"side", b"YES"));
    assert!(matches!(read(&book), Err(e) if e == "nonscalar comparison endpoint"));
    let strike = |n| ParamValue::Scalar {
        value: Q::from_u64(n),
    };
    replace(&mut book, b"strike", strike(45701));
    assert_eq!(cells(&book), [Some(true), None, Some(false)]);
    book.listing.params.push(Param {
        quantity: Quantity::of(Scoped::of(b"term", b"floor strike")),
        value: strike(45700),
    });
    assert!(matches!(read(&book), Err(e) if e == "multiple structured values for one operand"));

    // Removing the fixing rule splits the measurement from the other
    // strikes. The independently supported answer still has a meaning.
    ingest(&mut view, origin, schedule, b"superseded schedule");
    let schedule_change = [(origin.as_bytes().to_vec(), schedule.as_bytes().to_vec())];
    let split = live.refresh(&view, &corpus, &[], &schedule_change).unwrap();
    assert_ne!(split.bases[&key].reported, admitted.bases[&key].reported);
    assert_eq!(split.bases[&key].answer, Some(true));
    let cold = Rulebook::listings(&view).next().unwrap();
    let reading = live.get(&key).unwrap();
    assert!(reading.graph == read(&cold).unwrap().graph);
    assert!(reading
        .sources
        .iter()
        .all(|v| v.source.id().code() != schedule.as_bytes()));

    ingest(&mut view, origin, source, b"superseded mapping");
    let withdrawn = Rulebook::listings(&view).next().unwrap();
    assert!(matches!(read(&withdrawn), Err(e) if e == "missing side"));
    let removed = live.refresh(&view, &corpus, &[], &changed).unwrap();
    assert_eq!(removed.faults[&key], "missing side");
    assert_eq!(removed.retired, std::slice::from_ref(&key));
    assert!(live.get(&key).is_none());
}

#[test]
fn every_addressed_question() {
    let Some(path) = std::env::var_os("SEM_ARB_QUESTION_PANEL") else {
        return;
    };
    let groups: Vec<serde_json::Value> =
        serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let mut count = 0;
    for g in groups {
        let truth = match g["stat"].as_str() {
            Some("high") => [false, false, true],
            Some("low") => [true, false, false],
            _ => panic!("bad contrast"),
        };
        for x in g["fx"].as_array().unwrap() {
            let text = x["question"].as_str().unwrap();
            let strike = quantity(&x["t"].to_string()).unwrap();
            let r = derive(text, &strike).expect("native question contrast");
            assert_eq!(r.cells, truth, "{text}");
            assert!(derive(text, &strike.add(&exact::num::Q::one())).is_err());
            count += 1;
        }
    }
    println!("native ordinal controls: {count} declarations");
    assert!(count > 0);
}
