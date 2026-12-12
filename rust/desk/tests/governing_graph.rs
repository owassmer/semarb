//! Actual archived issuer declarations through tape, intake and view. An
//! inactive implication cannot become a losing award or a release instant.
use desk::Desk;
use exact::{
    name::{Agreement, Scoped},
    num::Q,
};
use reading::{
    corpus::{Corpus, Rulebook},
    formula::{Bindings, Clock},
    governing,
    quantity::quantity,
};
use tape::{
    record::{Direction, Record},
    store::{TapeConfig, TapeWriter},
};

#[test]
fn conditional_graph_at_the_desk_cut() {
    let tmp = std::env::temp_dir().join(format!(
        "governing-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(&tmp, TapeConfig::unbounded()).expect("tape");
    writer
        .append(Record::Frame {
            stream_id: 1,
            origin: "kalshi".to_owned(),
            channel: "rest/markets".to_owned(),
            account: String::new(),
            direction: Direction::In,
            kind: 200,
            payload: include_bytes!("../../reading/tests/fixtures/kalshi_settled_markets.json")
                .to_vec(),
        })
        .expect("record");
    let mut desk = Desk::open_view_only(&tmp).expect("desk");
    desk.catch_up().expect("replay");
    let corpus = Corpus::from_view(desk.view());
    let id = Agreement::of(Scoped::of(b"kalshi market", b"KXETHD-26DEC0822-T1854.99"));
    let book = Rulebook::listing(desk.view(), &id).expect("public claim");
    let scope = book.close(&corpus);
    assert!(
        governing::at(&book, &scope).is_err(),
        "no reference closure in a lone GET"
    );
    let graph = governing::conditional(&book, &scope).expect("cited implication");
    assert_eq!(graph.ports().len(), 1);
    let name = graph
        .ports()
        .into_iter()
        .next()
        .expect("measurement")
        .to_owned();
    for flow in &graph.flows {
        assert!(matches!(flow.key.due, Clock::Event(_)));
        for p in &flow.evidence {
            assert!(!scope
                .bytes_at(p.original())
                .expect("same version")
                .is_empty());
        }
    }
    let at = |x: &str| {
        graph
            .evaluate(&Bindings::from([(
                name.clone(),
                quantity(x).expect("price"),
            )]))
            .expect("projection")
    };
    assert!(at("1413.34").is_empty());
    assert!(at("1854.99").is_empty());
    let above = at("1855");
    assert_eq!(above.len(), 1);
    let (key, amount) = above.first_key_value().expect("affirmative");
    assert!(*amount == Q::one());
    assert_eq!(key.asset.1, b"USD");
    assert!(graph.evaluate(&Bindings::new()).is_err());
    // The actual economic compiler carries the graph through the owned
    // solve without using it as a restriction on the native problem.
    let view = desk.view();
    let input =
        desk::economic::compile_view(view, &corpus, &view.current_utc().expect("timestamp"));
    let snapshot = std::sync::Arc::clone(&input.public_valuation);
    let decision = desk::economic::decide_input_owned(input);
    assert!(std::sync::Arc::ptr_eq(
        &snapshot,
        &decision.public_valuation
    ));
    let k = view::scoped_key(id.id());
    assert!(snapshot.inquiry(&k).is_some());
    assert!(snapshot.filed().get(&k).is_none());
    let bind = |x: &str| Bindings::from([(name.clone(), quantity(x).expect("price"))]);
    let reprice = |x: &str| {
        decision
            .public_valuation
            .reprice(decision.cut, [name.as_str()], &bind(x))
            .expect("projection")
    };
    let at_tie = reprice("1854.99");
    assert!(at_tie.inferred.is_empty());
    assert!(at_tie.exploratory[&k].effects.is_empty());
    let active = reprice("1855");
    assert_eq!(active.exploratory.len(), 1);
    assert!(active.exploratory[&k].effects == above);
    assert!(snapshot
        .reprice(decision.cut + 1, [name.as_str()], &bind("1855"))
        .is_err());
    assert!(snapshot
        .reprice(decision.cut, [name.as_str()], &Bindings::new())
        .is_err());
    // Alter only the derived valuation; neither canonical input nor output
    // bytes, cash support, or admission can depend on it.
    let mut control = decision.clone();
    control.public_valuation = std::sync::Arc::default();
    assert_eq!(control.to_json(), decision.to_json());
    assert_eq!(control.admitted, decision.admitted);
    drop(desk);
    drop(writer);
    std::fs::remove_dir_all(tmp).expect("remove test tape");
}
