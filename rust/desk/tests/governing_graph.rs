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
    drop(desk);
    drop(writer);
    std::fs::remove_dir_all(tmp).expect("remove test tape");
}
