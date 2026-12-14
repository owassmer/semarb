//! Controlled interleaving of real keeper debit amounts. A reserve holds cash in
//! its own pool, and a word names acting origins without touching any reserve.
use exact::{
    decimal::{read, Exponents},
    name::{Asset, Scoped},
    num::Q,
};
use view::{DispatchOutcome, Event, Folded, Stamp};
fn usd() -> Asset {
    Asset::of(Scoped::of(b"asset", b"USD"))
}
fn q(s: &str) -> Q {
    read(s.as_bytes(), Exponents::None).unwrap()
}
fn apply(v: &mut Folded, e: Event) {
    let at = v.cut_u64();
    v.apply(
        at,
        Stamp {
            wall_ns: at + 1,
            monotonic_ns: at + 1,
        },
        &e,
    );
}
fn word(v: &mut Folded, origins: &[&str]) {
    apply(
        v,
        Event::WordStated {
            acting: origins.iter().map(|s| s.to_string()).collect(),
        },
    );
}
fn submit(v: &mut Folded, o: &str, k: &str, debit: &str, loss: &str) {
    apply(
        v,
        Event::OrderSubmitted {
            client_order_id: k.into(),
            origin: o.into(),
            account: "acct".into(),
            asset: usd(),
            worst_debit: q(debit),
            worst_loss: q(loss),
            order_intent: None,
            listing: None,
            body_sha256: None,
            body_bytes: 0,
            governing_term_sources: vec![],
        },
    );
}
fn dispatch(v: &mut Folded, o: &str, k: &str, outcome: DispatchOutcome) {
    apply(
        v,
        Event::OrderDispatched {
            client_order_id: k.into(),
            origin: o.into(),
            account: "acct".into(),
            outcome,
        },
    );
}
fn key(o: &str, k: &str) -> (String, String, String) {
    (o.into(), "acct".into(), k.into())
}
#[test]
fn reserves_belong_to_their_pools_and_no_word_moves_them() {
    let mut v = view::Folded::default();
    word(&mut v, &["pmus", "kalshi"]);
    submit(&mut v, "pmus", "a", "30", "4");
    dispatch(&mut v, "pmus", "a", DispatchOutcome::WireUncertain);
    submit(&mut v, "kalshi", "a", "5.3924", "5.3924");
    dispatch(&mut v, "kalshi", "a", DispatchOutcome::Accepted);
    // A lost response and a confirmed order each hold their own pool's cash.
    assert!(v.open_reserves()[&key("pmus", "a")].worst_debit == q("30"));
    assert!(v.open_reserves()[&key("kalshi", "a")].worst_debit == q("5.3924"));
    // A later word names the acting origins. It neither releases nor adds a reserve.
    word(&mut v, &["kalshi"]);
    assert_eq!(v.word().unwrap().acting, vec!["kalshi".to_string()]);
    assert_eq!(v.open_reserves().len(), 2);
    // A rejection replayed after an uncertain write does not clear it.
    dispatch(&mut v, "pmus", "a", DispatchOutcome::VenueRejected);
    assert!(v.open_reserves()[&key("pmus", "a")].worst_debit == q("30"));
    word(&mut v, &["pmus", "kalshi"]);
    assert_eq!(v.word().unwrap().acting.len(), 2);
    assert_eq!(v.word().unwrap().started_cut, 0);
    assert_eq!(v.open_reserves().len(), 2);
}
#[test]
fn refusal_tombstone_and_later_positive_evidence() {
    let mut v = view::Folded::default();
    word(&mut v, &["kalshi"]);
    submit(&mut v, "kalshi", "k", "8", "2");
    dispatch(&mut v, "kalshi", "k", DispatchOutcome::PreSendRefused);
    assert!(v.has_client_order_id("kalshi", "acct", "k"));
    assert!(v.open_reserves().is_empty());
    submit(&mut v, "kalshi", "k", "1", "1");
    dispatch(&mut v, "kalshi", "k", DispatchOutcome::Accepted);
    let r = &v.open_reserves()[&key("kalshi", "k")];
    assert!(r.original_debit == q("8"));
}
