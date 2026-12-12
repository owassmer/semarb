//! Controlled interleaving of real keeper debit amounts. Cumulative exposure
//! and principal occupation are different quantities in the same unit.
use exact::{
    decimal::{read, Exponents},
    name::{Asset, Scoped},
    num::Q,
};
use view::{DispatchOutcome, Event, Stamp, View};
fn usd() -> Asset {
    Asset::of(Scoped::of(b"asset", b"USD"))
}
fn q(s: &str) -> Q {
    read(s.as_bytes(), Exponents::None).unwrap()
}
fn apply(v: &mut View, e: Event) {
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
fn word(v: &mut View, limit: &str, origins: &[&str]) {
    apply(
        v,
        Event::WordStated {
            bound_asset: usd(),
            bound_loss: q(limit),
            acting: origins.iter().map(|s| s.to_string()).collect(),
        },
    );
}
fn submit(v: &mut View, o: &str, k: &str, debit: &str, loss: &str) {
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
fn dispatch(v: &mut View, o: &str, k: &str, outcome: DispatchOutcome) {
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
#[test]
fn one_word_across_venues_and_restarts() {
    let mut v = View::new();
    let check =
        |v: &View, g: &str, l: &str| v.check_shared_allocation("kalshi", &usd(), &q(g), &q(l));
    assert!(check(&v, "0", "0").is_err());
    word(&mut v, "50", &["pmus", "kalshi"]);
    submit(&mut v, "pmus", "a", "30", "4");
    dispatch(&mut v, "pmus", "a", DispatchOutcome::WireUncertain);
    submit(&mut v, "kalshi", "a", "5.3924", "5.3924");
    dispatch(&mut v, "kalshi", "a", DispatchOutcome::Accepted);
    // A lost response and a confirmed order in separate accounts both count.
    assert!(check(&v, "14.6076", "0").unwrap().is_zero());
    assert!(check(&v, "14.6077", "0").is_err());
    assert!(check(&v, "0", "40.6076").unwrap().is_zero());
    assert!(check(&v, "0", "40.6077").is_err());
    word(&mut v, "100", &["kalshi"]);
    dispatch(&mut v, "pmus", "a", DispatchOutcome::VenueRejected);
    assert!(check(&v, "14.6077", "0").is_err());
    word(&mut v, "35", &["kalshi"]);
    assert!(check(&v, "0", "0").is_err());
    assert!(v
        .check_shared_allocation("pmus", &usd(), &Q::zero(), &Q::zero())
        .is_err());
}
#[test]
fn refusal_tombstone_and_later_positive_evidence() {
    let mut v = View::new();
    word(&mut v, "50", &["kalshi"]);
    submit(&mut v, "kalshi", "k", "8", "2");
    dispatch(&mut v, "kalshi", "k", DispatchOutcome::PreSendRefused);
    assert!(v.has_client_order_id("kalshi", "acct", "k"));
    assert!(v.open_reserves().is_empty());
    assert!(v
        .check_shared_allocation("kalshi", &usd(), &q("50"), &q("50"))
        .unwrap()
        .is_zero());
    submit(&mut v, "kalshi", "k", "1", "1");
    dispatch(&mut v, "kalshi", "k", DispatchOutcome::Accepted);
    let r = &v.open_reserves()[&("kalshi".into(), "acct".into(), "k".into())];
    assert!(r.original_debit == q("8"));
    assert!(v
        .check_shared_allocation("kalshi", &usd(), &q("1"), &q("1"))
        .is_err());
}
