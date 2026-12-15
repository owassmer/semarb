//! A complete walk of a venue's open listings, whose endpoint declares that a complete walk states
//! the venue's whole set there (`states_whole_set: "open listing"`), states each listing a page
//! lists as a member of that endpoint's set (`View::open_sets`). Its last page closes every member
//! last stated before the walk's first request that it omits, as a lifecycle of its own, so a
//! listing that leaves the venue's open set is stated even when the venue never says it ended. A
//! walk whose last page never comes closes nothing, and an endpoint's walk closes only its own
//! members. A listing closed by its absence that a later page of the endpoint lists again is
//! stated open once more, unless its venue stated its life since. On Polymarket US's live events
//! reply: one BTC price range event, every bucket nested.
use std::collections::BTreeSet;
use std::path::PathBuf;

use exact::name::{Agreement, Scoped};
use intake::Fold;
use serde_json::{json, Value};
use tape::clock::Stamp as TapeStamp;
use tape::record::{Direction, Envelope, Record, Seq};
use view::{Folded, LifecycleKind, Op, Stamp};

const ORIGIN: &str = "polymarket-us";
const CHANNEL: &str = "rest/events_open";
const PATH: &str = "/v1/events?active=true&closed=false";

fn frame(cut: u64, origin: &str, channel: &str, direction: Direction, kind: u16, payload: Vec<u8>) -> Envelope {
    Envelope {
        seq: Seq(cut),
        stamp: TapeStamp {
            wall_ns: 1_797_034_000_000_000_000 + cut,
            monotonic_ns: cut,
        },
        record: Record::Frame {
            stream_id: 9,
            origin: origin.to_owned(),
            channel: channel.to_owned(),
            account: String::new(),
            direction,
            kind,
            payload,
        },
    }
}

/// Capture's record of a request of the walk, page `page` at offset `offset`.
fn request(cut: u64, page: u64, offset: u64) -> Envelope {
    let request = json!({"schema":1,"origin":ORIGIN,"channel":CHANNEL,"base_path":PATH,
        "target":format!("{PATH}&limit=100&offset={offset}"),"cursor":null,"limit":100,
        "walk_id":format!("pmus:9:events_open:{cut}"),"page":page});
    frame(cut, "capture", "history/request", Direction::Out, 1, serde_json::to_vec(&request).expect("JSON"))
}

/// A page of the walk; the last one carries the walk's completion.
fn page(cut: u64, payload: &Value, last: bool) -> Envelope {
    let kind = if last { codec::FRAME_KIND_HISTORY_COMPLETE } else { 200 };
    frame(cut, ORIGIN, CHANNEL, Direction::In, kind, serde_json::to_vec(payload).expect("JSON"))
}

/// The live reply's payload.
fn reply() -> Value {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures/polymarket-us/catalog/rest_events_price_range.json");
    let fixture: Value = serde_json::from_slice(&std::fs::read(path).expect("the PMUS events fixture")).expect("JSON");
    fixture["payload"].clone()
}

/// The reply with its event's first market left out, and that market's slug.
fn without_first_market(payload: &Value) -> (String, Value) {
    let mut shorter = payload.clone();
    let markets = shorter["events"][0]["markets"].as_array_mut().expect("the event's markets");
    let first = markets.remove(0);
    (first["slug"].as_str().expect("a market's slug").to_owned(), shorter)
}

fn market(slug: &str) -> Agreement {
    Agreement::of(Scoped::of(b"polymarket-us market", slug.as_bytes()))
}

fn fold() -> Fold {
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms().expect("venue terms");
    fold
}

fn send(fold: &mut Fold, env: Envelope) {
    let seq = env.seq.0;
    let out = fold.take(&env);
    assert!(out.decode_error.is_none(), "receipt {seq} refused: {:?}", out.decode_error.map(|e| e.detail));
}

fn endpoint() -> (String, String, String) {
    (ORIGIN.to_owned(), CHANNEL.to_owned(), PATH.to_owned())
}

/// The endpoint's members, by code.
fn members(fold: &Fold) -> BTreeSet<Vec<u8>> {
    fold.view()
        .open_sets()
        .get(&endpoint())
        .into_iter()
        .flat_map(|set| set.members.values())
        .map(|(listing, _)| listing.id().code().to_vec())
        .collect()
}

fn closed(fold: &Fold, slug: &str) -> bool {
    fold.view()
        .lifecycle(ORIGIN, &market(slug))
        .is_some_and(|record| record.kind == LifecycleKind::Closed)
}

#[test]
fn a_complete_walk_closes_the_listings_it_omits_and_a_walk_without_its_last_page_closes_nothing() {
    let payload = reply();
    let slugs: Vec<String> = payload["events"][0]["markets"]
        .as_array()
        .expect("the event's markets")
        .iter()
        .map(|market| market["slug"].as_str().expect("a market's slug").to_owned())
        .collect();
    assert!(slugs.len() > 2, "the reply nests its buckets");
    let mut fold = fold();

    // A complete walk lists every market: each is a member, and the set is complete.
    send(&mut fold, request(1, 1, 0));
    send(&mut fold, page(2, &payload, true));
    let all = members(&fold);
    assert!(slugs.iter().all(|slug| all.contains(slug.as_bytes())), "every listed market is a member");
    let completed = fold.view().open_sets().get(&endpoint()).and_then(|set| set.completed);
    assert_eq!(completed, Some((1, 2)), "the walk completes its endpoint's set from its first request");
    assert!(slugs.iter().all(|slug| !closed(&fold, slug)), "a walk that lists a market closes nothing of it");

    // The next complete walk omits one: that one, and only it, has left the open set.
    let (dropped, shorter) = without_first_market(&payload);
    send(&mut fold, request(3, 1, 0));
    send(&mut fold, page(4, &shorter, true));
    assert!(closed(&fold, &dropped), "the omitted market is stated closed");
    assert!(slugs.iter().filter(|slug| **slug != dropped).all(|slug| !closed(&fold, slug)), "no listed market is closed");
    assert!(!members(&fold).contains(dropped.as_bytes()), "the omitted market leaves the set");

    // A walk whose last page never comes: what its first page omits stays open.
    let (kept, shortest) = without_first_market(&shorter);
    send(&mut fold, request(5, 1, 0));
    send(&mut fold, page(6, &shortest, false));
    send(&mut fold, request(7, 2, 100));
    assert!(!closed(&fold, &kept), "a walk without its last page closes nothing");
    assert!(members(&fold).contains(kept.as_bytes()), "and leaves its members in the set");

    // A complete walk that lists the closed market again. An offset walk misses a listing when
    // one ahead of it leaves the list mid-walk, so a close by absence stands only until the
    // endpoint lists the listing again, which states it open once more.
    send(&mut fold, request(8, 1, 0));
    send(&mut fold, page(9, &payload, true));
    let life = fold.view().lifecycle(ORIGIN, &market(&dropped)).map(|record| record.kind);
    assert_eq!(life, Some(LifecycleKind::Activated), "the relisted market is stated open again");
    assert!(members(&fold).contains(dropped.as_bytes()), "and is a member of the set again");
    assert!(slugs.iter().all(|slug| !closed(&fold, slug)), "a walk that lists every market leaves none closed");
}

#[test]
fn an_endpoint_s_complete_walk_closes_only_its_own_members() {
    // Two endpoints on one channel, as Coinbase's spot and futures products are: completing one
    // leaves the other's members as they were.
    let mut folded = Folded::custody();
    let at = |cut: u64| Stamp { wall_ns: cut, monotonic_ns: cut };
    let listing = |code: &str| Agreement::of(Scoped::of(b"coinbase product", code.as_bytes()));
    let stated = |path: &str, codes: &[&str], completes: Option<u64>| Op::OpenSet {
        origin: "coinbase".to_owned(),
        channel: "rest/products".to_owned(),
        path: path.to_owned(),
        stated: codes
            .iter()
            .map(|code| Agreement::of(Scoped::of(b"coinbase product", code.as_bytes())))
            .collect(),
        completes,
    };
    folded.apply_op(1, at(1), &stated("/spot", &["BTC-USD", "ETH-USD"], None));
    folded.apply_op(2, at(2), &stated("/future", &["BIT-26DEC26"], None));
    let spot = ("coinbase".to_owned(), "rest/products".to_owned(), "/spot".to_owned());
    let future = ("coinbase".to_owned(), "rest/products".to_owned(), "/future".to_owned());
    let omitted = folded.view.open_set_omitted(&spot, 3, &[listing("BTC-USD")]);
    assert!(omitted == vec![listing("ETH-USD")], "spot's walk omits only spot's ETH-USD");
    folded.apply_op(5, at(5), &stated("/spot", &["BTC-USD"], Some(3)));
    let codes = |key: &(String, String, String)| -> BTreeSet<Vec<u8>> {
        folded.view.open_sets().get(key).into_iter().flat_map(|set| set.members.values()).map(|(l, _)| l.id().code().to_vec()).collect()
    };
    assert!(codes(&spot) == BTreeSet::from([b"BTC-USD".to_vec()]), "spot keeps what its walk listed");
    assert!(codes(&future) == BTreeSet::from([b"BIT-26DEC26".to_vec()]), "futures' members are untouched");
    assert!(folded.view.open_sets().get(&spot).is_some_and(|set| set.completed == Some((3, 5))));
    assert!(folded.view.open_sets().get(&future).is_some_and(|set| set.completed.is_none()));

    // The completion holds ETH-USD as closed by its absence. No lifecycle here states that close,
    // so listing ETH-USD again reopens nothing: only a close by absence that still stands is.
    assert!(
        folded
            .view
            .open_sets()
            .get(&spot)
            .is_some_and(|set| set.closed.values().any(|(closed, at)| *closed == listing("ETH-USD") && *at == 5)),
        "the completion holds ETH-USD as closed by its absence"
    );
    assert!(
        folded.view.open_set_relisted(&spot, &[listing("ETH-USD")]).is_empty(),
        "a listing whose standing life is not that close is not reopened"
    );
    folded.apply_op(6, at(6), &stated("/spot", &["ETH-USD"], None));
    assert!(
        folded.view.open_sets().get(&spot).is_some_and(|set| set.closed.is_empty()),
        "listed again, it is no longer held closed"
    );
}

#[test]
fn an_activation_during_the_walk_outlives_that_walk_only() {
    let payload = reply();
    let (slug, shorter) = without_first_market(&payload);
    let listing = market(&slug);
    let mut fold = fold();
    send(&mut fold, request(1, 1, 0));
    send(&mut fold, page(2, &payload, true));
    send(&mut fold, request(3, 1, 0));

    // Interleave the venue's own recorded OPEN frame, addressing it to this
    // member of the recorded REST page to exercise both streams on one listing.
    let mut book: Value = serde_json::from_str(include_str!(
        "../../../../rows/evidence/fixtures/polymarket-us/book_open_no_settlement.json"
    )).expect("recorded market snapshot");
    book["payload"]["marketData"]["marketSlug"] = json!(slug);
    let body = serde_json::to_vec(&book["payload"]).unwrap();
    send(&mut fold, frame(4, ORIGIN, "ws/markets", Direction::In, 1, body));
    let activation = fold.view().lifecycle(ORIGIN, &listing).expect("open frame");
    assert_eq!((activation.kind, activation.cut), (LifecycleKind::Activated, 4));
    send(&mut fold, page(5, &shorter, true));
    assert!(members(&fold).contains(slug.as_bytes()));
    assert_eq!(fold.view().lifecycle(ORIGIN, &listing).unwrap().cut, 4);

    send(&mut fold, request(6, 1, 0));
    send(&mut fold, page(7, &shorter, true));
    assert!(closed(&fold, &slug));
    assert!(!members(&fold).contains(slug.as_bytes()));
}
