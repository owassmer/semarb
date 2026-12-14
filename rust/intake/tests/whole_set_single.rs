//! One reply of a single-document endpoint that states a whole set (PMUS's GET /v2/orders/open,
//! the venue's open orders, no cursor) is a complete walk of it: capture records its request as a
//! walk's first, with no cursor parameter or page size because there is none, and the fold takes
//! that request. A walk that follows a cursor still states both, and one that leaves them out is
//! refused.
use intake::Fold;
use serde_json::{json, Value};
use tape::clock::Stamp;
use tape::record::{Direction, Envelope, Record, Seq};

fn frame(cut: u64, value: Value) -> Envelope {
    Envelope {
        seq: Seq(cut),
        stamp: Stamp {
            wall_ns: 1_797_034_000_000_000_000 + cut,
            monotonic_ns: cut,
        },
        record: Record::Frame {
            stream_id: 9,
            origin: "capture".to_owned(),
            channel: "history/request".to_owned(),
            account: "member".to_owned(),
            direction: Direction::Out,
            kind: 1,
            payload: serde_json::to_vec(&value).expect("JSON"),
        },
    }
}

fn fold() -> Fold {
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms().expect("venue terms");
    fold
}

#[test]
fn a_single_reply_that_states_a_whole_set_opens_it_without_a_cursor() {
    let mut fold = fold();
    let request = frame(
        1,
        json!({"schema":1,"origin":"polymarket-us","channel":"rest/orders","base_path":"/v2/orders/open",
               "target":"/v2/orders/open","cursor":null,"walk_id":"pmus:9:3:1","page":1}),
    );
    let out = fold.take(&request);
    assert!(out.decode_error.is_none(), "{:?}", out.decode_error.map(|e| e.detail));
}

#[test]
fn a_cursor_walk_of_a_posting_stream_still_states_its_cursor_and_page_size() {
    let mut fold = fold();
    let request = frame(
        1,
        json!({"schema":1,"origin":"kalshi","channel":"rest/fills","base_path":"/trade-api/v2/portfolio/fills",
               "target":"/trade-api/v2/portfolio/fills?limit=200","cursor":null,"walk_id":"kalshi:9:14:1","page":1}),
    );
    let out = fold.take(&request);
    assert!(out.decode_error.is_some(), "a cursor walk's request without its cursor parameter was taken");
}
