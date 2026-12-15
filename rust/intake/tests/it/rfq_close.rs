//! A complete walk of a venue's list of open RFQs, whose endpoint declares that a complete walk
//! states the venue's whole set (`states_whole_set`), closes every RFQ received before the walk's
//! first request that no page lists. An RFQ a page lists stays open, and so does one created during
//! the walk. Polymarket US states its RFQs on its private stream and in GET /v1/rfqs, both read
//! through one per-RFQ builder.
use intake::Fold;
use serde_json::{json, Value};
use tape::clock::Stamp;
use tape::record::{Direction, Envelope, Record, Seq};

const ORIGIN: &str = "polymarket-us";
const LIST: &str = "/v1/rfqs?status=RFQ_STATUS_OPEN";

fn frame(cut: u64, stream: u64, origin: &str, channel: &str, direction: Direction, kind: u16, value: Value) -> Envelope {
    Envelope {
        seq: Seq(cut),
        stamp: Stamp {
            wall_ns: 1_797_034_000_000_000_000 + cut,
            monotonic_ns: cut,
        },
        record: Record::Frame {
            stream_id: stream,
            origin: origin.to_owned(),
            channel: channel.to_owned(),
            account: "pmus-member".to_owned(),
            direction,
            kind,
            payload: serde_json::to_vec(&value).expect("JSON"),
        },
    }
}

fn created(cut: u64, id: &str) -> Envelope {
    frame(
        cut,
        4,
        ORIGIN,
        "ws/private",
        Direction::In,
        1,
        json!({"rfqEvent":{"rfqCreated":{"rfq":{"id":id,"symbol":format!("combo-{id}"),"qtyDecimal":"10","status":"RFQ_STATUS_OPEN"}}}}),
    )
}

fn request(cut: u64, page: u64, cursor: Option<&str>) -> Envelope {
    let target = match cursor {
        None => format!("{LIST}&limit=100"),
        Some(cursor) => format!("{LIST}&limit=100&cursor={cursor}"),
    };
    frame(
        cut,
        9,
        "capture",
        "history/request",
        Direction::Out,
        1,
        json!({"schema":1,"origin":ORIGIN,"channel":"rest/rfqs","base_path":LIST,"target":target,
               "cursor":cursor,"cursor_param":"cursor","limit":100,"walk_id":"pmus:9:rfqs:1","page":page}),
    )
}

fn page(cut: u64, ids: &[&str], cursor: &str, last: bool) -> Envelope {
    let rfqs: Vec<Value> = ids
        .iter()
        .map(|id| json!({"id":id,"symbol":format!("combo-{id}"),"qtyDecimal":"10","status":"RFQ_STATUS_OPEN"}))
        .collect();
    let kind = if last { codec::FRAME_KIND_HISTORY_COMPLETE } else { 200 };
    frame(cut, 9, ORIGIN, "rest/rfqs", Direction::In, kind, json!({"rfqs":rfqs,"cursor":cursor}))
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

fn open(fold: &Fold) -> Vec<String> {
    fold.view()
        .open_rfqs()
        .values()
        .filter(|record| record.origin == ORIGIN)
        .map(|record| record.rfq_id.clone())
        .collect()
}

#[test]
fn a_complete_walk_closes_the_older_rfqs_it_omits_and_keeps_the_listed_and_the_newer() {
    let mut fold = fold();
    send(&mut fold, created(1, "rfq_a"));
    send(&mut fold, created(2, "rfq_b"));
    // The walk begins: its first request is the boundary.
    send(&mut fold, request(3, 1, None));
    send(&mut fold, created(4, "rfq_c"));
    send(&mut fold, page(5, &["rfq_a"], "next", false));
    send(&mut fold, request(6, 2, Some("next")));
    assert_eq!(open(&fold), ["rfq_a", "rfq_b", "rfq_c"], "nothing closes before the walk completes");
    send(&mut fold, page(7, &[], "", true));
    // rfq_a was listed, rfq_c came after the first request, rfq_b is older and absent.
    assert_eq!(open(&fold), ["rfq_a", "rfq_c"]);
}

#[test]
fn an_rfq_the_last_page_lists_stays_open() {
    let mut fold = fold();
    send(&mut fold, created(1, "rfq_a"));
    send(&mut fold, created(2, "rfq_b"));
    send(&mut fold, request(3, 1, None));
    send(&mut fold, page(4, &["rfq_b"], "", true));
    assert_eq!(open(&fold), ["rfq_b"]);
}

#[test]
fn a_completion_without_its_first_request_closes_nothing() {
    // The fold began after the walk's first request: where the set begins is unknown here, so
    // nothing is closed on it.
    let mut fold = fold();
    send(&mut fold, created(1, "rfq_a"));
    send(&mut fold, page(2, &[], "", true));
    assert_eq!(open(&fold), ["rfq_a"]);
}

#[test]
fn a_recorded_combo_and_its_withdrawal_are_visible_to_custody_without_books() {
    let recorded: Value = serde_json::from_slice(include_bytes!(
        "../../../../rows/evidence/fixtures/polymarket-us/rfq_created.json"
    )).expect("recorded RFQ");
    let mut custody = Fold::declared_custody().expect("custody declarations");
    custody.load_default_venue_terms().expect("terms");
    let mut full = fold();
    for desk in [&mut full, &mut custody] {
        send(desk, frame(1, 4, ORIGIN, "ws/private", Direction::In, 1, recorded["payload"].clone()));
        let solicitation = &desk.view().open_rfqs()
            [&(ORIGIN.to_owned(), "c3328b96-0ccc-4a54-b47b-1ca7dc427891".to_owned())];
        assert_eq!(solicitation.details.legs.len(), 13);
        assert!(solicitation.details.target_cost == Some(exact::num::Q::from_u64(10)));
        let issued = (solicitation.cut, solicitation.stamp);
        let inputs = desk.view().bind_custody(
            ORIGIN, "pmus-member", std::slice::from_ref(&solicitation.listing), Some(&solicitation.rfq_id),
        );
        let active = view::state::CustodyBinding::subscribe(std::iter::once(&inputs));
        send(desk, frame(2, 4, ORIGIN, "ws/private", Direction::In, 1, recorded["payload"].clone()));
        let repeated = &desk.view().open_rfqs()
            [&(ORIGIN.to_owned(), "c3328b96-0ccc-4a54-b47b-1ca7dc427891".to_owned())];
        assert_eq!((repeated.cut, repeated.stamp), issued);
        assert_eq!(repeated.last_seen_cut, 2);
        send(desk, request(3, 1, None));
        assert!(active.current());
        send(desk, page(4, &[], "", true));
        assert!(open(desk).is_empty());
        assert!(!active.current());
        assert!(!view::state::CustodyBinding::subscribe(std::iter::once(&inputs)).current());
    }
}


#[test]
fn recorded_quote_terms_survive_public_close_until_the_private_order_is_identified() {
    use codec::order_wire::{decode_order_wire, encode_rfq_quote, OrderQtyWire};
    use exact::decimal::{read, Exponents};
    use exact::schema::Side;
    use view::RfqAction;
    let decimal = |s: &str| read(s.as_bytes(), Exponents::None).expect("decimal");
    let fixture: Value = serde_json::from_slice(include_bytes!(
        "../../../../rows/evidence/fixtures/polymarket-us/rfq_created.json"
    )).expect("recorded open");
    let created = &fixture["payload"]["rfqEvent"]["rfqCreated"]["rfq"];
    let id = created["id"].as_str().expect("native id");
    let quote = "ticket-2";
    let mut custody = Fold::declared_custody().expect("declared");
    custody.load_default_venue_terms().expect("terms");
    let mut full = fold();
    for desk in [&mut full, &mut custody] {
        let feed = |seq, event| frame(seq, 4, ORIGIN, "ws/private", Direction::In, 1, event);
        send(desk, feed(1, fixture["payload"].clone()));
        let invitation = &desk.view().open_rfqs()[&(ORIGIN.into(), id.into())];
        assert!(invitation.details.tick_size == Some(decimal("0.0001")));
        let at = desk.view().current_utc().expect("clock");
        let cfg = desk.view().order_endpoint_config(ORIGIN, &at).expect("endpoint");
        let (method, path, body) = encode_rfq_quote(
            cfg, id, (&decimal("0.585"), &decimal("0.385")), false, false, None, None
        ).expect("encode");
        assert_eq!((method.as_str(), path.as_str()), ("POST", "/v1/rfqs/quotes"));
        assert_eq!(body, json!({"rfqId":id,"buyPrice":"0.615","sellPrice":"0.585","restRemainder":false}));
        let wire = decode_order_wire(ORIGIN, &body, desk.folded()).expect("decode quote");
        let OrderQtyWire::RfqQuote { yes_bid, no_bid, .. } = wire.qty else { panic!("bilateral") };
        assert!(yes_bid == decimal("0.585") && no_bid == decimal("0.385"));
        for field in ["buyPrice", "sellPrice"] {
            let mut off_grid = body.clone();
            off_grid[field] = json!("0.60001");
            assert!(matches!(
                decode_order_wire(ORIGIN, &off_grid, desk.folded()),
                Err("off_grid_quote_bid")
            ));
        }
        let mut extra = body.clone();
        extra["quantity"] = json!("100");
        assert!(decode_order_wire(ORIGIN, &extra, desk.folded()).is_err());
        send(desk, feed(2, json!({"rfqEvent":{"rfqClosed":{"rfq":created}}})));
        assert!(open(desk).is_empty());
        assert!(decode_order_wire(ORIGIN, &body, desk.folded()).is_err());

        let mut ticket = json!({
            "rfqId":id, "id":quote, "symbol":created["symbol"],
            "acceptedSide":"SIDE_BUY", "buyPrice":"0.615","sellPrice":"0.585",
            "buyQtyDecimal":"16.26", "sellQtyDecimal":"17.09",
            "confirmationDeadline":"2026-12-07T02:01:59.116861072Z"
        });
        let event = |name: &str, ticket: &Value| json!({"rfqEvent":{(name):{"quote":ticket}}});
        send(desk, feed(3, event("quoteAccepted", &ticket)));
        let accepted = desk.view().quote(ORIGIN, id, quote).expect("acceptance after public close");
        assert_eq!(accepted.action, RfqAction::QuoteAccepted);
        assert!(accepted.side == Some(Side::Sell));
        assert!(accepted.details.confirmation_deadline.is_some());
        assert!(accepted.details.no_bid == Some(decimal("0.385")));
        assert!(accepted.details.no_qty == Some(decimal("16.26")));
        assert!(accepted.details.yes_qty == Some(decimal("17.09")));
        assert!(desk.view().quote(ORIGIN, quote, id).is_none());
        ticket["executionDeadline"] = json!("2026-12-07T02:02:00.116861072Z");
        send(desk, feed(4, event("quoteConfirmed", &ticket)));
        send(desk, feed(5, event("quoteAccepted", &ticket)));
        let confirmed = desk.view().quote(ORIGIN, id, quote).expect("confirmation");
        assert_eq!(confirmed.action, RfqAction::QuoteConfirmed);
        assert!(confirmed.details.execution_deadline.is_some());
        ticket["creatorOrderId"] = json!("maker");
        ticket["rfqCreatorOrderId"] = json!("requester");
        send(desk, feed(6, event("quoteExecuted", &ticket)));
        send(desk, feed(7, event("quoteDeleted", &ticket)));
        let executed = desk.view().quote(ORIGIN, id, quote).expect("paired submission");
        assert_eq!(executed.action, RfqAction::QuoteExecuted);
        assert_eq!(executed.details.order_id.as_deref(), Some("maker"));
        assert_eq!(executed.details.requester_order_id.as_deref(), Some("requester"));
        assert!(open(desk).is_empty());
    }
}
