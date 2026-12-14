//! Coinbase US CFTC (`CDE`) futures end-to-end order custody verification on the recorded
//! `tape-20261214T0615Z-coinbase` account extract (ACCEPTANCE B1/B2/C3).
//!
//! Coinbase holds futures buying power (`$104.99`) on `<account>:fcm`, linked to the HTTP
//! credential's primary account (`<account>`) by a declared `AccountFact::Recourse` edge.
//! This control verifies that:
//! - `wire_request` + `admit` route a `BuyLong` `SHP-20DEC30-CDE` (`contract_size = 10000`,
//!   notional `$33.00`) order cleanly against `<account>:fcm` via the declared `Recourse` link,
//!   without leaking an `"account"` key into Coinbase's HTTP POST JSON body;
//! - an oversized `CDE` buy exceeding `$104.99` is refused (`insufficient_buying_power`);
//! - a short `CDE` future (`SellLong`) is refused (`unbounded_short_derivative`);
//! - an unlinked foreign account is refused (`account_mismatch`);
//! - sending the same order against the spot account (`$0.16` USD) is refused
//!   (`insufficient_buying_power`).
use std::collections::BTreeMap;

use capture::orders::{admit, wire_request, Local};
use exact::decimal::{read as read_decimal, Exponents};
use exact::name::{Agreement, Quantity, Scoped};
use exact::num::{PosMag, Sign, Q};
use exact::schema::{BookExtent, BookLevel, Param, ParamValue};
use intake::Fold;
use tape::record::{decode_body, Envelope};
use view::{Act, Event, OrderIntent, OrderRequest, Stamp};

const RECORDS: &str = "tape-20261214T0615Z-coinbase/records.bin";
const CDE_PRODUCT: &str = "SHP-20DEC30-CDE";

fn q(numer: u64, denom: u64) -> Q {
    Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("nonzero"))
}

fn dec(s: &str) -> Q {
    read_decimal(s.as_bytes(), Exponents::None).expect("exact decimal")
}

fn records() -> Vec<Envelope> {
    let bytes = evidence::read(RECORDS);
    let mut envelopes = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        let length = bytes.get(at..at + 4).expect("a record length");
        let length = u32::from_le_bytes(<[u8; 4]>::try_from(length).expect("four bytes"));
        let length = usize::try_from(length).expect("a length fits usize");
        let body = bytes.get(at + 4..at + 4 + length).expect("a whole record body");
        envelopes.push(decode_body(body).expect("a record the tape wrote"));
        at += 4 + length;
    }
    envelopes
}

#[test]
fn coinbase_cde_future_routes_through_recourse_subaccount_and_enforces_bounds() {
    let records = records();
    let last_wall = records.last().expect("at least one record").stamp.wall_ns;
    let last_mono = records.last().expect("at least one record").stamp.monotonic_ns;
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms()
        .expect("published declarations and their documents");
    for envelope in &records {
        let _ = fold.take(envelope);
    }

    // Identify the real spot credential account and its recourse-linked FCM futures account.
    let (spot_account, fcm_account) = {
        let view = fold.view();
        let spot = view
            .accounts()
            .values()
            .find(|ledger| {
                ledger.origin == "coinbase"
                    && ledger.attested_total_cash == Some(q(104_827_161, 1_000_000))
            })
            .expect("the recorded Coinbase spot USDC ledger")
            .account
            .clone();
        let fcm = view
            .accounts()
            .values()
            .find(|ledger| ledger.origin == "coinbase" && ledger.account != spot)
            .expect("the recorded Coinbase FCM futures ledger")
            .account
            .clone();
        assert!(
            view.has_recourse_link("coinbase", &spot, &fcm),
            "FCM account must be linked to spot account by AccountFact::Recourse"
        );
        assert!(
            !view.has_recourse_link("coinbase", &spot, "unlinked-account"),
            "an unrelated account must not have a recourse link"
        );
        (spot, fcm)
    };

    let cde_listing = fold
        .view()
        .resolved_listing_by_code("coinbase", CDE_PRODUCT)
        .expect("SHP-20DEC30-CDE declared on the recorded tape")
        .agreement;

    // Seed FCM account fee tier terms (`taker_fee_rate = 0.0005`, `maker_fee_rate = 0.0002`, as
    // returned by GET /api/v3/brokerage/transaction_summary?product_type=FUTURE&product_venue=FCM)
    // and an authoritative full L2 book on `SHP-20DEC30-CDE`.
    let next_cut = fold.view().cut_u64() + 1;
    let stamp = Stamp {
        wall_ns: last_wall,
        monotonic_ns: last_mono,
    };
    fold.folded_mut().apply(
        next_cut,
        stamp,
        &Event::AccountTerms {
            replace_scope: true,
            origin: "coinbase".to_owned(),
            account: fcm_account.clone(),
            scope: Agreement::of(Scoped::of(b"account", b"terms")),
            params: vec![
                Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"taker_fee_rate")),
                    value: ParamValue::Scalar {
                        value: dec("0.0005"),
                    },
                },
                Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"maker_fee_rate")),
                    value: ParamValue::Scalar {
                        value: dec("0.0002"),
                    },
                },
            ],
        },
    );
    fold.folded_mut().apply(
        next_cut + 1,
        stamp,
        &Event::BookSnapshot {
            stream_id: 77,
            origin: "coinbase".to_owned(),
            listing: cde_listing.clone(),
            extent: BookExtent::Full,
            bids: vec![BookLevel {
                price: dec("0.0032"),
                qty: dec("50"),
            }],
            asks: vec![BookLevel {
                price: dec("0.0033"),
                qty: dec("50"),
            }],
            sequence: Some(1),
        },
    );

    let folded = fold.folded();
    let local = Local {
        wall_ns: last_wall,
        monotonic_ns: last_mono,
        host: None,
        credential_account: spot_account.clone(),
        credentialed: true,
        sessions: BTreeMap::new(),
    };
    let deadline = last_mono + 60_000_000_000;

    let make_req = |id: &str, account: Option<String>, intent: OrderIntent, qty: &str| OrderRequest {
        client_order_id: id.to_owned(),
        origin: "coinbase".to_owned(),
        account,
        act: Act::Enter {
            listing: cde_listing.clone(),
            intent,
            quantity: dec(qty),
            limit: dec("0.0033"),
            immediate: false,
            post_only: false,
        },
        deadline_monotonic_ns: deadline,
        decision: None,
        guards: Vec::new(),
    };

    // Positive: 1 contract of SHP-20DEC30-CDE (`contract_size = 10000`, notional $33.00 + fee)
    // routes to `<spot>:fcm` via declared Recourse, keeps Coinbase HTTP body clean, and admits
    // against `$104.99` `futures_buying_power`.
    let req_ok = make_req("cde-buy-1", Some(fcm_account.clone()), OrderIntent::BuyLong, "1");
    let wire_ok = wire_request(folded, &req_ok, &local).expect("wire_request builds CDE order");
    assert_eq!(wire_ok["account"].as_str(), Some(fcm_account.as_str()));
    assert!(
        wire_ok["body"].get("account").is_none(),
        "Coinbase HTTP POST body must not contain an account key"
    );
    assert_eq!(wire_ok["body"]["product_id"].as_str(), Some(CDE_PRODUCT));
    assert_eq!(wire_ok["body"]["side"].as_str(), Some("BUY"));
    let admitted = admit(folded, &wire_ok, &local).expect("CDE BuyLong admitted on FCM pool");
    assert_eq!(admitted.account, fcm_account);
    // 1 * 10000 * 0.0033 = 33.00 plus 5 bps taker fee ($0.0165) = $33.0165.
    assert!(
        admitted.effective_debit == dec("33.0165"),
        "unexpected CDE debit: {}",
        admitted.worst_debit
    );

    // Adversarial 1: 4 contracts ($132.066 > $104.99 futures_buying_power) -> insufficient_buying_power.
    let req_big = make_req("cde-buy-4", Some(fcm_account.clone()), OrderIntent::BuyLong, "4");
    let wire_big = wire_request(folded, &req_big, &local).expect("wire_request builds 4-lot");
    let Err(big_refusal) = admit(folded, &wire_big, &local) else {
        panic!("4-lot CDE buy exceeding $104.99 must be refused");
    };
    assert_eq!(big_refusal.reason, "insufficient_buying_power");

    // Adversarial 2: short CDE future (SellLong) -> unbounded_short_derivative.
    let req_short = make_req("cde-sell-1", Some(fcm_account), OrderIntent::SellLong, "1");
    let Err(short_refusal) = wire_request(folded, &req_short, &local) else {
        panic!("unbounded short CDE future must be refused");
    };
    assert_eq!(short_refusal.reason, "unbounded_short_derivative");

    // Adversarial 3: unrelated foreign account -> account_mismatch.
    let req_foreign = make_req(
        "cde-foreign",
        Some("unlinked-account".to_owned()),
        OrderIntent::BuyLong,
        "1",
    );
    let Err(foreign_refusal) = wire_request(folded, &req_foreign, &local) else {
        panic!("unlinked account must be refused");
    };
    assert_eq!(foreign_refusal.reason, "account_mismatch");

    // Adversarial 4: sending against the spot account ($0.16 USD) -> insufficient_buying_power.
    let req_spot = make_req("cde-spot", None, OrderIntent::BuyLong, "1");
    let wire_spot = wire_request(folded, &req_spot, &local).expect("wire_request builds on spot");
    let Err(spot_refusal) = admit(folded, &wire_spot, &local) else {
        panic!("spot $0.16 USD must not fund $33 CDE order");
    };
    assert_eq!(spot_refusal.reason, "insufficient_buying_power");
}
