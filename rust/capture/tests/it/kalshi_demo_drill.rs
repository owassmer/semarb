//! Kalshi V2 live-order protocol conformance & demo-exchange drill through our own Rust stack:
//! 1. Offline deterministic replay of the reviewer's 20 real Kalshi demo exchanges
//!    (`20261210-kalshi-demo-order-drill/exchanges.jsonl` in the private evidence store, read
//!    through `evidence`), proving
//!    exact decoding, pre-send refusal of legacy `410` v1 endpoints and unfunded shards, V2
//!    recorded create/cancel transport, exact fee equality (`$0.002100`), and exact
//!    `$0.000000` balance tie-out (`$100.0000 -> $99.9679`).
//!    A successful cancellation closes the reported remaining quantity, but these captures do
//!    not establish complete amendment/execution lineage or a complete posting closure. Cash
//!    and liquidity reservations stay held; this is not a completed C3 release-lifecycle drill.
//! 2. `#[ignore]` live Kalshi demo exchange drill (`external-api.demo.kalshi.co`) executing real
//!    V2 orders & cancels through `capture::run` (our own custodian, `--word` bound, `F_FULLFSYNC`
//!    WAL, `wire` RSA-PSS signer, `Submitter` Unix socket, `codec::kalshi`, `intake::Fold`, `View`,
//!    `exact::funding`, and `exact::fees`).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::AtomicBool;
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use capture::orders::recompute_wire_order_bounds_at;
use capture::{run, CaptureConfig, StopSignal};
use codec::num::parse_rfc3339;
use exact::decimal::{read as read_decimal, Exponents};
use exact::fees::{eval_accumulator_order_fees, FillTerm};
use exact::instant::UtcInstant;
use exact::name::{Asset, Scoped};
use exact::num::{Cmp, Mag, PosMag, Sign, Q};
use exact::opt::Opt;
use intake::Fold;
use serde_json::{json, Value};
use tape::clock;
use tape::record::{Direction, Record};
use tape::store::{TapeConfig, TapeReader, TapeWriter};
use tape::submission::{Submitter, SOCKET_NAME};
use view::{DispatchOutcome, EndpointDecision, Event, Stamp, View};
use wire::credentials::Credentials;
use wire::http1::HttpConnection;
use wire::tls::TrustStore;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn parse_q(s: &str) -> Q {
    read_decimal(s.as_bytes(), Exponents::None).expect("valid decimal Q")
}

fn utc(s: &str) -> UtcInstant {
    parse_rfc3339("kalshi-demo", s).expect("valid RFC3339")
}

fn usd() -> Asset {
    Asset::of(Scoped::of(b"asset", b"USD"))
}

fn format_mag(m: &Mag) -> String {
    if m.is_zero() {
        return "0".to_owned();
    }
    let ten = PosMag::from_u64(10).expect("10 != 0");
    let mut digits = Vec::new();
    let mut cur = m.clone();
    while !cur.is_zero() {
        let dr = cur.div_rem(&ten);
        let d = match dr.rem {
            Mag::Small { value } => u8::try_from(value).expect("digit < 10"),
            Mag::Wide { .. } => unreachable!(),
        };
        digits.push(b'0' + d);
        cur = dr.quot;
    }
    digits.reverse();
    String::from_utf8(digits).expect("ascii")
}

fn fmt_q_4(q: &Q) -> String {
    match q {
        Q::Zero => "0.0000".to_owned(),
        Q::Of { sign, size } => {
            let pfx = match sign {
                Sign::Pos => "",
                Sign::Neg => "-",
            };
            let scale = PosMag::from_u64(10_000).expect("1e4 != 0");
            let scaled = size.numer().as_mag().mul(scale.as_mag());
            let dr = scaled.div_rem(size.denom());
            let mut q_int = dr.quot;
            if !dr.rem.is_zero() {
                q_int = q_int.add(&Mag::from_u64(1));
            }
            let parts = q_int.div_rem(&scale);
            format!(
                "{pfx}{}.{:0>4}",
                format_mag(&parts.quot),
                format_mag(&parts.rem)
            )
        }
    }
}

fn fmt_q_6(q: &Q) -> String {
    match q {
        Q::Zero => "0.000000".to_owned(),
        Q::Of { sign, size } => {
            let pfx = match sign {
                Sign::Pos => "",
                Sign::Neg => "-",
            };
            let scale = PosMag::from_u64(1_000_000).expect("1e6 != 0");
            let scaled = size.numer().as_mag().mul(scale.as_mag());
            let dr = scaled.div_rem(size.denom());
            let parts = dr.quot.div_rem(&scale);
            format!(
                "{pfx}{}.{:0>6}",
                format_mag(&parts.quot),
                format_mag(&parts.rem)
            )
        }
    }
}

fn assert_recorded_cancellation_needs_closure(
    view: &View,
    account: &str,
    client_order_id: &str,
    response: &Value,
) {
    use view::state::OrderCancellationObligation as Need;
    let order_id = response["order_id"].as_str().expect("cancel order id");
    let ledger = view.account("kalshi", account, &usd()).expect("account");
    let records = ledger
        .order_cancellations
        .get(order_id)
        .expect("native cancellation evidence");
    let record = records.last().expect("matching-engine cancellation");
    assert_eq!(record.order_id, order_id);
    assert_eq!(record.client_order_id.as_deref(), Some(client_order_id));
    assert!(
        record.canceled_quantity
            == parse_q(response["reduced_by"].as_str().expect("canceled quantity"))
    );
    assert!(
        record.effective_at
            == codec::num::unix_millis_instant(
                "kalshi",
                response["ts_ms"].as_i64().expect("engine time")
            )
    );
    assert!(view.has_retained_source(&record.source));
    assert!(
        record.source.digest
            == view::source::sha256_digest(&serde_json::to_vec(response).expect("native response"))
    );
    let order = &ledger.orders[order_id];
    assert!(order.terminal);
    assert!(
        order.filled.is_none(),
        "a cancel response does not state lifetime executions"
    );
    assert!(
        order.stated_filled_lower_bound.is_some(),
        "prior execution observations stay recorded"
    );
    assert!(matches!(
        ledger.check_order_cumulative(order_id),
        Some(exact::cumulative::Cumulative::MissingStatedFilled { .. })
    ));
    assert_eq!(
        view.order_cancellation_obligations("kalshi", account, &usd(), order_id),
        vec![
            Need::FinalExecutionCountAndQuantityLineage,
            Need::CompletePostingClosure
        ]
    );
    let reserve = view
        .open_reserves()
        .get(&(
            "kalshi".to_owned(),
            account.to_owned(),
            client_order_id.to_owned(),
        ))
        .expect("unresolved order reserve");
    assert!(
        reserve.worst_debit == reserve.original_debit,
        "no inferred debit release"
    );
    assert!(
        view.has_client_order_id("kalshi", account, client_order_id),
        "order tombstone survives"
    );
}

#[test]
fn cancellation_evidence_preserves_partial_unknown_and_late_execution_exposure() {
    let raw = String::from_utf8(evidence::read(
        "20261210-kalshi-demo-order-drill/exchanges.jsonl",
    ))
    .expect("capture");
    let exchanges: Vec<Value> = raw
        .lines()
        .filter(|line| !line.trim().is_empty())
        .map(|line| serde_json::from_str(line).expect("exchange"))
        .collect();
    let original_create = exchanges[3]["response_body"].clone();
    let original_cancel = exchanges[6]["response_body"].clone();
    let account = "cancel-evidence-control";
    let client = original_create["client_order_id"]
        .as_str()
        .expect("client id");
    let order_id = original_create["order_id"].as_str().expect("order id");
    for (prior_filled, reduced_by, dispatch) in [
        ("0.00", "1.00", DispatchOutcome::Accepted),
        ("0.00", "0.50", DispatchOutcome::Accepted),
        ("0.50", "1.00", DispatchOutcome::Accepted),
        ("0.00", "1.00", DispatchOutcome::WireUncertain),
    ] {
        let mut view = view::Folded::default();
        let mut cut = 0;
        let mut apply = |view: &mut view::Folded, events: Vec<Event>| {
            for event in events {
                cut += 1;
                view.apply(
                    cut,
                    Stamp {
                        wall_ns: 1_796_885_212_000_000_000 + cut,
                        monotonic_ns: cut,
                    },
                    &event,
                );
            }
        };
        apply(
            &mut view,
            vec![
                Event::OrderSubmitted {
                    client_order_id: client.to_owned(),
                    origin: "kalshi".to_owned(),
                    account: account.to_owned(),
                    asset: usd(),
                    worst_debit: parse_q("1"),
                    worst_loss: parse_q("1"),
                    order_intent: None,
                    listing: None,
                    body_sha256: None,
                    body_bytes: 0,
                    governing_term_sources: Vec::new(),
                },
                Event::OrderDispatched {
                    client_order_id: client.to_owned(),
                    origin: "kalshi".to_owned(),
                    account: account.to_owned(),
                    outcome: dispatch,
                },
            ],
        );
        // Constructed counterfactuals change one native response field at a time; the positive
        // transport/control fields and order identities come from the retained exchange.
        let mut create = original_create.clone();
        create["fill_count"] = json!(prior_filled);
        apply(
            &mut view,
            codec::declared_frame("kalshi", 
                "rest/order",
                account,
                0,
                &serde_json::to_vec(&create).expect("create"),
            )
            .expect("create ack"),
        );
        let lower_bound_cut = view
            .account("kalshi", account, &usd())
            .expect("account")
            .orders[order_id]
            .stated_filled_lower_bound
            .as_ref()
            .expect("observed count")
            .1;
        let mut cancel = original_cancel.clone();
        cancel["reduced_by"] = json!(reduced_by);
        let bytes = serde_json::to_vec(&cancel).expect("cancel");
        apply(
            &mut view,
            codec::declared_frame("kalshi", "rest/order", account, 0, &bytes).expect("cancel ack"),
        );
        assert_recorded_cancellation_needs_closure(&view, account, client, &cancel);
        let order = &view
            .account("kalshi", account, &usd())
            .expect("account")
            .orders[order_id];
        let (lower, at) = order
            .stated_filled_lower_bound
            .as_ref()
            .expect("count lower bound");
        assert!(*lower == parse_q(prior_filled));
        assert_eq!(
            *at, lower_bound_cut,
            "cancellation must preserve the original observation cut"
        );

        apply(
            &mut view,
            codec::declared_frame("kalshi", "rest/order", account, 0, &bytes).expect("duplicate cancel"),
        );
        assert_eq!(
            view.account("kalshi", account, &usd())
                .expect("account")
                .order_cancellations[order_id]
                .len(),
            1
        );
        apply(
            &mut view,
            codec::declared_frame("kalshi", 
                "rest/order",
                account,
                0,
                &serde_json::to_vec(&original_create).expect("stale create"),
            )
            .expect("stale ack"),
        );
        apply(
            &mut view,
            vec![Event::Fill {
                origin: "kalshi".to_owned(),
                account: account.to_owned(),
                asset: usd(),
                listing: exact::name::Agreement::of(Scoped::of(
                    b"kalshi market",
                    b"late-fill-control",
                )),
                order_id: order_id.to_owned(),
                trade_id: "late-fill-control".to_owned(),
                side: exact::schema::Side::Buy,
                intent: view::OrderIntent::BuyLong,
                price: parse_q("0.01"),
                qty: parse_q("0.25"),
                fee: Q::zero(),
            }],
        );
        assert_recorded_cancellation_needs_closure(&view, account, client, &cancel);
        assert!(matches!(
            view.account("kalshi", account, &usd())
                .expect("account")
                .check_order_cumulative(order_id),
            Some(exact::cumulative::Cumulative::MissingStatedFilled { fills: 1, .. })
        ));

        let mut wrong_order = cancel.clone();
        wrong_order["order_id"] = json!("unmatched-cancellation-control");
        wrong_order
            .as_object_mut()
            .expect("object")
            .remove("client_order_id");
        apply(
            &mut view,
            codec::declared_frame("kalshi", 
                "rest/order",
                account,
                0,
                &serde_json::to_vec(&wrong_order).expect("wrong order"),
            )
            .expect("unmatched cancel record"),
        );
        assert!(view
            .order_cancellation_obligations(
                "kalshi",
                account,
                &usd(),
                "unmatched-cancellation-control"
            )
            .contains(&view::state::OrderCancellationObligation::OrderIdentityUnbound));
        assert_recorded_cancellation_needs_closure(&view, account, client, &cancel);
    }

    // The older generic terminal/None representation cannot preserve an exact zero merely
    // because an earlier snapshot said zero, especially when canceled and prior quantities differ.
    let mut view = view::Folded::default();
    for event in codec::declared_frame("kalshi", 
        "rest/order",
        account,
        0,
        &serde_json::to_vec(&original_create).expect("create"),
    )
    .expect("create ack")
    {
        view.apply(
            1,
            Stamp {
                wall_ns: 1,
                monotonic_ns: 1,
            },
            &event,
        );
    }
    view.apply(
        2,
        Stamp {
            wall_ns: 2,
            monotonic_ns: 2,
        },
        &Event::OrderState {
            origin: "kalshi".to_owned(),
            account: account.to_owned(),
            asset: usd(),
            listing: exact::name::Agreement::of(Scoped::of(b"kalshi market", b"")),
            order_id: order_id.to_owned(),
            client_order_id: client.to_owned(),
            side: exact::schema::Side::Buy,
            intent: view::OrderIntent::BuyLong,
            limit: Q::zero(),
            qty: parse_q("0.50"),
            filled: None,
            terminal: true,
            status: "canceled".to_owned(),
        },
    );
    assert!(view
        .account("kalshi", account, &usd())
        .expect("account")
        .orders[order_id]
        .filled
        .is_none());
    for event in codec::declared_frame("kalshi", 
        "rest/order",
        account,
        0,
        &serde_json::to_vec(&original_cancel).expect("cancel"),
    )
    .expect("cancel evidence")
    .into_iter()
    .filter(|event| {
        !matches!(
            event,
            Event::SourceServed { .. } | Event::AccountSourceServed { .. }
        )
    })
    {
        view.apply(
            3,
            Stamp {
                wall_ns: 3,
                monotonic_ns: 3,
            },
            &event,
        );
    }
    assert!(view
        .order_cancellation_obligations("kalshi", account, &usd(), order_id)
        .contains(&view::state::OrderCancellationObligation::RetainedCancellationSourceMissing));
    let mut missing_time = original_cancel.clone();
    missing_time
        .as_object_mut()
        .expect("object")
        .remove("ts_ms");
    assert!(codec::declared_frame("kalshi", 
        "rest/order",
        account,
        0,
        &serde_json::to_vec(&missing_time).expect("missing time")
    )
    .is_err());
    let mut rejected = original_cancel;
    rejected["error"] = json!({"code":"request_timeout"});
    assert!(codec::declared_frame("kalshi", 
        "rest/order",
        account,
        0,
        &serde_json::to_vec(&rejected).expect("error reply")
    )
    .is_err());
}

#[test]
fn replay_reviewer_kalshi_demo_capture_through_our_stack() {
    let raw = String::from_utf8(evidence::read(
        "20261210-kalshi-demo-order-drill/exchanges.jsonl",
    ))
    .expect("reviewer kalshi demo exchanges.jsonl is UTF-8");
    let exchanges: Vec<Value> = raw
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("parse exchange json"))
        .collect();
    assert_eq!(
        exchanges.len(),
        20,
        "expected all 20 captured demo exchanges"
    );

    let mut view = view::Folded::default();
    let sources_dir = repo_root().join("rows/sources");
    for ev in codec::terms::load_venue_terms_dir(&sources_dir).expect("load venue terms") {
        view.apply(
            0,
            Stamp {
                wall_ns: 0,
                monotonic_ns: 0,
            },
            &ev,
        );
    }
    let mut cut: u64 = 1;
    let mut apply = |v: &mut view::Folded, evs: Vec<Event>| {
        for ev in evs {
            let st = Stamp {
                wall_ns: 1_796_885_212_000_000_000 + cut * 1_000_000,
                monotonic_ns: cut * 1_000_000,
            };
            v.apply(cut, st, &ev);
            cut += 1;
        }
    };
    let account = "kalshi-demo";

    // #01: Balance $100.0000 + shard breakdown (shard 0 = $100.0000, shards 1..4 = $0.0000)
    let bal_01 = serde_json::to_vec(&exchanges[0]["response_body"]).expect("bal1");
    apply(
        &mut view,
        codec::declared_frame("kalshi", "rest/balance", account, 1, &bal_01).expect("decode #01 balance"),
    );
    assert!(
        view.account_term_scalar(
            "kalshi",
            account,
            &exact::name::Agreement::of(Scoped::of(b"shard", b"0")),
            b"shard_balance"
        ) == Some(parse_q("100.0000"))
    );
    assert!(
        view.account_term_scalar(
            "kalshi",
            account,
            &exact::name::Agreement::of(Scoped::of(b"shard", b"2")),
            b"shard_balance"
        ) == Some(parse_q("0.0000"))
    );

    // #02: Markets (KXUSDZAR15M-26DEC100200-30, exchange_index=0) + parent series/event link
    let mkt_02 = serde_json::to_vec(&exchanges[1]["response_body"]).expect("mkt2");
    apply(
        &mut view,
        codec::declared_frame("kalshi", "rest/markets", "", 1, &mkt_02).expect("decode #02 markets"),
    );
    apply(
        &mut view,
        codec::declared_frame("kalshi", 
            "rest/series",
            "",
            1,
            br#"{"series":{"ticker":"KXUSDZAR15M","fee_type":"quadratic","fee_multiplier":1}}"#,
        )
        .expect("series"),
    );
    apply(
        &mut view,
        codec::declared_frame("kalshi", 
            "rest/events",
            "",
            1,
            br#"{"events":[{"event_ticker":"KXUSDZAR15M-26DEC100200","series_ticker":"KXUSDZAR15M"}]}"#,
        )
        .expect("event"),
    );

    // #03: Legacy v1 `POST /trade-api/v2/portfolio/orders` (410 Gone on demo) MUST be refused
    // locally by our own gate BEFORE hitting the wire!
    let at_03 = utc(exchanges[2]["utc"].as_str().expect("utc"));
    assert_eq!(exchanges[2]["status"], 410);
    assert!(matches!(
        recompute_wire_order_bounds_at(
            Some(&view),
            "kalshi",
            account,
            exchanges[2]["method"].as_str().expect("m"),
            exchanges[2]["target"].as_str().expect("t"),
            Some(&exchanges[2]["request_body"]),
            &at_03,
        ),
        Err("endpoint_not_allowlisted")
    ));

    // #04: Live V2 `POST /trade-api/v2/portfolio/events/orders` (resting post-only bid 1 @ $0.01)
    let at_04 = utc(exchanges[3]["utc"].as_str().expect("utc"));
    let (b04, _) = recompute_wire_order_bounds_at(
        Some(&view),
        "kalshi",
        account,
        exchanges[3]["method"].as_str().expect("m"),
        exchanges[3]["target"].as_str().expect("t"),
        Some(&exchanges[3]["request_body"]),
        &at_04,
    )
    .expect("#04 V2 resting bid must pass live gate");
    assert!(
        !matches!(b04.compare(&parse_q("0.0100")), Cmp::Less),
        "bound must cover $0.01 bid"
    );
    let cid_04 = exchanges[3]["request_body"]["client_order_id"]
        .as_str()
        .expect("cid")
        .to_owned();
    apply(
        &mut view,
        vec![
            Event::OrderSubmitted {
                client_order_id: cid_04.clone(),
                origin: "kalshi".to_owned(),
                account: account.to_owned(),
                asset: usd(),
                worst_debit: b04.clone(),
                worst_loss: b04,
                order_intent: None,
                listing: None,
                body_sha256: None,
                body_bytes: 0,
                governing_term_sources: Vec::new(),
            },
            Event::OrderDispatched {
                client_order_id: cid_04.clone(),
                origin: "kalshi".to_owned(),
                account: account.to_owned(),
                outcome: DispatchOutcome::Accepted,
            },
        ],
    );
    let rsp_04 = serde_json::to_vec(&exchanges[3]["response_body"]).expect("rsp4");
    apply(
        &mut view,
        codec::declared_frame("kalshi", "rest/order", account, 0, &rsp_04).expect("decode #04 V2 create ack"),
    );
    assert_eq!(
        view.exchange_order_id_for("kalshi", account, &cid_04)
            .as_deref(),
        Some("01a25eb4-bd68-7eef-97cf-de7215aba516")
    );
    assert_eq!(view.open_reserves().len(), 1);

    // #05: `GET /trade-api/v2/portfolio/orders/{id}` confirms resting status
    let rsp_05 = serde_json::to_vec(&exchanges[4]["response_body"]).expect("rsp5");
    apply(
        &mut view,
        codec::declared_frame("kalshi", "rest/order", account, 0, &rsp_05).expect("decode #05 get order"),
    );
    assert_eq!(view.open_reserves().len(), 1);

    // #07: Live V2 `DELETE /trade-api/v2/portfolio/events/orders/{id}?market_ticker=...`
    let at_07 = utc(exchanges[6]["utc"].as_str().expect("utc"));
    let target_07 = exchanges[6]["target"].as_str().expect("t7");
    assert_eq!(
        view.check_order_endpoint("kalshi", "DELETE", target_07, &at_07),
        EndpointDecision::AllowedCancel
    );
    let path_07 = match target_07.split_once('?') {
        Some((p, _)) => p,
        None => target_07,
    };
    let cancel_oid = path_07.rsplit('/').next().expect("oid");
    assert!(view
        .derived_post_cancel_encumbrance("kalshi", account, &usd(), cancel_oid)
        .is_some_and(|enc| enc.is_zero()));
    let rsp_07 = serde_json::to_vec(&exchanges[6]["response_body"]).expect("rsp7");
    apply(
        &mut view,
        codec::declared_frame("kalshi", "rest/order", account, 0, &rsp_07).expect("decode #07 V2 cancel ack"),
    );
    assert_eq!(
        view.open_reserves().len(),
        1,
        "cancel quantity alone does not establish lifetime executions or complete postings"
    );
    assert_recorded_cancellation_needs_closure(
        &view,
        account,
        &cid_04,
        &exchanges[6]["response_body"],
    );

    // #09, #10, #15, #11, #12, #13: Real filled IOC order on KXTEMPNYCHS-26DEC1002-T38.99
    let ser_09 = serde_json::to_vec(&exchanges[8]["response_body"]).expect("ser9");
    apply(
        &mut view,
        codec::declared_frame("kalshi", "rest/series", "", 1, &ser_09).expect("decode #09 series"),
    );
    apply(
        &mut view,
        codec::declared_frame("kalshi", 
            "rest/events",
            "",
            1,
            br#"{"events":[{"event_ticker":"KXTEMPNYCHS-26DEC1002","series_ticker":"KXTEMPNYCHS"}]}"#,
        )
        .expect("ev"),
    );
    let mkt_15 = serde_json::to_vec(&exchanges[14]["response_body"]).expect("mkt15");
    apply(
        &mut view,
        codec::declared_frame("kalshi", "rest/markets", "", 1, &mkt_15).expect("decode #15 market"),
    );
    let ob_10 = serde_json::to_vec(&exchanges[9]["response_body"]).expect("ob10");
    apply(
        &mut view,
        codec::declared_frame("kalshi", "rest/orderbook:KXTEMPNYCHS-26DEC1002-T38.99", "", 1, &ob_10)
            .expect("decode #10 rest orderbook"),
    );

    let at_11 = utc(exchanges[10]["utc"].as_str().expect("utc"));
    let (b11, _) = recompute_wire_order_bounds_at(
        Some(&view),
        "kalshi",
        account,
        exchanges[10]["method"].as_str().expect("m"),
        exchanges[10]["target"].as_str().expect("t"),
        Some(&exchanges[10]["request_body"]),
        &at_11,
    )
    .expect("#11 V2 IOC order must pass live gate");
    assert!(view.check_shard_funded("kalshi", account, "KXTEMPNYCHS-26DEC1002-T38.99", &b11));
    let rsp_11 = serde_json::to_vec(&exchanges[10]["response_body"]).expect("rsp11");
    apply(
        &mut view,
        codec::declared_frame("kalshi", "rest/order", account, 0, &rsp_11).expect("decode #11 V2 IOC ack"),
    );
    let fills_13 = serde_json::to_vec(&exchanges[12]["response_body"]).expect("fills13");
    apply(
        &mut view,
        codec::declared_frame("kalshi", "rest/fills", account, 0, &fills_13).expect("decode #13 fills"),
    );
    let bal_12 = serde_json::to_vec(&exchanges[11]["response_body"]).expect("bal12");
    apply(
        &mut view,
        codec::declared_frame("kalshi", "rest/balance", account, 0, &bal_12).expect("decode #12 balance"),
    );

    // Exact fee equality & exact balance tie-out on the real Kalshi demo fill:
    let terms_11 = view
        .resolve_venue_terms(
            "kalshi",
            account,
            "KXTEMPNYCHS-26DEC1002-T38.99",
            None,
            &[("order_entry".to_owned(), "api".to_owned())],
            &at_11,
        )
        .expect("resolve demo market terms");
    terms_11.require_fees(true, false).expect("Kalshi taker terms");
    let (tr_mode, tr_q) = terms_11.taker_trade_rounding.expect("trade_rounding");
    let Opt::Some { value: fees } = eval_accumulator_order_fees(
        &terms_11.taker_rate,
        tr_mode,
        &tr_q,
        &terms_11.balance_grid,
        &[FillTerm {
            qty: parse_q("1.00"),
            yes_price: parse_q("0.0300"),
            outlay_price: parse_q("0.0300"),
        }],
        terms_11.full_payout.as_ref().expect("declared finite settlement"),
    ) else {
        panic!("eval_accumulator_order_fees failed");
    };
    let posted_fee = parse_q(
        exchanges[12]["response_body"]["fills"][0]["fee_cost"]
            .as_str()
            .expect("fee_cost"),
    );
    assert!(
        fees[0] == posted_fee && posted_fee == parse_q("0.002100"),
        "expected exact $0.002100 fee equality, got {} vs {}",
        fmt_q_6(&fees[0]),
        fmt_q_6(&posted_fee)
    );
    let cash_moved = parse_q("0.0300").add(&posted_fee);
    assert!(
        !matches!(b11.compare(&cash_moved), Cmp::Less),
        "pre-trade bound {} must cover actual cash moved {}",
        fmt_q_6(&b11),
        fmt_q_6(&cash_moved)
    );
    let bal_before = parse_q("100.0000");
    let bal_after = parse_q(
        exchanges[11]["response_body"]["balance_dollars"]
            .as_str()
            .expect("balance_dollars"),
    );
    assert!(
        bal_before.sub(&cash_moved) == bal_after,
        "exact balance tie-out failed: {} - {} != {}",
        fmt_q_6(&bal_before),
        fmt_q_6(&cash_moved),
        fmt_q_6(&bal_after)
    );

    // #18 & #19: Market on shard 2 (`KXBTCD-26DEC1006-T57299.99`, `exchange_index = 2`) where
    // `balance_breakdown` attested `$0.0000` MUST be caught pre-send by `check_shard_funded`!
    let mkt_18 = serde_json::to_vec(&exchanges[17]["response_body"]).expect("mkt18");
    apply(
        &mut view,
        codec::declared_frame("kalshi", "rest/markets", "", 1, &mkt_18).expect("decode #18 market"),
    );
    assert!(
        !view.check_shard_funded(
            "kalshi",
            account,
            "KXBTCD-26DEC1006-T57299.99",
            &parse_q("0.0100")
        ),
        "shard 2 ($0.0000) must fail check_shard_funded pre-send!"
    );
}

#[test]
fn replay_rust_custodian_kalshi_demo_capture_through_our_stack() {
    let raw = String::from_utf8(evidence::read(
        "20261210-kalshi-demo-rust-drill/exchanges.jsonl",
    ))
    .expect("rust custodian demo exchanges.jsonl is UTF-8");
    let entries: Vec<Value> = raw
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("parse jsonl"))
        .collect();
    assert_eq!(
        entries.len(),
        27,
        "expected all 27 archived rust demo drill entries"
    );

    let mut view = view::Folded::default();
    let sources_dir = repo_root().join("rows/sources");
    for ev in codec::terms::load_venue_terms_dir(&sources_dir).expect("load venue terms") {
        view.apply(
            0,
            Stamp {
                wall_ns: 0,
                monotonic_ns: 0,
            },
            &ev,
        );
    }
    let mut cut: u64 = 1;
    let mut apply = |v: &mut view::Folded, evs: Vec<Event>| {
        for ev in evs {
            let st = Stamp {
                wall_ns: 1_796_887_141_000_000_000 + cut * 1_000_000,
                monotonic_ns: cut * 1_000_000,
            };
            v.apply(cut, st, &ev);
            cut += 1;
        }
    };
    let account = "kalshi-demo";

    // Balance before ($99.9679 shard 0, $0.0000 shards 1..4)
    apply(
        &mut view,
        codec::declared_frame("kalshi", 
            "rest/balance",
            account,
            1,
            &serde_json::to_vec(&entries[1]["response_body"]).expect("bal"),
        )
        .expect("decode balance"),
    );
    // Series & event for KXUSDZAR15M and KXNBAREB
    apply(
        &mut view,
        codec::declared_frame("kalshi", 
            "rest/series",
            "",
            1,
            &serde_json::to_vec(&entries[7]["response_body"]).expect("ser1"),
        )
        .expect("decode KXUSDZAR15M series"),
    );
    apply(
        &mut view,
        codec::declared_frame("kalshi", 
            "rest/event",
            "",
            1,
            &serde_json::to_vec(&entries[6]["response_body"]).expect("ev1"),
        )
        .expect("decode KXUSDZAR15M event+market"),
    );
    apply(
        &mut view,
        codec::declared_frame("kalshi", 
            "rest/series",
            "",
            1,
            &serde_json::to_vec(&entries[9]["response_body"]).expect("ser2"),
        )
        .expect("decode KXNBAREB series"),
    );
    apply(
        &mut view,
        codec::declared_frame("kalshi", 
            "rest/events",
            "",
            1,
            br#"{"events":[{"event_ticker":"KXNBAREB-26DEC10NYKCHA","series_ticker":"KXNBAREB"}]}"#,
        )
        .expect("decode KXNBAREB event"),
    );
    apply(
        &mut view,
        codec::declared_frame("kalshi", 
            "rest/markets",
            "",
            1,
            br#"{"markets":[{"ticker":"KXNBAREB-26DEC10NYKCHA-NYKJBRUNSON11-8","event_ticker":"KXNBAREB-26DEC10NYKCHA","exchange_index":0,"notional_value_dollars":"1.0000","price_ranges":[{"start":"0.0000","end":"1.0000","step":"0.0100"}]}]}"#,
        )
        .expect("decode KXNBAREB market"),
    );

    // Replay all 5 verbatim tape acks (`bid` create+cancel, `ask` create+cancel, IOC fill):
    for (req_idx, ack_idx) in [(12usize, 22usize), (15usize, 24usize)] {
        let previously_held = view.open_reserves().len();
        let cid = entries[req_idx]["request_body"]["client_order_id"]
            .as_str()
            .expect("cid")
            .to_owned();
        let bound = parse_q(entries[req_idx]["bound"].as_str().expect("bound"));
        apply(
            &mut view,
            vec![
                Event::OrderSubmitted {
                    client_order_id: cid.clone(),
                    origin: "kalshi".to_owned(),
                    account: account.to_owned(),
                    asset: usd(),
                    worst_debit: bound.clone(),
                    worst_loss: bound,
                    order_intent: None,
                    listing: None,
                    body_sha256: None,
                    body_bytes: 0,
                    governing_term_sources: Vec::new(),
                },
                Event::OrderDispatched {
                    client_order_id: cid.clone(),
                    origin: "kalshi".to_owned(),
                    account: account.to_owned(),
                    outcome: DispatchOutcome::Accepted,
                },
            ],
        );
        apply(
            &mut view,
            codec::declared_frame("kalshi", 
                "rest/order",
                account,
                0,
                &serde_json::to_vec(&entries[ack_idx]["response_body"]).expect("ack"),
            )
            .expect("decode create ack"),
        );
        assert_eq!(view.open_reserves().len(), previously_held + 1);
        // A zero-debit cancel command does not close the original order's posting obligations.
        let cxl_cid = format!("cxl-{cid}");
        apply(
            &mut view,
            vec![
                Event::OrderSubmitted {
                    client_order_id: cxl_cid.clone(),
                    origin: "kalshi".to_owned(),
                    account: account.to_owned(),
                    asset: usd(),
                    worst_debit: Q::zero(),
                    worst_loss: Q::zero(),
                    order_intent: None,
                    listing: None,
                    body_sha256: None,
                    body_bytes: 0,
                    governing_term_sources: Vec::new(),
                },
                Event::OrderDispatched {
                    client_order_id: cxl_cid.clone(),
                    origin: "kalshi".to_owned(),
                    account: account.to_owned(),
                    outcome: DispatchOutcome::Accepted,
                },
            ],
        );
        apply(
            &mut view,
            codec::declared_frame("kalshi", 
                "rest/order",
                account,
                0,
                &serde_json::to_vec(&entries[ack_idx + 1]["response_body"]).expect("cxl ack"),
            )
            .expect("decode cancel ack"),
        );
        assert_eq!(view.open_reserves().len(), previously_held + 1);
        assert_recorded_cancellation_needs_closure(
            &view,
            account,
            &cid,
            &entries[ack_idx + 1]["response_body"],
        );
        assert!(view.has_client_order_id("kalshi", account, &cid));
        assert!(view.has_client_order_id("kalshi", account, &cxl_cid));
    }

    // Verify exact fee equality ($0.003400) & exact balance tie-out ($99.9679 -> $99.9145) on our IOC fill!
    let at_ioc = view::terms::utc_from_wall_ns(1_796_887_151_045_000_000);
    let terms_ioc = view
        .resolve_venue_terms(
            "kalshi",
            account,
            "KXNBAREB-26DEC10NYKCHA-NYKJBRUNSON11-8",
            None,
            &[("order_entry".to_owned(), "api".to_owned())],
            &at_ioc,
        )
        .expect("resolve KXNBAREB terms");
    terms_ioc.require_fees(true, false).expect("Kalshi taker terms");
    let (tr_mode, tr_q) = terms_ioc.taker_trade_rounding.expect("trade_rounding");
    let Opt::Some { value: fees } = eval_accumulator_order_fees(
        &terms_ioc.taker_rate,
        tr_mode,
        &tr_q,
        &terms_ioc.balance_grid,
        &[FillTerm {
            qty: parse_q("1.00"),
            yes_price: parse_q("0.0500"),
            outlay_price: parse_q("0.0500"),
        }],
        terms_ioc.full_payout.as_ref().expect("declared finite settlement"),
    ) else {
        panic!("eval_accumulator_order_fees failed");
    };
    let posted_fee = parse_q(
        entries[19]["response_body"]["fills"][0]["fee_cost"]
            .as_str()
            .expect("fee_cost"),
    );
    assert!(fees[0] == posted_fee && posted_fee == parse_q("0.003400"));
    let bal_before = parse_q(
        entries[1]["response_body"]["balance_dollars"]
            .as_str()
            .expect("b1"),
    );
    let bal_after = parse_q(
        entries[20]["response_body"]["balance_dollars"]
            .as_str()
            .expect("b2"),
    );
    assert!(bal_before.sub(&parse_q("0.0500").add(&posted_fee)) == bal_after);
}

// ================================================================================================
// Live Kalshi Demo Exchange Drill through OUR OWN Rust Custodian (`capture::run` + `Submitter` +
// `wire` + `codec` + `intake` + `view` + `exact`). Run explicitly with `-- --ignored --nocapture`.
// ================================================================================================

fn load_dotenv_map(path: &Path) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    let Ok(text) = fs::read_to_string(path) else {
        return map;
    };
    let mut lines = text.lines().peekable();
    while let Some(raw_line) = lines.next() {
        let line = raw_line.trim();
        if line.is_empty() || line.as_bytes().first() == Some(&b'#') {
            continue;
        }
        let Some((k, v_raw)) = line.split_once('=') else {
            continue;
        };
        let key = k.trim().to_owned();
        let v_trim = v_raw.trim();
        if v_trim.as_bytes().first() == Some(&b'"') {
            let mut buf = v_trim[1..].to_owned();
            if buf.as_bytes().last() == Some(&b'"') && !buf.is_empty() {
                buf.pop();
            } else {
                for next_l in lines.by_ref() {
                    buf.push('\n');
                    let nt = next_l.trim_end();
                    if nt.as_bytes().last() == Some(&b'"') {
                        buf.push_str(&nt[..nt.len() - 1]);
                        break;
                    }
                    buf.push_str(nt);
                }
            }
            let unescaped = buf.replace("\\n", "\n");
            map.insert(key, unescaped);
        } else {
            map.insert(key, v_trim.to_owned());
        }
    }
    map
}

fn demo_request_json(
    method: &str,
    host: &str,
    target: &str,
    creds: &Credentials,
    trust: &TrustStore,
    transcript: &mut Vec<Value>,
) -> (u16, Value, Vec<u8>) {
    let signer = creds.get("kalshi").expect("kalshi signer");
    let headers = signer
        .sign_request(method, host, target)
        .expect("sign request");
    let t0 = Instant::now();
    let mut conn = HttpConnection::connect(
        host,
        443,
        trust,
        Duration::from_secs(10),
        Some(Duration::from_secs(15)),
    )
    .expect("TLS connect demo");
    let stop_flag = AtomicBool::new(false);
    let resp = conn
        .request(method, target, &headers, None, &stop_flag)
        .expect("HTTP request");
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let mut val: Value = serde_json::from_slice(&resp.body).expect("parse response json");
    // Redact `user_id` before saving to archived transcript.
    let mut redacted = val.clone();
    if let Some(o) = redacted.get_mut("order").and_then(Value::as_object_mut) {
        if o.contains_key("user_id") {
            o.insert("user_id".to_owned(), json!("<redacted>"));
        }
    }
    if let Some(arr) = redacted.get_mut("orders").and_then(Value::as_array_mut) {
        for item in arr {
            if let Some(o) = item.as_object_mut() {
                if o.contains_key("user_id") {
                    o.insert("user_id".to_owned(), json!("<redacted>"));
                }
            }
        }
    }
    let summary_body = if redacted
        .get("markets")
        .and_then(Value::as_array)
        .is_some_and(|a| a.len() > 2)
    {
        json!({ "markets_count": redacted["markets"].as_array().expect("arr").len() })
    } else {
        redacted
    };
    transcript.push(json!({
        "utc_ns": clock::now().wall_ns,
        "host": host,
        "method": method,
        "target": target,
        "status": resp.status,
        "elapsed_ms": (elapsed_ms * 10.0).round() / 10.0,
        "response_body": summary_body,
    }));
    let _ = &mut val;
    (resp.status, val, resp.body)
}

fn demo_get_json(
    host: &str,
    target: &str,
    creds: &Credentials,
    trust: &TrustStore,
    transcript: &mut Vec<Value>,
) -> (u16, Value, Vec<u8>) {
    demo_request_json("GET", host, target, creds, trust, transcript)
}

/// Per Kalshi OpenAPI `/portfolio/orders/{order_id}`, portfolio read-back is asynchronously
/// updated after the matching engine processes a V2 write (`404 not_found` briefly possible).
fn demo_get_order_eventually(
    host: &str,
    order_id: &str,
    creds: &Credentials,
    trust: &TrustStore,
    transcript: &mut Vec<Value>,
) -> (u16, Value, usize, u128) {
    let target = format!("/trade-api/v2/portfolio/orders/{order_id}");
    let t0 = Instant::now();
    for attempt in 1..=20 {
        let (st, val, _) = demo_get_json(host, &target, creds, trust, transcript);
        if st == 200 {
            return (st, val, attempt, t0.elapsed().as_millis());
        }
        if st != 404 {
            return (st, val, attempt, t0.elapsed().as_millis());
        }
        thread::sleep(Duration::from_millis(350));
    }
    let (st, val, _) = demo_get_json(host, &target, creds, trust, transcript);
    (st, val, 21, t0.elapsed().as_millis())
}

fn cancel_all_resting_demo_orders(
    host: &str,
    creds: &Credentials,
    trust: &TrustStore,
    transcript: &mut Vec<Value>,
) -> usize {
    let (st, val, _) = demo_get_json(
        host,
        "/trade-api/v2/portfolio/orders?status=resting",
        creds,
        trust,
        transcript,
    );
    if st != 200 {
        return 0;
    }
    let mut canceled = 0usize;
    if let Some(orders) = val["orders"].as_array() {
        for o in orders {
            if let (Some(oid), Some(ticker)) = (o["order_id"].as_str(), o["ticker"].as_str()) {
                let target =
                    format!("/trade-api/v2/portfolio/events/orders/{oid}?market_ticker={ticker}");
                let (cst, _, _) =
                    demo_request_json("DELETE", host, &target, creds, trust, transcript);
                if cst == 200 {
                    canceled += 1;
                }
            }
        }
    }
    canceled
}

fn fold_tape_fresh(dir: &Path) -> (Fold, usize) {
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_venue_terms_dir(&repo_root().join("rows/sources"))
        .expect("load venue terms");
    let mut reader = TapeReader::open(dir).expect("open tape reader");
    let mut decode_errors = 0usize;
    while let Some(env) = reader.read_next().expect("read_next") {
        let out = fold.take(&env);
        if let Some(err) = out.decode_error {
            eprintln!("DECODE ERROR seq={}: {err}", env.seq.0);
            decode_errors += 1;
        }
    }
    (fold, decode_errors)
}

#[test]
#[ignore]
fn live_kalshi_demo_order_drill() {
    let host = "external-api.demo.kalshi.co";
    let dotenv = load_dotenv_map(&repo_root().join(".env"));
    let key_id = match std::env::var("KALSHI_DEMO_API_KEY_ID") {
        Ok(v) if !v.is_empty() => v,
        _ => dotenv
            .get("KALSHI_DEMO_API_KEY_ID")
            .cloned()
            .expect("KALSHI_DEMO_API_KEY_ID in env or .env"),
    };
    let priv_key = match std::env::var("KALSHI_DEMO_PRIVATE_KEY") {
        Ok(v) if !v.is_empty() => v,
        _ => dotenv
            .get("KALSHI_DEMO_PRIVATE_KEY")
            .cloned()
            .expect("KALSHI_DEMO_PRIVATE_KEY in env or .env"),
    };

    let mut creds = Credentials::new();
    creds
        .add_origin("kalshi", &key_id, &priv_key)
        .expect("parse KALSHI_DEMO credentials");
    let creds = Arc::new(creds);
    let trust = Arc::new(TrustStore::webpki_mozilla());
    let account = creds.account_id("kalshi").to_owned();

    let run_id = clock::now().wall_ns;
    let dir = PathBuf::from("/tmp").join(format!("sa-kalshi-demo-drill-{run_id}"));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("mkdir");
    let stop_file = dir.join("stop");
    let word_file = dir.join("word.json");
    fs::write(
        &word_file,
        serde_json::to_vec(&json!({
            "said": "Authorized Kalshi demo V2 order drill ($1.00 cap)",
            "at": "2026-12-10T07:00:00Z",
            "given_in": "kalshi_demo_order_drill",
            "acting": ["kalshi"]
        }))
        .expect("word json"),
    )
    .expect("write word");

    let mut transcript: Vec<Value> = Vec::new();

    // 0. Ensure zero stale resting orders exist on demo before measuring baseline balance!
    let pre_cleaned = cancel_all_resting_demo_orders(host, &creds, &trust, &mut transcript);
    if pre_cleaned > 0 {
        println!("DEMO pre-cleaned {pre_cleaned} stale resting order(s) before drill");
        thread::sleep(Duration::from_millis(800));
    }

    // 1. Live demo pre-seed: balance + shard breakdown + open shard-0 market + series + event + shard-2 market!
    let (st_b1, bal_before_val, bal_before_raw) = demo_get_json(
        host,
        "/trade-api/v2/portfolio/balance",
        &creds,
        &trust,
        &mut transcript,
    );
    assert_eq!(st_b1, 200, "demo balance GET must return 200");
    let bal_before = parse_q(
        bal_before_val["balance_dollars"]
            .as_str()
            .expect("balance_dollars"),
    );
    println!("DEMO balance_before = ${}", fmt_q_4(&bal_before));

    // Scan up to 3 pages (`limit=200`) of open non-MVE markets on shard 0 to find:
    // (a) an active shard-0 market closing >= 120s from now for post-only resting bid & ask + cancel;
    // (b) an active shard-0 market closing >= 120s from now with a real resting YES ask <= $0.25
    //     for a live IOC fill!
    let now_wall_ns = clock::now().wall_ns;
    let min_close_ns = now_wall_ns
        .checked_add(120_000_000_000u64)
        .expect("wall_ns + 120s overflow");
    let min_close_utc = view::terms::utc_from_wall_ns(min_close_ns);
    let close_far_enough = |m: &Value| -> bool {
        let Some(ct) = m["close_time"].as_str() else {
            return false;
        };
        let Some(inst) = parse_rfc3339("kalshi-demo", ct) else {
            return false;
        };
        !matches!(inst.ticks_ns().compare(min_close_utc.ticks_ns()), Cmp::Less)
    };

    let mut resting_mkt: Option<Value> = None;
    let mut ioc_mkt: Option<(Value, String)> = None;
    let mut checked_books = 0usize;
    let mut cursor = String::new();
    for _page in 0..3 {
        let target = if cursor.is_empty() {
            "/trade-api/v2/markets?status=open&limit=200&mve_filter=exclude".to_owned()
        } else {
            format!(
                "/trade-api/v2/markets?status=open&limit=200&mve_filter=exclude&cursor={cursor}"
            )
        };
        let (st_m, mkts_val, _mkts_raw) =
            demo_get_json(host, &target, &creds, &trust, &mut transcript);
        assert_eq!(st_m, 200);
        let mkts = mkts_val["markets"].as_array().expect("markets");
        for m in mkts {
            if m["exchange_index"].as_u64() != Some(0)
                || m["status"].as_str() != Some("active")
                || !close_far_enough(m)
            {
                continue;
            }
            if resting_mkt.is_none() {
                // Prefer a market with no resting yes_bid >= $0.01 and no resting yes_ask <= $0.99
                // so both post-only bid@$0.01 and post-only ask@$0.99 rest cleanly without crossing!
                let yb = m["yes_bid_dollars"]
                    .as_str()
                    .and_then(|s| read_decimal(s.as_bytes(), Exponents::None));
                let ya = m["yes_ask_dollars"]
                    .as_str()
                    .and_then(|s| read_decimal(s.as_bytes(), Exponents::None));
                let ya_sz = m["yes_ask_size_fp"]
                    .as_str()
                    .and_then(|s| read_decimal(s.as_bytes(), Exponents::None));
                let yb_sz = m["yes_bid_size_fp"]
                    .as_str()
                    .and_then(|s| read_decimal(s.as_bytes(), Exponents::None));
                let empty_or_wide = !yb_sz.is_some_and(|s| s.is_positive())
                    && !ya_sz.is_some_and(|s| s.is_positive())
                    || (yb.is_some_and(|p| matches!(p.compare(&parse_q("0.98")), Cmp::Less))
                        && ya.is_some_and(|p| matches!(p.compare(&parse_q("0.02")), Cmp::Greater)));
                if empty_or_wide {
                    resting_mkt = Some(m.clone());
                }
            }
            if ioc_mkt.is_none() && checked_books < 15 {
                let t = m["ticker"].as_str().expect("ticker");
                let ya = m["yes_ask_dollars"]
                    .as_str()
                    .and_then(|s| read_decimal(s.as_bytes(), Exponents::None));
                let ya_sz = m["yes_ask_size_fp"]
                    .as_str()
                    .and_then(|s| read_decimal(s.as_bytes(), Exponents::None));
                let has_cheap_ask = ya.is_some_and(|ask| {
                    ask.is_positive() && !matches!(ask.compare(&parse_q("0.25")), Cmp::Greater)
                }) && ya_sz
                    .is_some_and(|sz| sz.compare(&Q::one()) != Cmp::Less);
                if has_cheap_ask {
                    checked_books += 1;
                    let ob_target = format!("/trade-api/v2/markets/{t}/orderbook");
                    let (st_ob, ob_val, _) =
                        demo_get_json(host, &ob_target, &creds, &trust, &mut transcript);
                    if st_ob == 200 {
                        if let Some(no_lvls) = ob_val["orderbook_fp"]["no_dollars"].as_array() {
                            let mut best_ask: Option<Q> = None;
                            for lvl in no_lvls {
                                if let (Some(px_s), Some(qty_s)) = (
                                    lvl.get(0).and_then(Value::as_str),
                                    lvl.get(1).and_then(Value::as_str),
                                ) {
                                    let nb = parse_q(px_s);
                                    let q = parse_q(qty_s);
                                    let ask = Q::one().sub(&nb);
                                    if q.compare(&Q::one()) != Cmp::Less
                                        && ask.is_positive()
                                        && !matches!(ask.compare(&parse_q("0.25")), Cmp::Greater)
                                    {
                                        best_ask = Some(match best_ask {
                                            Some(cur) => cur.min(&ask),
                                            None => ask,
                                        });
                                    }
                                }
                            }
                            if let Some(ask_px) = best_ask {
                                ioc_mkt = Some((m.clone(), fmt_q_4(&ask_px)));
                            }
                        }
                    }
                }
            }
            if resting_mkt.is_some() && ioc_mkt.is_some() {
                break;
            }
        }
        if resting_mkt.is_some() && ioc_mkt.is_some() {
            break;
        }
        cursor = match mkts_val["cursor"].as_str() {
            Some(c) => c.to_owned(),
            None => String::new(),
        };
        if cursor.is_empty() {
            break;
        }
    }
    let resting_m = resting_mkt.expect("must find at least one active shard-0 market on demo");
    let resting_ticker = resting_m["ticker"].as_str().expect("ticker").to_owned();
    let resting_event = resting_m["event_ticker"].as_str().expect("ev").to_owned();

    // Also fetch one shard-2 market (`KXBTCD`) to prove pre-send shard-mismatch protection!
    let (st_s2, s2_val, s2_raw) = demo_get_json(
        host,
        "/trade-api/v2/markets?series_ticker=KXBTCD&status=open&limit=1",
        &creds,
        &trust,
        &mut transcript,
    );
    let shard2_ticker = if st_s2 == 200 {
        s2_val["markets"]
            .as_array()
            .and_then(|a| a.first())
            .and_then(|m| m["ticker"].as_str())
            .map(str::to_owned)
    } else {
        None
    };

    // Fetch real event + series for every market we will trade!
    let mut seed_frames: Vec<(&str, Vec<u8>)> = vec![("rest/balance", bal_before_raw)];
    let mut fetch_event_series = |ev_ticker: &str, mkt_obj: &Value| {
        let (_, ev_val, ev_raw) = demo_get_json(
            host,
            &format!("/trade-api/v2/events/{ev_ticker}"),
            &creds,
            &trust,
            &mut transcript,
        );
        let ser_ticker = ev_val["event"]["series_ticker"]
            .as_str()
            .expect("series_ticker")
            .to_owned();
        let (_, _, ser_raw) = demo_get_json(
            host,
            &format!("/trade-api/v2/series/{ser_ticker}"),
            &creds,
            &trust,
            &mut transcript,
        );
        seed_frames.push(("rest/series", ser_raw));
        seed_frames.push(("rest/event", ev_raw));
        seed_frames.push((
            "rest/markets",
            serde_json::to_vec(&json!({ "markets": [mkt_obj] })).expect("mkt"),
        ));
    };
    fetch_event_series(&resting_event, &resting_m);
    if let Some((ref im, _)) = ioc_mkt {
        let iev = im["event_ticker"].as_str().expect("ev");
        if iev != resting_event {
            fetch_event_series(iev, im);
        }
    }
    if let Some(ref s2t) = shard2_ticker {
        let s2m = &s2_val["markets"][0];
        let s2ev = s2m["event_ticker"].as_str().expect("s2 ev");
        fetch_event_series(s2ev, s2m);
        let _ = (&s2t, &s2_raw);
    }

    // Seed initial tape before starting our custodian `capture::run`!
    {
        let w = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open seed tape");
        for (ch, payload) in seed_frames {
            w.append(Record::Frame {
                stream_id: 1,
                origin: "kalshi".to_owned(),
                channel: ch.to_owned(),
                account: if ch == "rest/balance" {
                    account.clone()
                } else {
                    String::new()
                },
                direction: Direction::In,
                kind: 200,
                payload,
            })
            .expect("seed append");
        }
        w.close("demo_seed").expect("seed close");
    }

    // 2. Start OUR OWN real Rust custodian (`capture::run`) pointing at `external-api.demo.kalshi.co`!
    let mut host_overrides = BTreeMap::new();
    host_overrides.insert("kalshi".to_owned(), host.to_owned());
    let cfg = CaptureConfig {
        directory: dir.clone(),
        public_origins: Vec::new(),
        credentials: Arc::clone(&creds),
        host_overrides,
        server_overrides: BTreeMap::new(),
        tws: None,
        stop_file: Some(stop_file.clone()),
        disk_floor_bytes: 1_024,
        blob_dir: None,
        sources_dir: None,
        word_path: Some(word_file),
        trust: Arc::clone(&trust),
        bus: None,
        ops: None,
        enable_feeds: false,
    };
    let runner = thread::spawn(move || run(cfg, StopSignal::new()));
    let sock = dir.join(SOCKET_NAME);
    for _ in 0..80 {
        if sock.exists() {
            break;
        }
        thread::sleep(Duration::from_millis(25));
    }
    assert!(sock.exists(), "custodian socket did not bind");

    let submitter = Submitter::new(&dir);
    let deadline = || clock::now().monotonic_ns + 15_000_000_000u64;

    // 3. Pre-send safety control #1: legacy v1 `/trade-api/v2/portfolio/orders` refused locally!
    let legacy_err = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": format!("demo-v1-{run_id}"),
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/orders",
                "worst_debit": "0.0200",
                "worst_loss": "0.0200",
                "deadline_monotonic_ns": deadline(),
                "body": {
                    "ticker": resting_ticker,
                    "action": "buy",
                    "side": "yes",
                    "count_fp": "1.00",
                    "yes_price_dollars": "0.0100"
                }
            }))
            .expect("json"),
        )
        .expect_err("legacy v1 endpoint must be refused locally");
    assert_eq!(
        legacy_err.to_string(),
        "submission refused: endpoint_not_allowlisted"
    );
    println!("CONTROL 1 (legacy v1 endpoint): {legacy_err}");

    // 4. Pre-send safety control #2: unfunded shard-2 market refused locally!
    if let Some(ref s2t) = shard2_ticker {
        let s2_err = submitter
            .send(
                &serde_json::to_vec(&json!({
                    "client_order_id": format!("demo-shard2-{run_id}"),
                    "origin": "kalshi",
                    "asset": "USD",
                    "method": "POST",
                    "target": "/trade-api/v2/portfolio/events/orders",
                    "worst_debit": "0.0200",
                    "worst_loss": "0.0200",
                    "deadline_monotonic_ns": deadline(),
                    "body": {
                        "ticker": s2t,
                        "client_order_id": format!("demo-shard2-{run_id}"),
                        "side": "bid",
                        "count": "1.00",
                        "price": "0.0100",
                        "time_in_force": "good_till_canceled",
                        "self_trade_prevention_type": "taker_at_cross",
                        "post_only": true
                    }
                }))
                .expect("json"),
            )
            .expect_err("unfunded shard 2 must be refused locally");
        assert_eq!(
            s2_err.to_string(),
            "submission refused: insufficient_shard_balance"
        );
        println!("CONTROL 2 (shard 2 {s2t}): {s2_err}");
    }

    // 5. LIVE V2 ORDER #1: Post-only resting bid 1.00 @ $0.0100 + live GET check + live V2 DELETE cancel!
    let cid_rest = format!("sa-rest-{run_id}");
    let body_rest = json!({
        "ticker": resting_ticker,
        "client_order_id": cid_rest,
        "side": "bid",
        "count": "1.00",
        "price": "0.0100",
        "time_in_force": "good_till_canceled",
        "self_trade_prevention_type": "taker_at_cross",
        "post_only": true
    });
    let (pre_fold, pre_errs) = fold_tape_fresh(&dir);
    assert_eq!(pre_errs, 0);
    let now_utc = view::terms::utc_from_wall_ns(clock::now().wall_ns);
    let (bound_rest, _) = recompute_wire_order_bounds_at(
        Some(pre_fold.folded()),
        "kalshi",
        &account,
        "POST",
        "/trade-api/v2/portfolio/events/orders",
        Some(&body_rest),
        &now_utc,
    )
    .expect("compute V2 resting bound");
    let bound_rest_str = fmt_q_4(&bound_rest);

    let ack_rest = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": cid_rest,
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/events/orders",
                "worst_debit": bound_rest_str,
                "worst_loss": bound_rest_str,
                "deadline_monotonic_ns": deadline(),
                "body": body_rest
            }))
            .expect("json"),
        )
        .expect("LIVE Kalshi Demo V2 post-only resting bid MUST be accepted!");
    assert_eq!(ack_rest, "http 201");
    transcript.push(json!({
        "via": "rust_capture_custodian",
        "method": "POST",
        "target": "/trade-api/v2/portfolio/events/orders",
        "request_body": body_rest,
        "bound": bound_rest_str,
        "custodian_reply": ack_rest,
    }));

    // Read exchange-assigned `order_id` straight from our folded tape `View`!
    let (after_rest_fold, errs1) = fold_tape_fresh(&dir);
    assert_eq!(errs1, 0, "zero decode errors after V2 create ack");
    let rest_oid = after_rest_fold
        .view()
        .exchange_order_id_for("kalshi", &account, &cid_rest)
        .expect("View must have bound exchange order_id from CreateOrderV2Response!");
    assert_eq!(after_rest_fold.view().open_reserves().len(), 1);
    println!("LIVE ORDER 1 ACCEPTED: ticker={resting_ticker} order_id={rest_oid} bound=${bound_rest_str} reply={ack_rest}");

    // Confirm on live demo via GET `/trade-api/v2/portfolio/orders/{order_id}` (polling async read replica)!
    let (st_g, get_ord, tries_g, lag_g_ms) =
        demo_get_order_eventually(host, &rest_oid, &creds, &trust, &mut transcript);
    assert_eq!(
        st_g, 200,
        "GET order {rest_oid} failed after {tries_g} tries: {get_ord}"
    );
    assert_eq!(get_ord["order"]["status"], "resting");
    println!(
        "LIVE ORDER 1 READ-BACK: status=resting tries={tries_g} replication_lag_ms={lag_g_ms}"
    );

    // Cancel through OUR OWN custodian (`DELETE /trade-api/v2/portfolio/events/orders/{id}?market_ticker={ticker}`)!
    let cancel_target =
        format!("/trade-api/v2/portfolio/events/orders/{rest_oid}?market_ticker={resting_ticker}");
    let ack_cancel = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": format!("sa-cxl-{run_id}"),
                "origin": "kalshi",
                "asset": "USD",
                "method": "DELETE",
                "target": cancel_target,
                "worst_debit": "0.00",
                "worst_loss": "0.00",
                "deadline_monotonic_ns": deadline()
            }))
            .expect("json"),
        )
        .expect("LIVE Kalshi Demo V2 cancel MUST succeed through custodian!");
    assert_eq!(ack_cancel, "http 200");
    transcript.push(json!({
        "via": "rust_capture_custodian",
        "method": "DELETE",
        "target": cancel_target,
        "custodian_reply": ack_cancel,
    }));
    let (after_cxl_fold, errs2) = fold_tape_fresh(&dir);
    assert_eq!(errs2, 0, "zero decode errors after V2 cancel ack");
    assert_eq!(
        after_cxl_fold.view().open_reserves().len(),
        1,
        "cancel transport succeeded; causal posting closure remains required"
    );
    assert!(after_cxl_fold
        .view()
        .order_cancellation_obligations("kalshi", &account, &usd(), &rest_oid)
        .contains(&view::state::OrderCancellationObligation::CompletePostingClosure));
    println!("LIVE ORDER 1 CANCELED: order_id={rest_oid} reply={ack_cancel}; reservation held pending causal closure");

    // 5b. LIVE V2 ORDER #2: Post-only resting ASK (`side: "ask"`, 1.00 @ $0.9900 YES = $0.0100 outlay)
    //     + live GET check (`action: "sell"`, `book_side: "ask"`) + live V2 DELETE cancel!
    let cid_ask = format!("sa-ask-{run_id}");
    let body_ask = json!({
        "ticker": resting_ticker,
        "client_order_id": cid_ask,
        "side": "ask",
        "count": "1.00",
        "price": "0.9900",
        "time_in_force": "good_till_canceled",
        "self_trade_prevention_type": "taker_at_cross",
        "post_only": true
    });
    let now_utc_ask = view::terms::utc_from_wall_ns(clock::now().wall_ns);
    let (bound_ask, _) = recompute_wire_order_bounds_at(
        Some(after_cxl_fold.folded()),
        "kalshi",
        &account,
        "POST",
        "/trade-api/v2/portfolio/events/orders",
        Some(&body_ask),
        &now_utc_ask,
    )
    .expect("compute V2 resting ask bound");
    let bound_ask_str = fmt_q_4(&bound_ask);
    let ack_ask = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": cid_ask,
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/events/orders",
                "worst_debit": bound_ask_str,
                "worst_loss": bound_ask_str,
                "deadline_monotonic_ns": deadline(),
                "body": body_ask
            }))
            .expect("json"),
        )
        .expect("LIVE Kalshi Demo V2 post-only resting ask MUST be accepted!");
    assert_eq!(ack_ask, "http 201");
    transcript.push(json!({
        "via": "rust_capture_custodian",
        "method": "POST",
        "target": "/trade-api/v2/portfolio/events/orders",
        "request_body": body_ask,
        "bound": bound_ask_str,
        "custodian_reply": ack_ask,
    }));
    let (after_ask_fold, errs_ask1) = fold_tape_fresh(&dir);
    assert_eq!(errs_ask1, 0, "zero decode errors after V2 ask create ack");
    let ask_oid = after_ask_fold
        .view()
        .exchange_order_id_for("kalshi", &account, &cid_ask)
        .expect("View must have bound exchange order_id for ask!");
    assert_eq!(after_ask_fold.view().open_reserves().len(), 2);
    let (st_ga, get_ask, tries_ga, lag_ga_ms) =
        demo_get_order_eventually(host, &ask_oid, &creds, &trust, &mut transcript);
    assert_eq!(
        st_ga, 200,
        "GET ask order {ask_oid} failed after {tries_ga} tries: {get_ask}"
    );
    assert_eq!(get_ask["order"]["status"], "resting");
    assert_eq!(get_ask["order"]["book_side"], "ask");
    assert_eq!(get_ask["order"]["action"], "sell");
    println!("LIVE ORDER 2 (ASK) ACCEPTED: ticker={resting_ticker} order_id={ask_oid} bound=${bound_ask_str} reply={ack_ask} readback_tries={tries_ga} lag_ms={lag_ga_ms}");

    let cancel_ask_target =
        format!("/trade-api/v2/portfolio/events/orders/{ask_oid}?market_ticker={resting_ticker}");
    let ack_cancel_ask = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": format!("sa-cxl-ask-{run_id}"),
                "origin": "kalshi",
                "asset": "USD",
                "method": "DELETE",
                "target": cancel_ask_target,
                "worst_debit": "0.00",
                "worst_loss": "0.00",
                "deadline_monotonic_ns": deadline()
            }))
            .expect("json"),
        )
        .expect("LIVE Kalshi Demo V2 ask cancel MUST succeed through custodian!");
    assert_eq!(ack_cancel_ask, "http 200");
    transcript.push(json!({
        "via": "rust_capture_custodian",
        "method": "DELETE",
        "target": cancel_ask_target,
        "custodian_reply": ack_cancel_ask,
    }));
    let (after_cxl_fold, errs_ask2) = fold_tape_fresh(&dir);
    assert_eq!(errs_ask2, 0, "zero decode errors after V2 ask cancel ack");
    assert_eq!(
        after_cxl_fold.view().open_reserves().len(),
        2,
        "both canceled orders retain unresolved posting reservations"
    );
    assert!(after_cxl_fold
        .view()
        .order_cancellation_obligations("kalshi", &account, &usd(), &ask_oid)
        .contains(&view::state::OrderCancellationObligation::CompletePostingClosure));
    println!("LIVE ORDER 2 (ASK) CANCELED: order_id={ask_oid} reply={ack_cancel_ask}; reservation held pending causal closure");

    // 6. LIVE V2 ORDER #3: IOC bid through OUR OWN custodian (filled if cheap ask exists on shard 0!)
    let (ioc_ticker, ioc_px_str, expect_fill) = match ioc_mkt {
        Some((ref m, ref px)) => (
            m["ticker"].as_str().expect("t").to_owned(),
            px.clone(),
            true,
        ),
        None => (resting_ticker.clone(), "0.0100".to_owned(), false),
    };
    let cid_ioc = format!("sa-ioc-{run_id}");
    let body_ioc = json!({
        "ticker": ioc_ticker,
        "client_order_id": cid_ioc,
        "side": "bid",
        "count": "1.00",
        "price": ioc_px_str,
        "time_in_force": "immediate_or_cancel",
        "self_trade_prevention_type": "taker_at_cross"
    });
    let now_utc2 = view::terms::utc_from_wall_ns(clock::now().wall_ns);
    let (bound_ioc, _) = recompute_wire_order_bounds_at(
        Some(after_cxl_fold.folded()),
        "kalshi",
        &account,
        "POST",
        "/trade-api/v2/portfolio/events/orders",
        Some(&body_ioc),
        &now_utc2,
    )
    .expect("compute V2 IOC bound");
    let bound_ioc_str = fmt_q_4(&bound_ioc);

    let ack_ioc = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": cid_ioc,
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/events/orders",
                "worst_debit": bound_ioc_str,
                "worst_loss": bound_ioc_str,
                "deadline_monotonic_ns": deadline(),
                "body": body_ioc
            }))
            .expect("json"),
        )
        .expect("LIVE Kalshi Demo V2 IOC bid MUST be accepted!");
    assert_eq!(ack_ioc, "http 201");
    transcript.push(json!({
        "via": "rust_capture_custodian",
        "method": "POST",
        "target": "/trade-api/v2/portfolio/events/orders",
        "request_body": body_ioc,
        "bound": bound_ioc_str,
        "custodian_reply": ack_ioc,
    }));

    // Stop custodian cleanly before checking live fills, balance, and resting orders!
    fs::write(&stop_file, b"stop").expect("write stop");
    let exit_reason = runner.join().expect("join custodian").expect("clean exit");
    assert_eq!(exit_reason, "stop_file");

    let (after_ioc_fold, errs3) = fold_tape_fresh(&dir);
    assert_eq!(errs3, 0, "zero decode errors on complete drill tape");
    let ioc_oid = after_ioc_fold
        .view()
        .exchange_order_id_for("kalshi", &account, &cid_ioc)
        .expect("View must have bound IOC exchange order_id!");

    // Inspect the immediate `CreateOrderV2Response` fill_count recorded on tape by our custodian!
    let mut ioc_ack_filled = false;
    {
        let mut r = TapeReader::open(&dir).expect("open tape for ioc ack");
        while let Some(env) = r.read_next().expect("read_next") {
            if let Record::Frame {
                channel, payload, ..
            } = env.record
            {
                if channel == "rest/order" {
                    if let Ok(v) = serde_json::from_slice::<Value>(&payload) {
                        if v["order_id"].as_str() == Some(ioc_oid.as_str()) {
                            if let Some(fc) = v["fill_count"]
                                .as_str()
                                .and_then(|s| read_decimal(s.as_bytes(), Exponents::None))
                            {
                                ioc_ack_filled = fc.is_positive();
                            }
                        }
                    }
                }
            }
        }
    }

    // Fetch live post-drill fills, balance, and resting orders from demo (allowing async
    // portfolio read-replica propagation after V2 writes)!
    let mut fills_val = json!({});
    let mut bal_after_val = json!({});
    let mut resting_after = json!({});
    for attempt in 1..=15 {
        let (st_f, fv, _) = demo_get_json(
            host,
            "/trade-api/v2/portfolio/fills?limit=10",
            &creds,
            &trust,
            &mut transcript,
        );
        assert_eq!(st_f, 200);
        fills_val = fv;
        let (st_b2, bv, _) = demo_get_json(
            host,
            "/trade-api/v2/portfolio/balance",
            &creds,
            &trust,
            &mut transcript,
        );
        assert_eq!(st_b2, 200);
        bal_after_val = bv;
        let (st_ro, rv, _) = demo_get_json(
            host,
            "/trade-api/v2/portfolio/orders?status=resting",
            &creds,
            &trust,
            &mut transcript,
        );
        assert_eq!(st_ro, 200);
        resting_after = rv;

        let has_fill = fills_val["fills"].as_array().is_some_and(|fs| {
            fs.iter()
                .any(|f| f["order_id"].as_str() == Some(ioc_oid.as_str()))
        });
        let resting_zero = resting_after["orders"]
            .as_array()
            .is_some_and(|os| os.is_empty());
        if (!ioc_ack_filled || has_fill) && resting_zero {
            println!("POST-DRILL PORTFOLIO CONVERGED on attempt {attempt} (ioc_ack_filled={ioc_ack_filled})");
            break;
        }
        thread::sleep(Duration::from_millis(400));
    }
    let bal_after = parse_q(
        bal_after_val["balance_dollars"]
            .as_str()
            .expect("balance_dollars"),
    );
    assert_eq!(
        resting_after["orders"].as_array().expect("orders").len(),
        0,
        "demo account must have 0 dangling resting orders after drill!"
    );

    // Exact fee equality & balance tie-out on our live IOC order!
    let mut matching_fills: Vec<Value> = Vec::new();
    for f in fills_val["fills"].as_array().expect("fills") {
        if f["order_id"].as_str() == Some(ioc_oid.as_str()) {
            matching_fills.push(f.clone());
        }
    }
    let mut total_principal = Q::zero();
    let mut total_fee = Q::zero();
    if !matching_fills.is_empty() {
        let terms_ioc = after_ioc_fold
            .view()
            .resolve_venue_terms(
                "kalshi",
                &account,
                &ioc_ticker,
                None,
                &[("order_entry".to_owned(), "api".to_owned())],
                &now_utc2,
            )
            .expect("resolve IOC terms");
        terms_ioc.require_fees(true, false).expect("Kalshi taker terms");
        let (tr_mode, tr_q) = terms_ioc.taker_trade_rounding.expect("trade_rounding");
        let mut fts = Vec::new();
        for f in &matching_fills {
            let fq = parse_q(f["count_fp"].as_str().expect("count_fp"));
            let ypx = parse_q(f["yes_price_dollars"].as_str().expect("yes_px"));
            let fee = parse_q(f["fee_cost"].as_str().expect("fee_cost"));
            total_principal = total_principal.add(&fq.mul(&ypx));
            total_fee = total_fee.add(&fee);
            fts.push(FillTerm {
                qty: fq,
                yes_price: ypx.clone(),
                outlay_price: ypx,
            });
        }
        let Opt::Some { value: model_fees } = eval_accumulator_order_fees(
            &terms_ioc.taker_rate,
            tr_mode,
            &tr_q,
            &terms_ioc.balance_grid,
            &fts,
            terms_ioc.full_payout.as_ref().expect("declared finite settlement"),
        ) else {
            panic!("eval_accumulator_order_fees failed");
        };
        let mut model_total_fee = Q::zero();
        for mf in &model_fees {
            model_total_fee = model_total_fee.add(mf);
        }
        assert!(
            model_total_fee == total_fee,
            "LIVE DEMO FEE MISMATCH: exact::fees={} != demo={}",
            fmt_q_6(&model_total_fee),
            fmt_q_6(&total_fee)
        );
    }
    let total_cash_moved = total_principal.add(&total_fee);
    assert!(
        !matches!(bound_ioc.compare(&total_cash_moved), Cmp::Less),
        "pre-trade bound {} < live cash moved {}",
        fmt_q_6(&bound_ioc),
        fmt_q_6(&total_cash_moved)
    );
    assert!(
        bal_before.sub(&total_cash_moved) == bal_after,
        "LIVE DEMO BALANCE RESIDUAL != 0: before={} moved={} after={}",
        fmt_q_6(&bal_before),
        fmt_q_6(&total_cash_moved),
        fmt_q_6(&bal_after)
    );

    println!(
        "LIVE ORDER 3 (IOC FILL) COMPLETE: ticker={ioc_ticker} px=${ioc_px_str} expect_fill={expect_fill} order_id={ioc_oid} fills={} principal=${} fee=${} (EXACT EQUALITY) bound=${bound_ioc_str} balance=${} -> ${} (RESIDUAL=$0.000000) resting_open=0 tape_decode_errors=0",
        matching_fills.len(),
        fmt_q_6(&total_principal),
        fmt_q_6(&total_fee),
        fmt_q_4(&bal_before),
        fmt_q_4(&bal_after),
    );

    // Extract the verbatim Kalshi V2 HTTP ack bodies recorded by `capture::run` onto the tape!
    {
        let mut r = TapeReader::open(&dir).expect("open tape for transcript");
        while let Some(env) = r.read_next().expect("read_next") {
            if let Record::Frame {
                channel,
                kind,
                payload,
                ..
            } = env.record
            {
                if channel == "rest/order" {
                    let body: Value = match serde_json::from_slice(&payload) {
                        Ok(v) => v,
                        Err(_) => json!(String::from_utf8_lossy(&payload)),
                    };
                    transcript.push(json!({
                        "via": "rust_capture_tape_ack",
                        "seq": env.seq.0,
                        "utc_ns": env.stamp.wall_ns,
                        "status": kind,
                        "response_body": body,
                    }));
                }
            }
        }
    }

    // Archive sanitized drill transcript (zero secrets/user_ids) for permanent auditability!
    // The transcript is private evidence: it goes to the store, and its pin is rewritten with
    // `.agents/tools/pin_private_captures.py` before a test may read it.
    let out_dir = evidence::root().join("20261210-kalshi-demo-rust-drill");
    fs::create_dir_all(&out_dir).expect("mkdir out_dir");
    let mut jsonl = String::new();
    for entry in &transcript {
        jsonl.push_str(&serde_json::to_string(entry).expect("ser"));
        jsonl.push('\n');
    }
    fs::write(out_dir.join("exchanges.jsonl"), jsonl).expect("write transcript");

    let _ = fs::remove_dir_all(&dir);
}
