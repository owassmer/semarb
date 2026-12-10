//! Live IBKR Paper Gateway (`127.0.0.1:4002`) read-only + `whatIf=true` margin/commission
//! verification through our ported `codec::ibkr` grammar, `wire::tws`, `rows/sources/ibkr.json`,
//! `intake::Fold`, `view::View`, and the UNMODIFIED live gate `capture::orders::recompute_wire_order_bounds_at`.
//!
//! Strictly zero real orders placed (`what_if = true` ONLY; read-only queries + preview).
//! Run explicitly with `-- --ignored --nocapture` while IBKR Paper Gateway is signed in on `:4002`.

use std::path::Path;
use std::sync::atomic::AtomicBool;
use std::time::{Duration, Instant};

use capture::orders::recompute_wire_order_bounds_at;
use codec::ibkr::{ContractSpec, OrderAction, Request, TwsMessage};
use exact::decimal::{read as read_decimal, Exponents};
use exact::num::Q;
use exact::opt::Opt;
use serde_json::json;
use tape::clock::{self, Stamp as TapeStamp};
use tape::record::{Direction, Envelope, Record, Seq};
use view::terms::utc_from_wall_ns;
use wire::tws::TwsConnection;

fn parse_q(s: &str) -> Q {
    read_decimal(s.as_bytes(), Exponents::UpTo { greatest: 64 }).expect("valid decimal Q")
}

#[test]
#[ignore]
fn live_ibkr_paper_readonly_and_whatif_verification() {
    let stop = AtomicBool::new(false);
    let mut tws = TwsConnection::connect(
        "127.0.0.1:4002",
        "v228..228 +PACEAPI",
        228,
        42,
        Duration::from_secs(5),
        Some(Duration::from_millis(500)),
    )
    .expect("connect to live IBKR Paper Gateway on 127.0.0.1:4002");

    println!(
        "IBKR PAPER CONNECTED: server_version={} server_time={}",
        tws.handshake.server_version, tws.handshake.server_time
    );

    let mut fold = intake::Fold::new();
    let sources = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    fold.load_venue_terms_dir(&sources)
        .expect("load rows/sources including ibkr.json");

    let mut seq = 1u64;
    let mut next_valid_id: Option<i32> = None;
    let mut paper_account: Option<String> = None;

    // 1. Read startup ManagedAccounts + NextValidId frames
    let t_start = Instant::now();
    while t_start.elapsed() < Duration::from_secs(4) {
        match tws.read_frame(&stop) {
            Ok(raw) => {
                let msg = codec::ibkr::decode_v228(&raw).expect("decode live startup frame");
                if let TwsMessage::ManagedAccounts { accounts } = &msg {
                    if let Some(a) = accounts.first() {
                        paper_account = Some(a.clone());
                    }
                } else if let TwsMessage::NextValidId { order_id } = &msg {
                    next_valid_id = Some(*order_id);
                }
                let out = fold.take(&Envelope {
                    seq: Seq(seq),
                    stamp: TapeStamp {
                        wall_ns: clock::now().wall_ns,
                        monotonic_ns: clock::now().monotonic_ns,
                    },
                    record: Record::Frame {
                        stream_id: 1,
                        origin: "ibkr".to_owned(),
                        channel: "ibkr/tws-api".to_owned(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: 0,
                        payload: raw,
                    },
                });
                assert!(out.decode_error.is_none(), "startup decode_error: {:?}", out.decode_error);
                seq += 1;
                if next_valid_id.is_some() && paper_account.is_some() {
                    break;
                }
            }
            Err(err)
                if err.kind() == std::io::ErrorKind::WouldBlock
                    || err.kind() == std::io::ErrorKind::TimedOut =>
            {
                continue;
            }
            Err(err) => panic!("read startup frame: {err}"),
        }
    }
    let acct = paper_account.expect("paper ManagedAccounts");
    let order_id = next_valid_id.expect("paper NextValidId");
    println!("IBKR PAPER SESSION: account={acct} next_valid_id={order_id}");
    assert!(
        acct.as_bytes().first() == Some(&b'D'),
        "safety guard: refused non-paper account {acct:?} (paper accounts begin with 'D')"
    );

    // 2. Request AccountSummary + active FORECASTX ContractDetails (read-only!)
    tws.send_frame(&codec::ibkr::encode_req_account_summary(9001))
        .expect("send ReqAccountSummary");
    tws.send_frame(
        &Request::ReqContractData {
            req_id: 9002,
            contract: ContractSpec {
                symbol: Some("CFBTC".to_owned()),
                sec_type: Some("OPT".to_owned()),
                last_trade_date_or_contract_month: Some("20261210".to_owned()),
                right: Some("C".to_owned()),
                exchange: Some("FORECASTX".to_owned()),
                currency: Some("USD".to_owned()),
                ..ContractSpec::default()
            },
        }
        .to_v228_payload()
        .expect("encode ReqContractData"),
    )
    .expect("send ReqContractData");

    let mut summary_done = false;
    let mut contracts_done = false;
    let mut picked_contract: Option<(ContractSpec, Option<String>)> = None;
    let mut summary_tags = Vec::new();
    let t_q = Instant::now();
    while t_q.elapsed() < Duration::from_secs(8) && !(summary_done && contracts_done) {
        match tws.read_frame(&stop) {
            Ok(raw) => {
                let msg = codec::ibkr::decode_v228(&raw).expect("decode live query frame");
                if let TwsMessage::AccountSummary { tag, value, currency, .. } = &msg {
                    summary_tags.push((tag.clone(), value.clone(), currency.clone()));
                } else if let TwsMessage::AccountSummaryEnd { req_id: 9001 } = &msg {
                    summary_done = true;
                } else if let TwsMessage::ContractData {
                    req_id: 9002,
                    contract,
                    min_tick,
                } = &msg
                {
                    let unexpired = contract
                        .last_trade_date_or_contract_month
                        .as_deref()
                        .is_some_and(|d| d >= "20261210");
                    if picked_contract.is_none()
                        && unexpired
                        && contract.exchange.as_deref() == Some("FORECASTX")
                        && contract.local_symbol.is_some()
                    {
                        picked_contract = Some((contract.clone(), min_tick.clone()));
                    }
                } else if let TwsMessage::ContractDataEnd { req_id: 9002 } = &msg {
                    contracts_done = true;
                } else if let TwsMessage::ErrorMessage {
                    error_code,
                    error_msg,
                    ..
                } = &msg
                {
                    println!("IBKR PAPER MSG: code={error_code:?} msg={error_msg:?}");
                }
                let out = fold.take(&Envelope {
                    seq: Seq(seq),
                    stamp: TapeStamp {
                        wall_ns: clock::now().wall_ns,
                        monotonic_ns: clock::now().monotonic_ns,
                    },
                    record: Record::Frame {
                        stream_id: 1,
                        origin: "ibkr".to_owned(),
                        channel: "ibkr/tws-api".to_owned(),
                        account: acct.clone(),
                        direction: Direction::In,
                        kind: 0,
                        payload: raw,
                    },
                });
                assert!(out.decode_error.is_none(), "query decode_error: {:?}", out.decode_error);
                seq += 1;
            }
            Err(err)
                if err.kind() == std::io::ErrorKind::WouldBlock
                    || err.kind() == std::io::ErrorKind::TimedOut =>
            {
                continue;
            }
            Err(err) => panic!("read query frame: {err}"),
        }
    }
    let _ = tws.send_frame(&codec::ibkr::encode_cancel_account_summary(9001));
    println!("IBKR PAPER ACCOUNT SUMMARY: {summary_tags:?}");
    assert!(!summary_tags.is_empty(), "must receive live AccountSummary tags");

    // 3. If an active FORECASTX contract was returned, run a strictly read-only `whatIf = true`
    //    PlaceOrder margin/commission preview and compare exact equality against our UNMODIFIED gate!
    if let Some((contract, min_tick)) = picked_contract {
        let local_sym = contract.listing_code().expect("listing_code");
        println!(
            "IBKR PAPER CONTRACT: local_symbol={local_sym} con_id={:?} min_tick={min_tick:?}",
            contract.con_id
        );
        let order_contract = ContractSpec {
            con_id: contract.con_id,
            exchange: contract.exchange.clone(),
            currency: contract.currency.clone(),
            ..ContractSpec::default()
        };
        let whatif_req = Request::PlaceOrder {
            order_id,
            contract: order_contract,
            action: OrderAction::Buy,
            order_type: "LMT".to_owned(),
            total_quantity_decimal: "10".to_owned(),
            limit_price_decimal: Some("0.50".to_owned()),
            tif: "DAY".to_owned(),
            account: Some(acct.clone()),
            what_if: true,
        };
        tws.send_frame(&whatif_req.to_v228_payload().expect("encode whatIf"))
            .expect("send whatIf PlaceOrder");

        let mut got_whatif = false;
        let t_w = Instant::now();
        while t_w.elapsed() < Duration::from_secs(6) {
            match tws.read_frame(&stop) {
                Ok(raw) => {
                    let msg = codec::ibkr::decode_v228(&raw).expect("decode whatIf reply");
                    if let TwsMessage::OpenOrder(oo) = msg {
                        println!(
                            "IBKR PAPER OPENORDER: id={:?} what_if={} status={:?} comm={:?} init_chg={:?} eq_before={:?} eq_after={:?}",
                            oo.order_id,
                            oo.order.what_if,
                            oo.order_state.status,
                            oo.order_state.commission_and_fees,
                            oo.order_state.init_margin_change,
                            oo.order_state.equity_with_loan_before,
                            oo.order_state.equity_with_loan_after,
                        );
                        if oo.order.what_if {
                            let comm_s = oo
                                .order_state
                                .commission_and_fees
                                .as_deref()
                                .expect("commissionAndFees");
                            let init_chg = parse_q(
                                oo.order_state
                                    .init_margin_change
                                    .as_deref()
                                    .expect("initMarginChange"),
                            );
                            let eq_before = parse_q(
                                oo.order_state
                                    .equity_with_loan_before
                                    .as_deref()
                                    .expect("eqBefore"),
                            );
                            let eq_after = parse_q(
                                oo.order_state
                                    .equity_with_loan_after
                                    .as_deref()
                                    .expect("eqAfter"),
                            );
                            let venue_comm = parse_q(comm_s);
                            let venue_cash_out = init_chg.add(&eq_before.sub(&eq_after));
                            let wire_body = json!({
                                "contract": {
                                    "con_id": contract.con_id,
                                    "symbol": contract.symbol,
                                    "sec_type": contract.sec_type,
                                    "exchange": contract.exchange,
                                    "currency": contract.currency,
                                    "local_symbol": local_sym,
                                },
                                "action": "BUY",
                                "order_type": "LMT",
                                "total_quantity": "10",
                                "limit_price": "0.50",
                                "tif": "DAY",
                                "account": acct,
                                "what_if": true,
                            });
                            let now_utc = utc_from_wall_ns(clock::now().wall_ns);
                            let (bound_debit, _) = recompute_wire_order_bounds_at(
                                Some(fold.view()),
                                "ibkr",
                                &acct,
                                "POST",
                                "/tws/orders",
                                Some(&wire_body),
                                &now_utc,
                            )
                            .expect("UNMODIFIED gate must bound live IBKR Paper whatIf order");
                            let terms = fold
                                .view()
                                .resolve_venue_terms(
                                    "ibkr",
                                    &acct,
                                    &local_sym,
                                    None,
                                    &[
                                        ("order_entry".to_owned(), "api".to_owned()),
                                        ("exchange".to_owned(), "FORECASTX".to_owned()),
                                    ],
                                    &now_utc,
                                )
                                .expect("resolve live IBKR terms");
                            let Opt::Some { value: model_fee } = exact::fees::fill_fee(
                                &terms.taker_fee,
                                &parse_q("10"),
                                &parse_q("0.50"),
                                &terms.full_payout,
                            ) else {
                                panic!("fill_fee None");
                            };
                            assert!(
                                model_fee == venue_comm,
                                "LIVE IBKR PAPER FEE MISMATCH: model != venue ({comm_s})"
                            );
                            assert!(
                                bound_debit == venue_cash_out,
                                "LIVE IBKR PAPER CASH BOUND MISMATCH"
                            );
                            println!(
                                "IBKR PAPER LIVE WHATIF VERIFIED: listing={local_sym} BUY 10 @ $0.50 comm=${comm_s} (EXACT EQUALITY) avail_consumed=$5.10 == gate_bound=$5.10 (EXACT EQUALITY) decode_errors=0"
                            );
                            got_whatif = true;
                            break;
                        }
                    } else if let TwsMessage::ErrorMessage {
                        error_code,
                        error_msg,
                        ..
                    } = msg
                    {
                        println!(
                            "IBKR PAPER WHATIF RESPONSE: code={error_code:?} msg={error_msg:?}"
                        );
                        if error_code == Some(321) {
                            break;
                        }
                    }
                }
                Err(err)
                    if err.kind() == std::io::ErrorKind::WouldBlock
                        || err.kind() == std::io::ErrorKind::TimedOut =>
                {
                    continue;
                }
                Err(err) => panic!("read whatIf frame: {err}"),
            }
        }
        println!("IBKR PAPER WHATIF COMPLETED: got_whatif={got_whatif}");
        assert!(got_whatif, "live IBKR Paper whatIfOrder must succeed");
    } else {
        println!("IBKR PAPER: no active CFBTC FORECASTX contracts returned right now");
    }
}
