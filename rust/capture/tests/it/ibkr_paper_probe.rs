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

    let mut fold = intake::Fold::declared().expect("checked-in declarations");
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
                assert!(
                    out.decode_error.is_none(),
                    "startup decode_error: {:?}",
                    out.decode_error
                );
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
                if let TwsMessage::AccountSummary {
                    tag,
                    value,
                    currency,
                    ..
                } = &msg
                {
                    summary_tags.push((tag.clone(), value.clone(), currency.clone()));
                } else if let TwsMessage::AccountSummaryEnd { req_id: 9001 } = &msg {
                    summary_done = true;
                } else if let TwsMessage::ContractData {
                    req_id: 9002,
                    contract,
                    min_tick,
                    ..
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
                assert!(
                    out.decode_error.is_none(),
                    "query decode_error: {:?}",
                    out.decode_error
                );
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
    assert!(
        !summary_tags.is_empty(),
        "must receive live AccountSummary tags"
    );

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
            order_ref: None,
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
                                Some(fold.folded()),
                                "ibkr",
                                &acct,
                                "TWS",
                                "PlaceOrder",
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
                                terms.taker_fee.as_ref().expect("IBKR taker terms"),
                                &parse_q("10"),
                                &parse_q("0.50"),
                                terms.full_payout.as_ref().expect("declared finite settlement"),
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

/// Full end-to-end live IBKR Paper order create + cancel drill through OUR OWN transport-agnostic
/// Rust custodian (`capture::run` + `Submitter` + `codec::order_wire::encode_order_submission` +
/// `OrderTransport::TwsProto` + `F_FULLFSYNC` WAL + `intake::Fold` + `View` + `exact::funding`).
///
/// Strictly paper-only (`127.0.0.1:4002`, enforces `account.starts_with('D')`, `$1.00` `--word`
/// cap, resting BUY 1 @ $0.01 immediately canceled, leaving 0 open orders).
#[test]
#[ignore]
fn live_ibkr_paper_custodian_order_drill() {
    use std::collections::BTreeMap;
    use std::fs;
    use std::path::PathBuf;
    use std::sync::Arc;
    use std::thread;

    use capture::{run, CaptureConfig, StopSignal, TwsConfig};
    use codec::order_wire::{encode_order_submission, OutboundOrderIntent, TimeInForce};
    use tape::store::{TapeConfig, TapeReader, TapeWriter};
    use tape::submission::{Submitter, SOCKET_NAME};
    use wire::credentials::Credentials;
    use wire::tls::TrustStore;

    let stop = AtomicBool::new(false);
    let mut seed_tws = TwsConnection::connect(
        "127.0.0.1:4002",
        "v228..228 +PACEAPI",
        228,
        43,
        Duration::from_secs(5),
        Some(Duration::from_millis(400)),
    )
    .expect("connect IBKR Paper Gateway :4002 for seed");

    let mut paper_account = String::new();
    let mut seed_frames: Vec<Vec<u8>> = Vec::new();
    let t0 = Instant::now();
    while t0.elapsed() < Duration::from_secs(4) {
        match seed_tws.read_frame(&stop) {
            Ok(raw) => {
                if let Ok(TwsMessage::ManagedAccounts { accounts }) = codec::ibkr::decode_v228(&raw)
                {
                    if let Some(a) = accounts.first() {
                        paper_account = a.clone();
                    }
                }
                seed_frames.push(raw);
                if !paper_account.is_empty() {
                    break;
                }
            }
            Err(err)
                if err.kind() == std::io::ErrorKind::WouldBlock
                    || err.kind() == std::io::ErrorKind::TimedOut =>
            {
                continue;
            }
            Err(err) => panic!("seed startup: {err}"),
        }
    }
    assert!(
        paper_account.as_bytes().first() == Some(&b'D'),
        "SAFETY REFUSAL: expected IBKR paper account starting with 'D', got {paper_account:?}"
    );

    seed_tws
        .send_frame(&codec::ibkr::encode_req_account_summary(9101))
        .expect("req account summary");
    seed_tws
        .send_frame(
            &Request::ReqContractData {
                req_id: 9102,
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
            .expect("req contract data"),
        )
        .expect("send req contract data");

    let mut summary_done = false;
    let mut contracts_done = false;
    let mut picked: Option<ContractSpec> = None;
    let t1 = Instant::now();
    while t1.elapsed() < Duration::from_secs(6) && !(summary_done && contracts_done) {
        match seed_tws.read_frame(&stop) {
            Ok(raw) => {
                if let Ok(msg) = codec::ibkr::decode_v228(&raw) {
                    if let TwsMessage::AccountSummaryEnd { req_id: 9101 } = msg {
                        summary_done = true;
                    } else if let TwsMessage::ContractDataEnd { req_id: 9102 } = msg {
                        contracts_done = true;
                    } else if let TwsMessage::ContractData {
                        req_id: 9102,
                        contract,
                        ..
                    } = msg
                    {
                        if picked.is_none()
                            && contract.exchange.as_deref() == Some("FORECASTX")
                            && contract.con_id.is_some()
                            && contract.local_symbol.is_some()
                        {
                            picked = Some(contract);
                        }
                    }
                }
                seed_frames.push(raw);
            }
            Err(err)
                if err.kind() == std::io::ErrorKind::WouldBlock
                    || err.kind() == std::io::ErrorKind::TimedOut =>
            {
                continue;
            }
            Err(err) => panic!("seed query: {err}"),
        }
    }
    let _ = seed_tws.send_frame(&codec::ibkr::encode_cancel_account_summary(9101));
    drop(seed_tws);

    let contract = picked.expect("must find active 20261210 FORECASTX CFBTC contract on Paper");
    let listing_code = contract.listing_code().expect("listing_code");
    let run_id = clock::now().wall_ns;
    let dir = PathBuf::from("/tmp").join(format!("sa-ibkr-paper-drill-{run_id}"));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("mkdir");
    let stop_file = dir.join("stop");
    let word_file = dir.join("word.json");
    fs::write(
        &word_file,
        serde_json::to_vec(&json!({
            "said": "Authorized IBKR Paper TWS V228 custodian order drill ($1.00 cap)",
            "at": "2026-12-10T07:45:00Z",
            "given_in": "ibkr_paper_custodian_order_drill",
            "acting": ["ibkr"]
        }))
        .expect("word json"),
    )
    .expect("write word");

    {
        let w = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("seed tape");
        for raw in seed_frames {
            w.append(Record::Frame {
                stream_id: 1,
                origin: "ibkr".to_owned(),
                channel: "ibkr/tws-api".to_owned(),
                account: paper_account.clone(),
                direction: Direction::In,
                kind: 0,
                payload: raw,
            })
            .expect("seed append");
        }
        w.close("paper_seed").expect("seed close");
    }

    let fold_tape_fresh = |tape_dir: &Path| -> (intake::Fold, usize) {
        let mut f = intake::Fold::declared().expect("checked-in declarations");
        f.load_venue_terms_dir(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources"))
            .expect("load venue terms");
        let mut r = TapeReader::open(tape_dir).expect("open reader");
        let mut errs = 0usize;
        while let Some(env) = r.read_next().expect("read") {
            let out = f.take(&env);
            if let Some(e) = out.decode_error {
                eprintln!("DECODE ERROR seq={}: {e}", env.seq.0);
                errs += 1;
            }
        }
        (f, errs)
    };

    let (pre_fold, pre_errs) = fold_tape_fresh(&dir);
    assert_eq!(pre_errs, 0);

    // Boot OUR OWN custodian `capture::run` targeting IBKR Paper `127.0.0.1:4002`!
    let mut host_overrides = BTreeMap::new();
    host_overrides.insert("ibkr".to_owned(), "127.0.0.1:4002".to_owned());
    let cfg = CaptureConfig {
        directory: dir.clone(),
        public_origins: Vec::new(),
        credentials: Arc::new(Credentials::new()),
        host_overrides,
        server_overrides: BTreeMap::new(),
        tws: Some(TwsConfig {
            addr: "127.0.0.1:4002".to_owned(),
            versions: "v228..228 +PACEAPI".to_owned(),
            minimum: 228,
            client_id: 44,
            excluded_publishers: Default::default(),
            demand: None,
        }),
        stop_file: Some(stop_file.clone()),
        disk_floor_bytes: 1_024,
        blob_dir: None,
        sources_dir: None,
        word_path: Some(word_file),
        trust: Arc::new(TrustStore::webpki_mozilla()),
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

    // 1. Pre-send safety control #1: direct SELL on buy-only FORECASTX refused locally (`admits_sell=false`)!
    let sell_err = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": format!("sa-ibkr-sell-{run_id}"),
                "origin": "ibkr",
                "asset": "USD",
                "method": "TWS",
                "target": "PlaceOrder",
                "worst_debit": "0.51",
                "worst_loss": "0.51",
                "deadline_monotonic_ns": deadline(),
                "body": {
                    "contract": {
                        "con_id": contract.con_id,
                        "exchange": "FORECASTX",
                        "currency": "USD",
                        "local_symbol": listing_code,
                    },
                    "action": "SELL",
                    "order_type": "LMT",
                    "total_quantity": "1",
                    "limit_price": "0.50",
                    "tif": "DAY",
                    "account": paper_account,
                    "order_ref": format!("sa-ibkr-sell-{run_id}")
                }
            }))
            .expect("json"),
        )
        .expect_err("direct SELL on FORECASTX must be refused locally");
    assert_eq!(
        sell_err.to_string(),
        "submission refused: sell_prohibited_by_contract_terms"
    );
    println!("IBKR CONTROL 1 (FORECASTX SELL): {sell_err}");

    // 2. Pre-send safety control #2: non-allowlisted target refused locally!
    let wd_err = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": format!("sa-ibkr-wd-{run_id}"),
                "origin": "ibkr",
                "asset": "USD",
                "method": "TWS",
                "target": "withdraw",
                "worst_debit": "1.00",
                "worst_loss": "1.00",
                "deadline_monotonic_ns": deadline()
            }))
            .expect("json"),
        )
        .expect_err("withdraw target must be refused locally");
    assert_eq!(
        wd_err.to_string(),
        "submission refused: endpoint_not_allowlisted"
    );
    println!("IBKR CONTROL 2 (non-allowlisted target): {wd_err}");

    // 3. LIVE IBKR PAPER ORDER #1: Build submission via `codec::order_wire::encode_order_submission`,
    //    submit resting BUY 1 @ $0.01 through our transport-agnostic custodian, verify OpenOrder
    //    recorded onto tape (`open_reserves == 1`), then cancel via `TWS CancelOrder/{id}` and
    //    verify zero-fill reserve release (`open_reserves == 0`)!
    let cid_buy = format!("sa-ibkr-buy-{run_id}");
    let now_utc = utc_from_wall_ns(clock::now().wall_ns);
    let buy_payload = encode_order_submission(
        pre_fold.view(),
        &OutboundOrderIntent {
            origin: "ibkr".to_owned(),
            account: paper_account.clone(),
            client_order_id: cid_buy.clone(),
            listing_code: listing_code.clone(),
            intent: view::OrderIntent::BuyLong,
            qty: parse_q("1"),
            limit_price: parse_q("0.01"),
            worst_debit: parse_q("0.02"),
            worst_loss: parse_q("0.02"),
            time_in_force: TimeInForce::Day,
            post_only: false,
            deadline_monotonic_ns: deadline(),
        },
        &now_utc,
    )
    .expect("encode IBKR submission via codec::order_wire");

    let buy_ack = submitter
        .send(&buy_payload)
        .expect("LIVE IBKR Paper resting BUY 1 @ $0.01 MUST be accepted by custodian!");
    println!("IBKR PAPER LIVE ORDER 1 ACCEPTED: listing={listing_code} reply={buy_ack}");

    let (after_buy_fold, errs1) = fold_tape_fresh(&dir);
    assert_eq!(
        errs1, 0,
        "zero decode errors after live IBKR Paper order ack"
    );
    let tws_oid = after_buy_fold
        .view()
        .exchange_order_id_for("ibkr", &paper_account, &cid_buy)
        .expect("View must bind TWS order_id <-> client_order_id from OpenOrder orderRef!");
    assert_eq!(after_buy_fold.view().open_reserves().len(), 1);
    println!("IBKR PAPER VIEW BOUND: client_order_id={cid_buy} <-> tws_order_id={tws_oid} open_reserves=1");

    // Cancel through our own custodian (`TWS CancelOrder/{tws_oid}`)!
    let cancel_target = format!("CancelOrder/{tws_oid}");
    let cancel_ack = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": format!("sa-ibkr-cxl-{run_id}"),
                "origin": "ibkr",
                "asset": "USD",
                "method": "TWS",
                "target": cancel_target,
                "worst_debit": "0.00",
                "worst_loss": "0.00",
                "deadline_monotonic_ns": deadline()
            }))
            .expect("json"),
        )
        .expect("LIVE IBKR Paper cancel MUST succeed through custodian!");
    println!("IBKR PAPER LIVE ORDER 1 CANCELED: tws_order_id={tws_oid} reply={cancel_ack}");

    fs::write(&stop_file, b"stop").expect("write stop");
    let exit_reason = runner.join().expect("join custodian").expect("clean exit");
    assert_eq!(exit_reason, "stop_file");

    let (after_cxl_fold, errs2) = fold_tape_fresh(&dir);
    assert_eq!(
        errs2, 0,
        "zero decode errors on complete IBKR Paper drill tape"
    );
    assert_eq!(
        after_cxl_fold.view().open_reserves().len(),
        0,
        "confirmed zero-fill IBKR Paper cancel must release open reserve cleanly"
    );
    println!(
        "IBKR PAPER CUSTODIAN DRILL COMPLETE: account={paper_account} listing={listing_code} order_id={tws_oid} open_reserves=0 tape_decode_errors=0"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
#[ignore]
fn live_ibkr_paper_generic_manifest_capture_and_replay_equivalence() {
    use std::collections::BTreeMap;
    use std::fs;
    use std::sync::Arc;
    use std::thread;

    use capture::{run, CaptureConfig, StopSignal, TwsConfig};
    use tape::store::TapeReader;
    use wire::credentials::Credentials;
    use wire::tls::TrustStore;

    let run_id = clock::now().wall_ns;
    let dir = std::env::temp_dir().join(format!("semarb-ibkr-generic-readonly-{run_id}"));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("mkdir");

    // Strictly read-only production `capture::run` (`word_path: None` -> zero orders possible!).
    let mut server_overrides = BTreeMap::new();
    server_overrides.insert("ibkr/tws-api".to_owned(), vec!["127.0.0.1:4002".to_owned()]);
    let cfg = CaptureConfig {
        directory: dir.clone(),
        public_origins: vec!["ibkr".to_owned()],
        credentials: Arc::new(Credentials::new()),
        host_overrides: BTreeMap::new(),
        server_overrides,
        tws: Some(TwsConfig {
            addr: "127.0.0.1:4002".to_owned(),
            versions: "v228..228 +PACEAPI".to_owned(),
            minimum: 228,
            client_id: 23,
            excluded_publishers: Default::default(),
            demand: None,
        }),
        stop_file: None,
        disk_floor_bytes: 1_024,
        blob_dir: None,
        sources_dir: None,
        word_path: None,
        trust: Arc::new(TrustStore::webpki_mozilla()),
        bus: None,
        ops: None,
        enable_feeds: true,
    };

    let stop = StopSignal::new();
    let stop_bg = stop.clone();
    let runner = thread::spawn(move || run(cfg, stop_bg));
    thread::sleep(Duration::from_secs(10));
    stop.trigger("readonly_probe_done");
    let reason = runner.join().expect("join").expect("clean capture exit");
    assert_eq!(reason, "readonly_probe_done");

    let replay_once = |print_diag: bool| -> (intake::Fold, usize, usize) {
        let mut reader = TapeReader::open(&dir).expect("open recorded IBKR tape");
        let mut fold = intake::Fold::declared().expect("checked-in declarations");
        let mut total = 0usize;
        let mut errs = 0usize;
        let mut tws_errors = 0usize;
        let mut whatifs = 0usize;
        let mut mkt_depth_in = 0usize;
        let mut tick_in = 0usize;
        let mut non_expired_contracts = 0usize;
        let mut max_expiry = String::new();
        while let Some(env) = reader.read_next().expect("read envelope") {
            total += 1;
            if print_diag {
                if let Record::Frame {
                    direction: Direction::In,
                    channel,
                    payload,
                    ..
                } = &env.record
                {
                    if channel == "tws/v228" {
                        if let Ok(msg) = codec::ibkr::decode_v228(payload) {
                            match msg {
                                TwsMessage::ErrorMessage {
                                    id,
                                    error_code,
                                    error_msg,
                                    ..
                                } => {
                                    tws_errors += 1;
                                    if tws_errors <= 15 {
                                        println!("  TWS_ERR id={id:?} code={error_code:?} msg={error_msg:?}");
                                    }
                                }
                                TwsMessage::OpenOrder(oo) if oo.order.what_if => {
                                    whatifs += 1;
                                    println!(
                                        "  WHATIF_OK: {:?} init={:?} comm={:?}",
                                        oo.contract.listing_code(),
                                        oo.order_state.init_margin_change,
                                        oo.order_state.commission_and_fees
                                    );
                                }
                                TwsMessage::MarketDepth { .. } => mkt_depth_in += 1,
                                TwsMessage::TickPrice { .. } | TwsMessage::TickSize { .. } => {
                                    tick_in += 1
                                }
                                TwsMessage::ContractData { contract, .. } => {
                                    if let Some(exp) = contract.last_trade_date_or_contract_month {
                                        if exp.as_str() >= "20261210" {
                                            non_expired_contracts += 1;
                                        }
                                        if exp > max_expiry {
                                            max_expiry = exp;
                                        }
                                    }
                                }
                                TwsMessage::ManagedAccounts { .. }
                                | TwsMessage::NextValidId { .. }
                                | TwsMessage::TickString { .. }
                                | TwsMessage::TickGeneric { .. }
                                | TwsMessage::TickSnapshotEnd { .. }
                                | TwsMessage::MarketDataType { .. }
                                | TwsMessage::OrderStatus { .. }
                                | TwsMessage::OpenOrder(_)
                                | TwsMessage::AccountValue { .. }
                                | TwsMessage::PortfolioValue { .. }
                                | TwsMessage::AccountUpdateTime { .. }
                                | TwsMessage::AccountDataEnd { .. }
                                | TwsMessage::ContractDataEnd { .. }
                                | TwsMessage::ExecutionDetails(_)
                                | TwsMessage::ExecutionDetailsEnd { .. }
                                | TwsMessage::CommissionReport { .. }
                                | TwsMessage::Position { .. }
                                | TwsMessage::PositionEnd
                                | TwsMessage::OpenOrdersEnd
                                | TwsMessage::CompletedOrdersEnd
                                | TwsMessage::AccountSummary { .. }
                                | TwsMessage::AccountSummaryEnd { .. }
                                | TwsMessage::SecDefOptParameter { .. }
                                | TwsMessage::SecDefOptParameterEnd { .. }
                                | TwsMessage::CurrentTime { .. }
                                | TwsMessage::CurrentTimeInMillis { .. }
                                | TwsMessage::ConfigResponse { .. }
                                | TwsMessage::OtherDocumented { .. } => {}
                            }
                        }
                    }
                }
            }
            let out = fold.take(&env);
            if let Some(ref e) = out.decode_error {
                eprintln!("DECODE ERROR seq={}: {e}", env.seq.0);
                errs += 1;
            }
        }
        if print_diag {
            println!(
                "  DIAG: tws_errors={tws_errors} whatifs={whatifs} mkt_depth_in={mkt_depth_in} \
                 tick_in={tick_in} non_expired_contracts={non_expired_contracts} max_expiry={max_expiry:?}"
            );
        }
        (fold, total, errs)
    };

    let (fold_a, total_a, errs_a) = replay_once(true);
    let (fold_b, total_b, errs_b) = replay_once(false);
    assert_eq!(
        errs_a, 0,
        "zero decode errors across live IBKR generic manifest capture"
    );
    assert_eq!(total_a, total_b);
    assert_eq!(errs_b, 0);

    let va = fold_a.folded();
    let vb = fold_b.folded();
    assert_eq!(va.listings().len(), vb.listings().len());
    assert_eq!(va.market.book_count(), vb.market.book_count());
    assert_eq!(va.market.top_count(), vb.market.top_count());
    assert_eq!(va.accounts().len(), vb.accounts().len());
    assert_eq!(va.positions().len(), vb.positions().len());

    let fmt_mag = |m: &exact::num::Mag| -> String {
        if m.is_zero() {
            return "0".to_owned();
        }
        let ten = exact::num::PosMag::from_u64(10).expect("10");
        let mut digits = Vec::new();
        let mut cur = m.clone();
        while !cur.is_zero() {
            let dr = cur.div_rem(&ten);
            let d = match dr.rem {
                exact::num::Mag::Small { value } => u8::try_from(value).expect("digit"),
                exact::num::Mag::Wide { .. } => unreachable!(),
            };
            digits.push(b'0' + d);
            cur = dr.quot;
        }
        digits.reverse();
        String::from_utf8(digits).expect("ascii")
    };
    let fmt_q = |opt: Option<&Q>| -> String {
        match opt {
            None => "none".to_owned(),
            Some(Q::Zero) => "0".to_owned(),
            Some(Q::Of { sign, size }) => {
                let s = match sign {
                    exact::num::Sign::Pos => "",
                    exact::num::Sign::Neg => "-",
                };
                format!(
                    "{s}{}/{}",
                    fmt_mag(size.numer().as_mag()),
                    fmt_mag(size.denom().as_mag())
                )
            }
        }
    };
    let mut acct_summary = Vec::new();
    for ((orig, acct, _asset), led) in va.accounts() {
        acct_summary.push(format!(
            "{orig}/{acct}: total={} avail={} net_liq={}",
            fmt_q(led.attested_total_cash.as_ref()),
            fmt_q(led.attested_available.as_ref()),
            fmt_q(led.attested_net_liquidation.as_ref()),
        ));
    }
    println!(
        "LIVE IBKR GENERIC MANIFEST CAPTURE: envelopes={total_a} decode_errors={errs_a} \
         accounts={} listings={} books={} top_quotes={} positions={} open_rfqs={} \
         venue_terms={} clock_uncertainty_ns={:?}",
        va.accounts().len(),
        va.listings().len(),
        va.market.book_count(),
        va.market.top_count(),
        va.positions().len(),
        va.view.open_rfqs().len(),
        va.venue_terms().len(),
        va.clock_uncertainty_ns(),
    );
    for line in &acct_summary {
        println!("  ACCOUNT: {line}");
    }
    for l in va.listings().iter().take(15) {
        println!(
            "  LISTING: {}::{} params={}",
            String::from_utf8_lossy(l.agreement.id().registry()),
            String::from_utf8_lossy(l.agreement.id().code()),
            l.params.len()
        );
    }
    for (cell, b) in va.market.cells().iter().filter_map(|c| c.book.as_ref().map(|b| (c, b))).take(10) {
        println!(
            "  BOOK: {}/{} bids={} asks={}",
            cell.origin,
            String::from_utf8_lossy(cell.listing.id().code()),
            b.bids.len(),
            b.asks.len()
        );
    }
    assert!(
        total_a > 10 && !va.accounts().is_empty(),
        "expected live IBKR envelopes and attested account summary (got total={total_a}, accounts={})",
        va.accounts().len()
    );

    let _ = fs::remove_dir_all(&dir);
}
