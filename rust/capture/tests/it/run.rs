//! Unarmed capture and real-data wire controls. The loopback order drills run in the library
//! test binary, the only build that accepts `localhost` as an order destination.

use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::path::PathBuf;
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use capture::{run, CaptureConfig, StopSignal};
use rcgen::{generate_simple_self_signed, CertifiedKey};
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use rustls::{ServerConfig, ServerConnection, StreamOwned};
use serde_json::json;

use wire::credentials::Credentials;
use wire::http1::HttpConnection;
use wire::tls::TrustStore;

fn scratch(label: &str) -> PathBuf {
    PathBuf::from("/tmp").join(format!(
        "sa-cap-{label}-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns % 1_000_000
    ))
}

#[test]
fn streaming_tls_http_aborts_under_one_second_on_stop() {
    let CertifiedKey { cert, signing_key } =
        generate_simple_self_signed(vec!["localhost".to_owned()]).expect("cert");
    let cert_der = CertificateDer::from(cert.der().to_vec());
    let key_der = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(signing_key.serialize_der()));
    let server_cfg = Arc::new(
        ServerConfig::builder()
            .with_no_client_auth()
            .with_single_cert(vec![cert_der.clone()], key_der)
            .expect("server tls"),
    );
    let trust = TrustStore::from_der_roots(&[cert.der().to_vec()]).expect("trust");

    let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
    let port = listener.local_addr().expect("addr").port();
    let server = thread::spawn(move || {
        if let Ok((stream, _)) = listener.accept() {
            let conn = ServerConnection::new(server_cfg).expect("server conn");
            let mut tls = StreamOwned::new(conn, stream);
            let mut req = [0u8; 512];
            let _ = tls.read(&mut req);
            let _ = tls
                .write_all(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n");
            let _ = tls.flush();
            thread::sleep(Duration::from_secs(20));
        }
    });

    let stop = StopSignal::new();
    let stop_trigger = stop.clone();
    let client = thread::spawn(move || {
        let mut conn = HttpConnection::connect(
            "localhost",
            port,
            &trust,
            Duration::from_secs(5),
            Some(Duration::from_secs(30)),
        )
        .expect("connect");
        let _guard = stop.register(conn.shutdown_handle().expect("handle"));
        let res = conn.request("GET", "/stream", &[], None, stop.flag());
        assert!(res.is_err(), "active streaming read must abort on stop");
    });

    thread::sleep(Duration::from_millis(150));
    let t0 = Instant::now();
    stop_trigger.trigger("stop_file");
    client.join().expect("client join");
    let elapsed = t0.elapsed();
    assert!(
        elapsed < Duration::from_secs(1),
        "clean stop took {elapsed:?}, expected <1s"
    );
    drop(server);
}

#[test]
fn a_word_given_for_another_tape_opens_no_submission_socket() {
    let dir = scratch("word-unpinned");
    fs::create_dir_all(&dir).expect("mkdir");
    let word_file = dir.join("word.json");
    fs::write(
        &word_file,
        serde_json::to_vec(&json!({
            "said": "Test",
            "at": "2026-12-09T22:00:00Z",
            "given_in": "test",
            "acting": ["kalshi"],
            "tape": vec![7u8; 32]
        }))
        .expect("json"),
    )
    .expect("write word");
    let cfg = || CaptureConfig {
        directory: dir.clone(),
        public_origins: Vec::new(),
        credentials: Arc::new(Credentials::new()),
        host_overrides: BTreeMap::new(),
        server_overrides: BTreeMap::new(),
        tws: None,
        stop_file: None,
        disk_floor_bytes: 1024,
        blob_dir: None,
        sources_dir: None,
        word_path: Some(dir.join("word.json")),
        trust: Arc::new(TrustStore::webpki_mozilla()),
        bus: None,
        ops: None,
        enable_feeds: false,
    };
    let err = run(cfg(), StopSignal::new()).expect_err("this tape's first envelope has another digest");
    assert_eq!(err, "the word was given for another custody tape");
    assert!(!dir.join(tape::submission::SOCKET_NAME).exists());
    // That refused run began the tape. A word that names no tape is for a tape its own run
    // begins, so a later run with such a word is refused on this one as well.
    fs::write(
        &word_file,
        serde_json::to_vec(&json!({
            "said": "Test", "at": "2026-12-09T22:00:00Z", "given_in": "test", "acting": ["kalshi"]
        }))
        .expect("json"),
    )
    .expect("write word");
    let err = run(cfg(), StopSignal::new()).expect_err("the tape was begun by an earlier run");
    assert_eq!(err, "a word that names no tape holds only on a tape this run began");
    assert!(!dir.join(tape::submission::SOCKET_NAME).exists());
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn c1_wire_order_bounds_real_pmus_buy_short_coinbase_kalshi_and_declarative_venues() {
    use capture::orders::recompute_wire_order_bounds_with_view;
    use exact::decimal::{read as read_decimal, Exponents};
    use exact::num::Cmp;

    let q_dec = |s: &str| read_decimal(s.as_bytes(), Exponents::None).expect("dec");

    // 1. REAL RECORDED PMUS `ORDER_INTENT_BUY_SHORT` fill directly from disk folded through
    //    `codec::pmus` -> `View` (populating real `orderPriceMinTickSize` and `minimumTradeQty`
    //    directly from the venue payload, zero hardcoded fallback defaults!):
    let pmus_bytes = evidence::read("20261205T073848Z/pmus/portfolio_activities_p001.json");
    let pmus_json: serde_json::Value = serde_json::from_slice(&pmus_bytes).expect("parse json");
    let mut view = view::Folded::default();
    let mut cut: u64 = 1;
    let mk_stamp = |c: u64| view::Stamp {
        wall_ns: 1_796_860_000_000_000_000 + c * 1_000_000,
        monotonic_ns: 1_000_000 + c * 1_000_000,
    };
    let sources_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    for ev in codec::terms::load_venue_terms_dir(&sources_dir).expect("load venue terms") {
        view.apply(
            0,
            view::Stamp {
                wall_ns: 0,
                monotonic_ns: 0,
            },
            &ev,
        );
    }
    for ev in codec::declared_frame("polymarket-us", "rest/activities", "pmus-acct", 1, &pmus_bytes)
        .expect("decode PMUS activities")
    {
        view.apply(cut, mk_stamp(cut), &ev);
        cut += 1;
    }
    for ev in codec::declared_frame("polymarket-us", 
        "rest/markets",
        "",
        1,
        br#"{"markets":[{"slug":"test-slug","orderPriceMinTickSize":0.01,"minimumTradeQty":0.01,"feeCoefficient":0.11,"bestBidQuote":{"value":"0.10","currency":"USD"}}]}"#,
    )
    .expect("decode pmus market")
    {
        view.apply(cut, mk_stamp(cut), &ev);
        cut += 1;
    }
    for ev in codec::declared_frame("kalshi", 
        "rest/series",
        "",
        1,
        br#"{"series":{"ticker":"KXTEN","fee_type":"quadratic","fee_multiplier":1}}"#,
    )
    .expect("decode kalshi series")
    {
        view.apply(cut, mk_stamp(cut), &ev);
        cut += 1;
    }
    for ev in codec::declared_frame("kalshi", 
        "rest/events",
        "",
        1,
        br#"{"events":[{"event_ticker":"KXTEN-EV","series_ticker":"KXTEN","markets":[{"ticker":"KXTEN","event_ticker":"KXTEN-EV","notional_value_dollars":"10.0000","fractional_trading_enabled":false,"price_ranges":[{"start":"0.0000","end":"10.0000","step":"0.0100"}]}]}]}"#,
    )
    .expect("decode kalshi market")
    {
        view.apply(cut, mk_stamp(cut), &ev);
        cut += 1;
    }
    for ev in codec::declared_frame("coinbase", 
        "rest/products",
        "",
        1,
        br#"{"products":[{"product_id":"BTC-USD","product_type":"SPOT","quote_currency_id":"USD","price_increment":"0.01","base_increment":"0.00000001","quote_increment":"0.01"}]}"#,
    )
    .expect("decode coinbase product")
    {
        view.apply(cut, mk_stamp(cut), &ev);
        cut += 1;
    }
    let cde_fixture: serde_json::Value = serde_json::from_slice(
        &fs::read(
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../../rows/evidence/fixtures/coinbase/rest_product_cde_future.json"),
        )
        .expect("read BIP-20DEC30-CDE fixture"),
    )
    .expect("parse CDE fixture");
    for ev in codec::declared_frame("coinbase", 
        "rest/product",
        "",
        1,
        &serde_json::to_vec(&cde_fixture["payload"]).expect("cde payload"),
    )
    .expect("decode CDE product")
    {
        view.apply(cut, mk_stamp(cut), &ev);
        cut += 1;
    }
    let tx_summary_fixture: serde_json::Value =
        serde_json::from_slice(
            &fs::read(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(
                "../../rows/evidence/fixtures/coinbase/account/rest_transaction_summary.json",
            ))
            .expect("read Coinbase transaction_summary fixture"),
        )
        .expect("parse tx summary");
    let mut publish_tier = |view: &mut view::Folded, summary: &serde_json::Value| {
        let receipt = cut;
        for ev in codec::declared_frame("coinbase", 
            "rest/transaction_summary",
            "cb-acct",
            1,
            &serde_json::to_vec(summary).unwrap(),
        )
        .expect("decode Coinbase fee_tier")
        {
            view.apply(cut, mk_stamp(cut), &ev);
            cut += 1;
        }
        receipt
    };
    publish_tier(&mut view, &tx_summary_fixture["payload"]);

    let real_order = pmus_json["activities"]
        .as_array()
        .expect("activities")
        .iter()
        .find_map(|a| {
            let ord = &a["trade"]["aggressorExecution"]["order"];
            if ord["id"].as_str() == Some("E44C11VG15PA") {
                Some(ord.clone())
            } else {
                None
            }
        })
        .expect("real recorded BUY_SHORT order E44C11VG15PA must exist");
    let (real_debit, real_loss) = recompute_wire_order_bounds_with_view(
        Some(&view),
        "polymarket-us",
        "pmus-acct",
        "POST",
        "/v1/orders",
        Some(&real_order),
    )
    .expect("real PMUS BUY_SHORT bounds");
    assert!(
        !matches!(real_debit.compare(&q_dec("1.13")), Cmp::Less),
        "BUY_SHORT bound must cover actual recorded $1.13 outlay"
    );
    assert!(
        matches!(real_debit.compare(&q_dec("1.50")), Cmp::Less),
        "BUY_SHORT at long price 0.64 must use 1-0.64=0.36, not 0.64"
    );
    assert!(real_debit == real_loss);

    let pmus = view
        .resolve_venue_terms(
            "polymarket-us",
            "pmus-acct",
            real_order["marketSlug"].as_str().unwrap(),
            None,
            &[("order_entry".into(), "api".into())],
            &view.current_utc().unwrap(),
        )
        .unwrap();
    for (condition, takes, rests) in [
        ("limit_ioc", true, false),
        ("limit_post_only", false, true),
        ("limit_gtc", true, true),
    ] {
        let mode = intake::admission::LimitMode::parse(condition).unwrap();
        let ids = pmus
            .reachable_term_ids(mode.immediate(), mode.post_only)
            .unwrap();
        let has = |id: &str| ids.iter().any(|s| s == id);
        assert_eq!(has("pmus.taker_fee_api_straight"), takes);
        assert_eq!(has("pmus.api_taker_rebate"), takes);
        assert_eq!(has("pmus.maker_fee_straight_tier1"), rests);
        assert!(has("pmus.order_fee_fold"));
        if takes && rests {
            assert_eq!(ids, pmus.term_ids_used);
        }
    }
    assert!(pmus.reachable_term_ids(true, true).is_err());

    // 1b. Zero fallback defaults: missing listing in View MUST be refused as acquisition gap!
    assert!(matches!(
        recompute_wire_order_bounds_with_view(
            Some(&view),
            "polymarket-us",
            "pmus-acct",
            "POST",
            "/v1/orders",
            Some(&json!({
                "marketSlug": "unseen-market-not-in-view",
                "intent": "ORDER_INTENT_BUY_LONG",
                "type": "ORDER_TYPE_LIMIT",
                "quantity": "10",
                "price": { "value": "0.50", "currency": "USD" }
            })),
        ),
        Err("missing_listing_terms")
    ));

    // 1c. Verifier Counterexample #1: PMUS `ORDER_INTENT_BUY_SHORT` at `price = 0.10, qty = 10`
    //     actually risks `10 * (1 - 0.10) + fee >= $9.06` (NOT `10 * 0.10 + fee = $1.20`!).
    let short_low_px = json!({
        "marketSlug": "test-slug",
        "intent": "ORDER_INTENT_BUY_SHORT",
        "type": "ORDER_TYPE_LIMIT",
        "quantity": "10",
        "price": { "value": "0.10", "currency": "USD" }
    });
    let (short_debit, _) = recompute_wire_order_bounds_with_view(
        Some(&view),
        "polymarket-us",
        "pmus-acct",
        "POST",
        "/v1/orders",
        Some(&short_low_px),
    )
    .expect("BUY_SHORT low price");
    assert!(
        !matches!(short_debit.compare(&q_dec("9.06")), Cmp::Less),
        "BUY_SHORT at price=0.10, qty=10 must reserve >= $9.06"
    );
    // PMUS market order MUST be rejected!
    let pmus_mkt = json!({
        "marketSlug": "test-slug",
        "intent": "ORDER_INTENT_BUY_LONG",
        "type": "ORDER_TYPE_MARKET",
        "quantity": "10",
        "price": { "value": "0.50", "currency": "USD" }
    });
    assert!(matches!(
        recompute_wire_order_bounds_with_view(
            Some(&view),
            "polymarket-us",
            "pmus-acct",
            "POST",
            "/v1/orders",
            Some(&pmus_mkt),
        ),
        Err("market_order_unbounded")
    ));

    // 2. Kalshi V2 enforcement: legacy v1 `/portfolio/orders` refused pre-send, missing V2 fields
    //    rejected, and View-derived `$10` binary ask reserves >= `$6`!
    assert!(matches!(
        recompute_wire_order_bounds_with_view(
            Some(&view),
            "kalshi",
            "k-acct",
            "POST",
            "/trade-api/v2/portfolio/orders",
            Some(&json!({
                "ticker": "KXTEN",
                "action": "buy",
                "side": "yes",
                "count_fp": "5.00",
                "yes_price_dollars": "0.5000"
            })),
        ),
        Err("endpoint_not_allowlisted")
    ));
    assert!(matches!(
        recompute_wire_order_bounds_with_view(
            Some(&view),
            "kalshi",
            "k-acct",
            "POST",
            "/trade-api/v2/portfolio/events/orders",
            Some(&json!({
                "ticker": "KXTEN",
                "side": "yes",
                "count": "5.00",
                "price": "0.5000",
                "time_in_force": "good_till_canceled",
                "self_trade_prevention_type": "taker_at_cross"
            })),
        ),
        Err("invalid_order_body_side")
    ));
    let (ten_dollar_debit, _) = recompute_wire_order_bounds_with_view(
        Some(&view),
        "kalshi",
        "k-acct",
        "POST",
        "/trade-api/v2/portfolio/events/orders",
        Some(&json!({
            "ticker": "KXTEN",
            "side": "ask",
            "count": "1.00",
            "price": "4.0000",
            "time_in_force": "good_till_canceled",
            "self_trade_prevention_type": "taker_at_cross"
        })),
    )
    .expect("$10 Kalshi contract from View");
    assert!(
        !matches!(ten_dollar_debit.compare(&q_dec("6.00")), Cmp::Less),
        "selling $10 binary at $4 must reserve >= $6"
    );

    // 3. Coinbase routed 100% through `#![no_std]` `exact::funding` using real `View` product +
    //    live `rest_transaction_summary.json` Intro fee_tier (0.009 taker):
    assert!(matches!(
        recompute_wire_order_bounds_with_view(
            Some(&view),
            "coinbase",
            "cb-acct",
            "POST",
            "/api/v3/brokerage/orders",
            Some(&json!({
                "product_id": "BTC-USD",
                "side": "BUY",
                "order_configuration": {
                    "market_market_ioc": { "base_size": "1" }
                }
            })),
        ),
        Err("market_order_unbounded")
    ));
    // Paid-in-full Coinbase Spot SELL nets quote commission directly from proceeds (`per_fill_netted`),
    // so selling 1 BTC at limit $1000 requires no artificial `max_fill_price` ceiling and bounds at $1000.
    let (cb_spot_sell, _) = recompute_wire_order_bounds_with_view(
        Some(&view),
        "coinbase",
        "cb-acct",
        "POST",
        "/api/v3/brokerage/orders",
        Some(&json!({
            "product_id": "BTC-USD",
            "side": "SELL",
            "order_configuration": {
                "limit_limit_gtc": { "base_size": "1", "limit_price": "1000" }
            }
        })),
    )
    .expect("netted Coinbase spot sell admits without max_fill_price");
    assert!(cb_spot_sell == q_dec("1000"));
    // Real Coinbase CDE perpetual short MUST be refused (no caller `declared_hard_loss_cap` bypass)!
    assert!(matches!(
        recompute_wire_order_bounds_with_view(
            Some(&view),
            "coinbase",
            "cb-acct",
            "POST",
            "/api/v3/brokerage/orders",
            Some(&json!({
                "product_id": "BIP-20DEC30-CDE",
                "side": "SELL",
                "max_fill_price": "120000",
                "declared_hard_loss_cap": "0.01",
                "order_configuration": {
                    "limit_limit_gtc": { "base_size": "1", "limit_price": "100000" }
                }
            })),
        ),
        Err("unbounded_short_derivative")
    ));
    // Real Coinbase `BIP-20DEC30-CDE` BUY respects `contract_size = 0.01`: 100 contracts deliver
    // 1 BTC, $50,000 at the limit, and each contract pays the 0.9% rate on its $500 ($4.50) plus
    // the exchange's $0.10 and the clearing house's $0.01: 100 * $4.61 = $461, so $50,461.
    let (cde_buy, _) = recompute_wire_order_bounds_with_view(
        Some(&view),
        "coinbase",
        "cb-acct",
        "POST",
        "/api/v3/brokerage/orders",
        Some(&json!({
            "product_id": "BIP-20DEC30-CDE",
            "side": "BUY",
            "order_configuration": {
                "limit_limit_gtc": { "base_size": "100", "limit_price": "50000" }
            }
        })),
    )
    .expect("BIP-20DEC30-CDE buy with real contract_size=0.01");
    assert!(cde_buy == q_dec("50461"));

    // Coinbase spot BUY uses live `fee_tier.taker_fee_rate = 0.009` (`1000 * 1.009 = $1009`):
    let (cb_buy, _) = recompute_wire_order_bounds_with_view(
        Some(&view),
        "coinbase",
        "cb-acct",
        "POST",
        "/api/v3/brokerage/orders",
        Some(&json!({
            "product_id": "BTC-USD",
            "side": "BUY",
            "order_configuration": {
                "limit_limit_gtc": { "base_size": "1", "limit_price": "1000" }
            }
        })),
    )
    .expect("coinbase buy");
    assert!(cb_buy == q_dec("1009"));

    let reserve = |view: &view::Folded, condition, in_quote: bool| {
        let mode = intake::admission::LimitMode::parse(condition)?;
        let kind = if mode.immediate() {
            "sor_limit_ioc"
        } else {
            "limit_limit_gtc"
        };
        let mut limit = if in_quote {
            json!({"quote_size": "1000", "limit_price": "1000"})
        } else {
            json!({"base_size": "1", "limit_price": "1000"})
        };
        if mode.post_only {
            limit["post_only"] = json!(true);
        }
        recompute_wire_order_bounds_with_view(
            Some(view),
            "coinbase",
            "cb-acct",
            "POST",
            "/api/v3/brokerage/orders",
            Some(&json!({
                "product_id": "BTC-USD",
                "side": "BUY",
                "order_configuration": { (kind): limit }
            })),
        )
    };
    for in_quote in [false, true] {
        assert!(reserve(&view, "limit_post_only", in_quote).unwrap().0 == q_dec("1005"));
    }
    assert!(reserve(&view, "limit_ioc", false).unwrap().0 == cb_buy);

    // Withdraw only the maker tier from the same account publication.
    let mut summary = tx_summary_fixture["payload"].clone();
    summary["fee_tier"]["maker_fee_rate"] = serde_json::Value::Null;
    let withdrawal = publish_tier(&mut view, &summary);
    assert!(view.account_terms_changed_since("coinbase", "cb-acct", withdrawal));
    let terms = view
        .resolve_venue_terms(
            "coinbase",
            "cb-acct",
            "BTC-USD",
            None,
            &[],
            &view.current_utc().unwrap(),
        )
        .unwrap();
    assert_eq!(terms.maker_error, Some("missing_account_fee_tier"));
    assert!(terms
        .reachable_term_ids(true, false)
        .unwrap()
        .iter()
        .all(|id| id != "coinbase.maker_fee_account_tier"));
    assert_eq!(
        terms.reachable_term_ids(false, false).unwrap_err(),
        "missing_account_fee_tier"
    );
    assert!(terms
        .term_ids_used
        .iter()
        .any(|s| s == "coinbase.maker_fee_account_tier"));
    for condition in ["limit_gtc", "limit_post_only"] {
        for in_quote in [false, true] {
            assert!(matches!(
                reserve(&view, condition, in_quote),
                Err("missing_account_fee_tier")
            ));
        }
    }
    assert!(reserve(&view, "limit_ioc", false).unwrap().0 == cb_buy);

    // Replace the tier with maker evidence alone. Both size representations
    // must reject every wire that can cross and preserve the exact maker debit.
    let mut summary = tx_summary_fixture["payload"].clone();
    summary["fee_tier"]["taker_fee_rate"] = serde_json::Value::Null;
    let withdrawal = publish_tier(&mut view, &summary);
    assert!(view.account_terms_changed_since("coinbase", "cb-acct", withdrawal));
    let terms = view
        .resolve_venue_terms(
            "coinbase",
            "cb-acct",
            "BTC-USD",
            None,
            &[],
            &view.current_utc().unwrap(),
        )
        .unwrap();
    assert!(matches!(terms.taker_fee, Err("missing_account_fee_tier")));
    assert!(terms.role_schedules(Some(view::TermRole::Taker)).is_empty());
    let maker_ids = terms.reachable_term_ids(false, true).unwrap();
    assert!(maker_ids.iter().any(|id| id == "coinbase.maker_fee_account_tier"));
    assert!(maker_ids.iter().all(|id| {
        terms.fee_term_roles.get(id) != Some(&view::TermRole::Taker)
    }));
    for in_quote in [false, true] {
        assert!(reserve(&view, "limit_post_only", in_quote).unwrap().0 == q_dec("1005"));
        for condition in ["limit_ioc", "limit_gtc"] {
            assert!(matches!(
                reserve(&view, condition, in_quote),
                Err("missing_account_fee_tier")
            ));
        }
    }

    publish_tier(&mut view, &tx_summary_fixture["payload"]);
    let repeated = publish_tier(&mut view, &tx_summary_fixture["payload"]);
    assert!(!view.account_terms_changed_since("coinbase", "cb-acct", repeated));
    assert!(reserve(&view, "limit_post_only", false).unwrap().0 == q_dec("1005"));
    assert!(reserve(&view, "limit_gtc", false).unwrap().0 == cb_buy);

    for id in ["pmus.taker_fee_api_straight", "pmus.api_taker_rebate"] {
        let mut tied = view.clone();
        let mut duplicate = view.venue_terms()[&("polymarket-us".into(), id.into())].clone();
        duplicate.id.push_str(".duplicate");
        tied.apply(cut, mk_stamp(cut), &view::Event::VenueTermDeclared(duplicate));
        let terms = tied.resolve_venue_terms(
            "polymarket-us",
            "pmus-acct",
            real_order["marketSlug"].as_str().unwrap(),
            None,
            &[("order_entry".into(), "api".into())],
            &tied.current_utc().unwrap(),
        ).unwrap();
        assert_eq!(terms.require_fees(true, false), Err("ambiguous_venue_terms"));
        assert_eq!(terms.require_fees(false, false), Err("ambiguous_venue_terms"));
        assert_eq!(terms.reachable_term_ids(false, true), pmus.reachable_term_ids(false, true));
        assert!(terms.maker_fee == pmus.maker_fee);
    }

    // 4. IBKR (now declared in rows/sources/ibkr.json) refuses non-allowlisted endpoints;
    //    genuinely unlisted venues whose wire format isn't declared MUST be refused (zero bypass):
    assert!(matches!(
        recompute_wire_order_bounds_with_view(
            Some(&view),
            "ibkr",
            "ibkr-acct",
            "POST",
            "/v1/orders",
            Some(&json!({ "symbol": "EC-SPX", "qty": "5" })),
        ),
        Err("endpoint_not_allowlisted")
    ));
    assert!(matches!(
        recompute_wire_order_bounds_with_view(
            Some(&view),
            "unlisted-venue",
            "acct",
            "POST",
            "/v1/orders",
            Some(&json!({ "symbol": "EC-SPX", "qty": "5" })),
        ),
        Err("unsupported_order_origin")
    ));
}
