//! Integration tests for `capture`:
//! 1. Immediate `<1s` clean stop while actively blocked reading a slow streaming TLS HTTP peer.
//! 2. Refusal of `--word` combined with `--retain-segments`.
//! 3. Stop-file clean shutdown, durable `Record::Began`/`Record::Word`/`Record::Stopped`,
//!    allowlist + funding + loss-room + non-positive + duplicate-id refusals, and tape replay of
//!    prior reserves across restart.

use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::path::PathBuf;
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use capture::{CaptureConfig, StopSignal, run};
use rcgen::{CertifiedKey, generate_simple_self_signed};
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use rustls::{ServerConfig, ServerConnection, StreamOwned};
use serde_json::json;
use tape::record::{DispatchStatus, Record};
use tape::store::{TapeConfig, TapeReader, TapeWriter};
use tape::submission::{SOCKET_NAME, Submitter};
use wire::credentials::Credentials;
use wire::http1::HttpConnection;
use wire::tls::TrustStore;

fn original_stamp(cut: u64, timestamp: &str) -> view::Stamp {
    let at = codec::num::parse_rfc3339("native-capture", timestamp)
        .expect("original native receipt UTC");
    let wall_ns = match at.ticks_ns() {
        exact::num::Int::Of {
            sign: exact::num::Sign::Pos,
            mag,
        } => match mag.as_mag() {
            exact::num::Mag::Small { value } => *value,
            exact::num::Mag::Wide { .. } => panic!("original receipt exceeds tape clock"),
        },
        exact::num::Int::Zero
        | exact::num::Int::Of {
            sign: exact::num::Sign::Neg,
            ..
        } => {
            panic!("expected positive original receipt UTC")
        }
    };
    view::Stamp {
        wall_ns,
        monotonic_ns: cut,
    }
}

/// Constructed issuer evidence for the loopback custodian. Production codec builds do not
/// include this channel. The bank instruction, posted amount, keeper snapshot and complete
/// inception/position assertion are separately represented so each can fail independently.
fn seed_conserved_drill_account(
    writer: &TapeWriter,
    balance_cut: tape::record::Seq,
    balance_payload: &[u8],
    amount: &str,
) {
    let balance_sha256 =
        String::from_utf8(view::source::sha256_digest(balance_payload).lower_hex()).expect("hex");
    writer
        .append(Record::Frame {
            stream_id: 1,
            origin: "loopback-test-issuer".to_owned(),
            channel: "complete-account".to_owned(),
            account: "drill-key".to_owned(),
            direction: tape::record::Direction::In,
            kind: 200,
            payload: serde_json::to_vec(&json!({
                "origin": "kalshi", "account": "drill-key", "from_account_opening": true,
                "all_cash_streams": true, "complete_position_inventory": [],
                "attestation_cut": balance_cut.0, "inventory_cut": balance_cut.0 + 1,
                "balance_sha256": balance_sha256,
                "payment_instruction": { "id": "loopback-initial-transfer", "amount": amount },
                "cash_posting": amount,
                "payment_term": "A completed transfer credits its signed instructed amount."
            }))
            .expect("fixture JSON"),
        })
        .expect("seed constructed conservation evidence");
}

fn seed_drill_book(writer: &TapeWriter, ticker: &str) {
    writer.append(Record::Frame { stream_id: 11, origin: "kalshi".to_owned(), channel: "ws/v2".to_owned(),
        account: String::new(), direction: tape::record::Direction::In, kind: 1,
        payload: serde_json::to_vec(&json!({"type":"orderbook_snapshot","sid":1,"seq":1,"msg":{
            "market_ticker":ticker,"yes_dollars_fp":[["0.49","1000.00"]],"no_dollars_fp":[["0.50","1000.00"]]
        }})).expect("book JSON"),
    }).expect("seed actual full liquidity");
}

#[test]
fn constructed_loopback_statement_requires_inception_scope_and_the_real_balance_source() {
    let dir = scratch("conservation-statement-control");
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("writer");
    let payload = br#"{"balance":5000,"balance_dollars":"50.0000"}"#.to_vec();
    let balance = writer
        .append(Record::Frame {
            stream_id: 1,
            origin: "kalshi".to_owned(),
            channel: "rest/balance".to_owned(),
            account: "drill-key".to_owned(),
            direction: tape::record::Direction::In,
            kind: 200,
            payload: payload.clone(),
        })
        .expect("balance");
    seed_conserved_drill_account(&writer, balance.seq, &payload, "50.0000");
    writer.close("control complete").expect("close");
    let mut reader = TapeReader::open(&dir).expect("reader");
    let mut records = Vec::new();
    while let Some(record) = reader.read_next().expect("record") {
        records.push(record);
    }
    for control in [
        "positive",
        "missing_inception",
        "wrong_balance_source",
        "wrong_keeper_posting",
    ] {
        let mut fold = intake::Fold::new();
        let mut errors = 0;
        for original in &records {
            let mut record = original.clone();
            if let Record::Frame {
                origin, payload, ..
            } = &mut record.record
            {
                if origin == "loopback-test-issuer" {
                    let mut statement: serde_json::Value =
                        serde_json::from_slice(payload).expect("statement");
                    match control {
                        "missing_inception" => {
                            statement
                                .as_object_mut()
                                .expect("object")
                                .remove("from_account_opening");
                        }
                        "wrong_balance_source" => {
                            statement["balance_sha256"] = json!("00".repeat(32))
                        }
                        "wrong_keeper_posting" => statement["cash_posting"] = json!("51"),
                        _ => {}
                    }
                    *payload = serde_json::to_vec(&statement).expect("statement");
                }
            }
            errors += usize::from(fold.take(&record).decode_error.is_some());
        }
        let admitted = exact::conservation::conservation_admits(
            &fold
                .view()
                .check_account_conservation("kalshi", "drill-key"),
        );
        assert_eq!(admitted, control == "positive", "{control}");
        assert_eq!(errors > 0, control == "missing_inception", "{control}");
    }
    let _ = fs::remove_dir_all(dir);
}

/// Read one HTTP/1.1 request (its head and its `Content-Length` body) from a loopback stream:
/// `(method, target, body)`, or `None` where the peer sent no complete request. A request with no
/// `Content-Length` has no body (RFC 9112 §6.3).
fn read_request<S: Read>(stream: &mut S) -> Option<(String, String, Vec<u8>)> {
    let mut buf = Vec::new();
    let mut chunk = [0u8; 4096];
    let head_end = loop {
        if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
            break pos + 4;
        }
        match stream.read(&mut chunk) {
            Ok(0) | Err(_) => return None,
            Ok(n) => buf.extend_from_slice(&chunk[..n]),
        }
    };
    let head = match std::str::from_utf8(&buf[..head_end]) {
        Ok(head) => head.to_owned(),
        Err(_) => return None,
    };
    let mut lines = head.split("\r\n");
    let mut request_line = lines.next()?.split(' ');
    let method = request_line.next()?.to_owned();
    let target = request_line.next()?.to_owned();
    let mut length = 0usize;
    for line in lines {
        if let Some((name, value)) = line.split_once(':') {
            if name.trim().eq_ignore_ascii_case("content-length") {
                length = match value.trim().parse() {
                    Ok(length) => length,
                    Err(_) => return None,
                };
            }
        }
    }
    while buf.len() < head_end + length {
        match stream.read(&mut chunk) {
            Ok(0) | Err(_) => return None,
            Ok(n) => buf.extend_from_slice(&chunk[..n]),
        }
    }
    Some((method, target, buf[head_end..head_end + length].to_vec()))
}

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
fn word_combined_with_retain_segments_is_strictly_refused() {
    let dir = scratch("word-retain");
    fs::create_dir_all(&dir).expect("mkdir");
    let word_file = dir.join("word.json");
    fs::write(
        &word_file,
        serde_json::to_vec(&json!({
            "said": "Test",
            "at": "2026-12-09T22:00:00Z",
            "given_in": "test",
            "bound": { "asset": { "registry": "asset", "code": "USD" }, "loss": "25.00" },
            "acting": ["kalshi"]
        }))
        .expect("json"),
    )
    .expect("write word");
    let cfg = CaptureConfig {
        directory: dir.clone(),
        public_origins: Vec::new(),
        credentials: Arc::new(Credentials::new()),
        host_overrides: BTreeMap::new(),
        server_overrides: BTreeMap::new(),
        tws: None,
        stop_file: None,
        disk_floor_bytes: 1_024,
        retain_closed_segments: Some(4),
        archive_dir: None,
        blob_dir: None,
        word_path: Some(word_file),
        trust: Arc::new(TrustStore::webpki_mozilla()),
        enable_feeds: false,
    };
    let err = run(cfg, StopSignal::new()).expect_err("must refuse --word + --retain-segments");
    assert_eq!(
        err,
        "cannot combine --word with --retain-segments: trading tapes must retain full exposure history"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn custodian_replays_prior_reserves_enforces_allowlist_and_closes_cleanly() {
    let dir = scratch("word-stop");
    fs::create_dir_all(&dir).expect("mkdir");
    let stop_file = dir.join("stop");
    let word_file = dir.join("word.json");
    fs::write(
        &word_file,
        serde_json::to_vec(&json!({
            "said": "Test bound",
            "at": "2026-12-09T22:00:00Z",
            "given_in": "test",
            "bound": { "asset": { "registry": "asset", "code": "USD" }, "loss": "25.00" },
            "acting": ["kalshi"]
        }))
        .expect("json"),
    )
    .expect("write word");

    // Pre-seed the tape with a prior run's Word + WireUncertain 20 USD order so startup replay
    // must recover the existing 20 USD exposure (leaving only 5 USD room on the $25 word!).
    {
        let w = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("seed open");
        w.append_durable(Record::Word {
            said: "Prior run".to_owned(),
            at: "2026-12-09T21:00:00Z".to_owned(),
            given_in: "test".to_owned(),
            bound_asset: "USD".to_owned(),
            bound_loss: "25.00".to_owned(),
            acting: vec!["kalshi".to_owned()],
        })
        .expect("seed word");
        w.append_durable(Record::OrderIntent {
            client_order_id: "prior-ord".to_owned(),
            origin: "kalshi".to_owned(),
            account: String::new(),
            asset: "USD".to_owned(),
            worst_debit: "20.00".to_owned(),
            worst_loss: "20.00".to_owned(),
            deadline_monotonic_ns: 1,
            payload: b"{}".to_vec(),
        })
        .expect("seed intent");
        w.append_durable(Record::OrderOutcome {
            client_order_id: "prior-ord".to_owned(),
            origin: "kalshi".to_owned(),
            account: String::new(),
            status: DispatchStatus::WireUncertain,
            detail: "prior timeout".to_owned(),
        })
        .expect("seed outcome");
        w.append(Record::Frame {
            stream_id: 1,
            origin: "kalshi".to_owned(),
            channel: "rest/series".to_owned(),
            account: String::new(),
            direction: tape::record::Direction::In,
            kind: 200,
            payload: br#"{"series":{"ticker":"KXTEST","fee_type":"quadratic","fee_multiplier":1}}"#
                .to_vec(),
        })
        .expect("seed KXTEST series");
        w.append(Record::Frame {
            stream_id: 1,
            origin: "kalshi".to_owned(),
            channel: "rest/events".to_owned(),
            account: String::new(),
            direction: tape::record::Direction::In,
            kind: 200,
            payload: br#"{"events":[{"event_ticker":"KXTEST-EV","series_ticker":"KXTEST","markets":[{"ticker":"KXTEST","event_ticker":"KXTEST-EV","notional_value_dollars":"1.0000","fractional_trading_enabled":true,"price_ranges":[{"start":"0.0000","end":"1.0000","step":"0.0100"}]}]}]}"#.to_vec(),
        })
        .expect("seed KXTEST market terms");
        w.close("prior stop").expect("seed close");
    }

    let cfg = CaptureConfig {
        directory: dir.clone(),
        public_origins: Vec::new(),
        credentials: Arc::new(Credentials::new()),
        host_overrides: BTreeMap::new(),
        server_overrides: BTreeMap::new(),
        tws: None,
        stop_file: Some(stop_file.clone()),
        disk_floor_bytes: 1_024,
        retain_closed_segments: None,
        archive_dir: None,
        blob_dir: None,
        word_path: Some(word_file),
        trust: Arc::new(TrustStore::webpki_mozilla()),
        enable_feeds: false,
    };
    let stop = StopSignal::new();
    let runner = thread::spawn(move || run(cfg, stop));

    let sock = dir.join(SOCKET_NAME);
    for _ in 0..40 {
        if sock.exists() {
            break;
        }
        thread::sleep(Duration::from_millis(25));
    }
    assert!(sock.exists(), "order submission socket did not bind");

    let submitter = Submitter::new(&dir);
    let now_mono = tape::clock::now().monotonic_ns;

    // 1. Order for 6 USD exceeds remaining 5 USD room after replaying prior-ord (20/25)!
    let r1 = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": "ord-1",
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/events/orders",
                "worst_debit": "6.00",
                "worst_loss": "6.00",
                "deadline_monotonic_ns": now_mono + 60_000_000_000u64,
                "body": {
                    "client_order_id": "ord-1",
                    "ticker": "KXTEST",
                    "side": "bid",
                    "count": "10.00",
                    "price": "0.5000",
                    "time_in_force": "good_till_canceled",
                    "self_trade_prevention_type": "taker_at_cross"
                }
            }))
            .expect("json"),
        )
        .expect_err("ord-1 must be refused");
    assert_eq!(
        r1.to_string(),
        "submission refused: word_loss_room_exceeded"
    );

    // 2. Non-allowlisted withdrawal endpoint MUST be refused
    let r_wd = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": "ord-wd",
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/withdrawals",
                "worst_debit": "1.00",
                "worst_loss": "1.00",
                "deadline_monotonic_ns": now_mono + 60_000_000_000u64
            }))
            .expect("json"),
        )
        .expect_err("ord-wd must be refused");
    assert_eq!(
        r_wd.to_string(),
        "submission refused: endpoint_not_allowlisted"
    );

    // 3. Duplicate client_order_id from prior run MUST be refused AND MUST NOT release `prior-ord`'s
    //    live $20.00 reserve!
    let r_dup = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": "prior-ord",
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/events/orders",
                "worst_debit": "1.00",
                "worst_loss": "1.00",
                "deadline_monotonic_ns": now_mono + 60_000_000_000u64,
                "body": {
                    "client_order_id": "prior-ord",
                    "ticker": "KXTEST",
                    "side": "bid",
                    "count": "1.00",
                    "price": "0.5000",
                    "time_in_force": "good_till_canceled",
                    "self_trade_prevention_type": "taker_at_cross"
                }
            }))
            .expect("json"),
        )
        .expect_err("dup must be refused");
    assert_eq!(
        r_dup.to_string(),
        "submission refused: duplicate_client_order_id"
    );

    // 3b. Adversarial check: after duplicate `prior-ord` refusal, a fresh $6.00 order MUST STILL
    //     fail `word_loss_room_exceeded` (proving `prior-ord`'s $20 reserve was NOT wiped!).
    let r_still_held = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": "ord-after-dup",
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/events/orders",
                "worst_debit": "6.00",
                "worst_loss": "6.00",
                "deadline_monotonic_ns": now_mono + 60_000_000_000u64,
                "body": {
                    "client_order_id": "ord-after-dup",
                    "ticker": "KXTEST",
                    "side": "bid",
                    "count": "10.00",
                    "price": "0.5000",
                    "time_in_force": "good_till_canceled",
                    "self_trade_prevention_type": "taker_at_cross"
                }
            }))
            .expect("json"),
        )
        .expect_err("prior-ord reserve must stay intact after duplicate refusal");
    assert_eq!(
        r_still_held.to_string(),
        "submission refused: word_loss_room_exceeded"
    );

    // 3c. Adversarial wire-body tamper: caller declares $1.00 debit on a wire body that actually
    //     buys 10 contracts at $0.50 ($5.20 worst debit) -> MUST be refused at custody boundary!
    let r_tamper = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": "ord-tamper",
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/events/orders",
                "worst_debit": "1.00",
                "worst_loss": "1.00",
                "deadline_monotonic_ns": now_mono + 60_000_000_000u64,
                "body": {
                    "client_order_id": "ord-tamper",
                    "ticker": "KXTEST",
                    "side": "bid",
                    "count": "10.00",
                    "price": "0.5000",
                    "time_in_force": "good_till_canceled",
                    "self_trade_prevention_type": "taker_at_cross"
                }
            }))
            .expect("json"),
        )
        .expect_err("tampered low worst_debit vs body must be refused");
    assert_eq!(
        r_tamper.to_string(),
        "submission refused: declared_bound_below_wire_body"
    );

    // 4. Negative debit MUST be refused
    let r_neg = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": "ord-neg",
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/events/orders",
                "worst_debit": "-1.00",
                "worst_loss": "1.00",
                "deadline_monotonic_ns": now_mono + 60_000_000_000u64
            }))
            .expect("json"),
        )
        .expect_err("neg must be refused");
    assert_eq!(
        r_neg.to_string(),
        "submission refused: non_positive_debit_or_loss"
    );

    // 5. Valid 5 USD order within remaining loss room fails on unproven balance
    let r2 = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": "ord-2",
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/events/orders",
                "worst_debit": "5.00",
                "worst_loss": "5.00",
                "deadline_monotonic_ns": now_mono + 60_000_000_000u64,
                "body": {
                    "client_order_id": "ord-2",
                    "ticker": "KXTEST",
                    "side": "bid",
                    "count": "8.00",
                    "price": "0.5000",
                    "time_in_force": "good_till_canceled",
                    "self_trade_prevention_type": "taker_at_cross"
                }
            }))
            .expect("json"),
        )
        .expect_err("ord-2 must be refused");
    assert_eq!(r2.to_string(), "submission refused: balance_unproven");

    let t0 = Instant::now();
    fs::write(&stop_file, b"stop").expect("write stop");
    let reason = runner.join().expect("join").expect("clean run");
    assert_eq!(reason, "stop_file");
    assert!(t0.elapsed() < Duration::from_secs(2));

    // Verify Record::Began, durable Record::Word, PreSendRefused outcomes, and Record::Stopped
    let mut reader = TapeReader::open(&dir).expect("open reader");
    let mut saw_began = false;
    let mut saw_word = false;
    let mut saw_stopped = false;
    let mut ord1_refusal = None;
    let mut ord2_refusal = None;
    while let Some(env) = reader.read_next().expect("read") {
        match env.record {
            Record::Began { .. } => saw_began = true,
            Record::Word { .. } => saw_word = true,
            Record::Stopped { reason } if reason == "stop_file" => saw_stopped = true,
            Record::OrderOutcome {
                client_order_id,
                status: DispatchStatus::PreSendRefused,
                detail,
                ..
            } if client_order_id == "ord-1" => ord1_refusal = Some(detail),
            Record::OrderOutcome {
                client_order_id,
                status: DispatchStatus::PreSendRefused,
                detail,
                ..
            } if client_order_id == "ord-2" => ord2_refusal = Some(detail),
            Record::Frame { .. }
            | Record::OrderIntent { .. }
            | Record::OrderOutcome { .. }
            | Record::Forecast { .. }
            | Record::Stopped { .. }
            | Record::DecisionEntropy { .. }
            | Record::PolicyCommitment { .. }
            | Record::EconomicDecision { .. } => {}
        }
    }
    assert!(saw_began);
    assert!(saw_word);
    assert!(saw_stopped);
    assert_eq!(ord1_refusal.as_deref(), Some("word_loss_room_exceeded"));
    assert_eq!(ord2_refusal.as_deref(), Some("balance_unproven"));
    let _ = fs::remove_dir_all(&dir);
}

/// Track C3 end-to-end loopback fault-injection order-boundary drill against a local TLS mock
/// exchange with real Ed25519 signing, `F_FULLFSYNC` WAL, pre-write deadline check, and restart
/// tape replay:
/// 1. Accepted order (`HTTP 201`) -> `OrderIntent` committed before wire write, `Accepted` logged,
///    reserve held;
/// 2. Venue rejection (`HTTP 400`) -> `VenueRejected` logged AND reserve released cleanly;
/// 3. Pre-write deadline expiry during slow TLS server handshake -> `PreSendRefused`, zero bytes
///    written to the wire;
/// 4. Mid-flight disconnect after socket write -> `WireUncertain` logged AND reserve retained;
/// 5. Partial fill + terminal cancel (`OrderState { terminal: true, filled > 0 }`) -> `--word`
///    preserves unresolved filled worst-loss across terminal cancel;
/// 6. Restart + full tape replay -> cumulative exposure persists across restart, refusing any
///    order exceeding the remaining `--word` bound, with zero cash reconciliation drift.
#[test]
fn loopback_order_boundary_fault_injection_drill() {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

    let dir = scratch("loopback-drill");
    fs::create_dir_all(&dir).expect("mkdir");
    let stop_file = dir.join("stop");
    let word_file = dir.join("word.json");
    fs::write(
        &word_file,
        serde_json::to_vec(&json!({
            "said": "Loopback drill",
            "at": "2026-12-10T00:00:00Z",
            "given_in": "drill",
            "bound": { "asset": { "registry": "asset", "code": "USD" }, "loss": "20.00" },
            "acting": ["kalshi"]
        }))
        .expect("json"),
    )
    .expect("write word");

    // Pre-seed tape with attested $50.00 Kalshi balance AND real `KXDRILL` market terms so
    // funding admission and zero-fallback listing lookup pass cleanly.
    {
        let w = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("seed open");
        let balance_payload = br#"{"balance":5000,"balance_dollars":"50.0000"}"#.to_vec();
        let balance_cut = w
            .append(Record::Frame {
                stream_id: 1,
                origin: "kalshi".to_owned(),
                channel: "rest/balance".to_owned(),
                account: "drill-key".to_owned(),
                direction: tape::record::Direction::In,
                kind: 200,
                payload: balance_payload.clone(),
            })
            .expect("seed balance");
        seed_conserved_drill_account(&w, balance_cut.seq, &balance_payload, "50.0000");
        w.append(Record::Frame {
            stream_id: 1,
            origin: "kalshi".to_owned(),
            channel: "rest/series".to_owned(),
            account: String::new(),
            direction: tape::record::Direction::In,
            kind: 200,
            payload:
                br#"{"series":{"ticker":"KXDRILL","fee_type":"quadratic","fee_multiplier":1}}"#
                    .to_vec(),
        })
        .expect("seed series");
        w.append(Record::Frame {
            stream_id: 1,
            origin: "kalshi".to_owned(),
            channel: "rest/events".to_owned(),
            account: String::new(),
            direction: tape::record::Direction::In,
            kind: 200,
            payload: br#"{"events":[{"event_ticker":"KXDRILL-EV","series_ticker":"KXDRILL","markets":[{"ticker":"KXDRILL","event_ticker":"KXDRILL-EV","notional_value_dollars":"1.0000","fractional_trading_enabled":true,"price_ranges":[{"start":"0.0000","end":"1.0000","step":"0.0100"}]}]}]}"#.to_vec(),
        })
        .expect("seed market terms");
        seed_drill_book(&w, "KXDRILL");
        w.close("seed").expect("seed close");
    }

    // Generate self-signed TLS cert for `localhost` and a real Ed25519 signing key.
    let CertifiedKey { cert, signing_key } =
        generate_simple_self_signed(vec!["localhost".to_owned()]).expect("cert");
    let cert_der = CertificateDer::from(cert.der().to_vec());
    let key_der = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(signing_key.serialize_der()));
    let server_cfg = Arc::new(
        ServerConfig::builder()
            .with_no_client_auth()
            .with_single_cert(vec![cert_der], key_der)
            .expect("server tls"),
    );
    let trust = Arc::new(TrustStore::from_der_roots(&[cert.der().to_vec()]).expect("trust"));

    // 32-byte deterministic Ed25519 seed encoded in base64 (accepted by PrivateKey::parse_auto).
    let ed_seed_b64 = "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=";
    let mut creds = Credentials::new();
    creds
        .add_origin("kalshi", "drill-key", ed_seed_b64)
        .expect("add kalshi creds");
    let creds = Arc::new(creds);

    let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
    let port = listener.local_addr().expect("addr").port();
    let http_requests_received = Arc::new(AtomicUsize::new(0));
    let req_counter = Arc::clone(&http_requests_received);
    let server_done = Arc::new(AtomicBool::new(false));
    let server_stop = Arc::clone(&server_done);

    // Mock venue. It answers each request by what the request asks, never by the order of
    // connections: whether `ord-expire` opens a connection at all depends on timing (its 100 ms
    // budget can lapse before the custodian connects, or during the TLS handshake; both are
    // pre-write refusals). Every handshake is held 250 ms, so `ord-expire` always lapses before
    // writing, while every other request (5 s budget) completes:
    // - POST `ord-accept`: HTTP 201 Created
    // - POST `ord-reject`: HTTP 400 Bad Request
    // - POST `ord-drop`:   request read, connection dropped without a reply -> WireUncertain
    // - DELETE `ex-1`:     HTTP 200 OK, a risk-reducing cancel admitted even at tight room
    // Any other request is dropped unanswered; the request count below catches it.
    let server = thread::spawn(move || {
        listener
            .set_nonblocking(true)
            .expect("nonblocking listener");
        let give_up = Instant::now() + Duration::from_secs(60);
        while !server_stop.load(Ordering::SeqCst) && Instant::now() < give_up {
            let stream = match listener.accept() {
                Ok((stream, _)) => stream,
                Err(err) if err.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(5));
                    continue;
                }
                Err(err) => panic!("loopback accept failed: {err}"),
            };
            stream.set_nonblocking(false).expect("blocking stream");
            let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
            thread::sleep(Duration::from_millis(250));
            let conn = ServerConnection::new(Arc::clone(&server_cfg)).expect("server conn");
            let mut tls = StreamOwned::new(conn, stream);
            let Some((method, target, body)) = read_request(&mut tls) else {
                continue;
            };
            req_counter.fetch_add(1, Ordering::SeqCst);
            let client_order_id = match serde_json::from_slice::<serde_json::Value>(&body) {
                Ok(doc) => doc["client_order_id"].as_str().map(str::to_owned),
                Err(_) => None,
            };
            let reply: Option<(&str, &[u8])> = match (method.as_str(), target.as_str()) {
                ("DELETE", "/trade-api/v2/portfolio/events/orders/ex-1?market_ticker=KXDRILL") => {
                    Some((
                        "200 OK",
                        br#"{"order_id":"ex-1","reduced_by":"5.00","ts_ms":1796885253069}"#,
                    ))
                }
                ("POST", "/trade-api/v2/portfolio/events/orders") => {
                    match client_order_id.as_deref() {
                        Some("ord-accept") => Some((
                            "201 Created",
                            br#"{"order_id":"ex-1","client_order_id":"ord-accept","fill_count":"5.00","remaining_count":"5.00","ts_ms":1796885233179}"#,
                        )),
                        Some("ord-reject") => {
                            Some(("400 Bad Request", br#"{"error":"insufficient_price"}"#))
                        }
                        Some(_) | None => None,
                    }
                }
                _ => None,
            };
            if let Some((status, payload)) = reply {
                let resp = format!(
                    "HTTP/1.1 {status}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                    payload.len()
                );
                let _ = tls.write_all(resp.as_bytes());
                let _ = tls.write_all(payload);
                let _ = tls.flush();
            }
        }
    });

    let mut host_overrides = BTreeMap::new();
    host_overrides.insert("kalshi".to_owned(), format!("localhost:{port}"));
    let cfg = CaptureConfig {
        directory: dir.clone(),
        public_origins: Vec::new(),
        credentials: Arc::clone(&creds),
        host_overrides,
        server_overrides: BTreeMap::new(),
        tws: None,
        stop_file: Some(stop_file.clone()),
        disk_floor_bytes: 1_024,
        retain_closed_segments: None,
        archive_dir: None,
        blob_dir: None,
        word_path: Some(word_file.clone()),
        trust: Arc::clone(&trust),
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
    if !sock.exists() && runner.is_finished() {
        panic!(
            "capture stopped before binding order socket: {:?}",
            runner.join().expect("capture thread")
        );
    }
    assert!(sock.exists(), "socket did not bind");

    let submitter = Submitter::new(&dir);
    let now = || tape::clock::now().monotonic_ns;

    // 1. Accepted order for $8.00 (10 contracts @ 0.50 -> body debit $5.20 <= $8.00 declared;
    //    leaves $12.00 room on $20.00 word).
    let ok1 = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": "ord-accept",
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/events/orders",
                "worst_debit": "8.00",
                "worst_loss": "8.00",
                "deadline_monotonic_ns": now() + 5_000_000_000u64,
                "body": {
                    "client_order_id": "ord-accept",
                    "ticker": "KXDRILL",
                    "side": "bid",
                    "count": "10.00",
                    "price": "0.5000",
                    "time_in_force": "good_till_canceled",
                    "self_trade_prevention_type": "taker_at_cross"
                }
            }))
            .expect("json"),
        )
        .expect("ord-accept should succeed");
    assert_eq!(ok1, "http 201");

    // 2. VenueRejected order for $9.00 (HTTP 400 -> reserve MUST release so $12.00 remains!).
    let rej = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": "ord-reject",
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/events/orders",
                "worst_debit": "9.00",
                "worst_loss": "9.00",
                "deadline_monotonic_ns": now() + 5_000_000_000u64,
                "body": {
                    "client_order_id": "ord-reject",
                    "ticker": "KXDRILL",
                    "side": "bid",
                    "count": "10.00",
                    "price": "0.5000",
                    "time_in_force": "good_till_canceled",
                    "self_trade_prevention_type": "taker_at_cross"
                }
            }))
            .expect("json"),
        )
        .expect_err("ord-reject must return error");
    assert_eq!(rej.to_string(), "submission refused: http 400 rejected");

    // 3a. A deadline already past when the custodian takes the order -> refused before its intent
    //     is written and before any connection, so the mock venue sees nothing of it.
    let expired = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": "ord-expired",
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/events/orders",
                "worst_debit": "11.00",
                "worst_loss": "11.00",
                "deadline_monotonic_ns": now(),
                "body": {
                    "client_order_id": "ord-expired",
                    "ticker": "KXDRILL",
                    "side": "bid",
                    "count": "10.00",
                    "price": "0.5000",
                    "time_in_force": "good_till_canceled",
                    "self_trade_prevention_type": "taker_at_cross"
                }
            }))
            .expect("json"),
        )
        .expect_err("ord-expired must be refused before the wire");
    assert_eq!(expired.to_string(), "submission refused: deadline_expired");

    // 3b. Deadline expires during slow TLS handshake (100ms budget vs 250ms server delay), or before
    //     the custodian connects at all -> MUST refuse pre-write AND release reserve!
    let exp = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": "ord-expire",
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/events/orders",
                "worst_debit": "11.00",
                "worst_loss": "11.00",
                "deadline_monotonic_ns": now() + 100_000_000u64,
                "body": {
                    "client_order_id": "ord-expire",
                    "ticker": "KXDRILL",
                    "side": "bid",
                    "count": "10.00",
                    "price": "0.5000",
                    "time_in_force": "good_till_canceled",
                    "self_trade_prevention_type": "taker_at_cross"
                }
            }))
            .expect("json"),
        )
        .expect_err("ord-expire must refuse pre-write");
    let exp_msg = exp.to_string();
    assert!(
        exp_msg.as_bytes().windows(8).any(|w| w == b"deadline")
            || exp_msg
                .as_bytes()
                .windows(16)
                .any(|w| w == b"pre_send_refused")
            || exp_msg
                .as_bytes()
                .windows(14)
                .any(|w| w == b"connect_failed"),
        "unexpected expire error: {exp_msg}"
    );

    // 4. Mid-flight disconnect after socket write for $10.00 -> WireUncertain (retains reserve!
    //    Total committed is now $8 + $10 = $18 out of $20; $9 rejection + $11 expiry were freed!).
    let unc = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": "ord-drop",
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/events/orders",
                "worst_debit": "10.00",
                "worst_loss": "10.00",
                "deadline_monotonic_ns": now() + 5_000_000_000u64,
                "body": {
                    "client_order_id": "ord-drop",
                    "ticker": "KXDRILL",
                    "side": "bid",
                    "count": "10.00",
                    "price": "0.5000",
                    "time_in_force": "good_till_canceled",
                    "self_trade_prevention_type": "taker_at_cross"
                }
            }))
            .expect("json"),
        )
        .expect("WireUncertain is acknowledged conservatively as in-flight");
    assert_eq!(
        unc.as_bytes().get(..15),
        Some(b"wire_uncertain:".as_slice()),
        "unexpected: {unc}"
    );

    // 4a. Non-tautological cancel-relief checks:
    //     - Cancel of unknown order (with or without forged `post_cancel_encumbrance: "0.00"`) MUST be refused!
    //     - Cancel of tracked order with `post_cancel_encumbrance` exceeding $50 cash MUST be refused!
    let cancel_unknown = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": "ord-cancel-unknown",
                "origin": "kalshi",
                "asset": "USD",
                "method": "DELETE",
                "target": "/trade-api/v2/portfolio/events/orders/no-such-order?market_ticker=KXDRILL",
                "worst_debit": "0.00",
                "worst_loss": "0.00",
                "deadline_monotonic_ns": now() + 5_000_000_000u64
            }))
            .expect("json"),
        )
        .expect_err("unknown cancel target without post_cancel_encumbrance must be refused");
    assert_eq!(
        cancel_unknown.to_string(),
        "submission refused: cancel_post_encumbrance_unproven"
    );
    let cancel_unknown_forged = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": "ord-cancel-unknown-forged",
                "origin": "kalshi",
                "asset": "USD",
                "method": "DELETE",
                "target": "/trade-api/v2/portfolio/events/orders/no-such-order?market_ticker=KXDRILL",
                "post_cancel_encumbrance": "0.00",
                "worst_debit": "0.00",
                "worst_loss": "0.00",
                "deadline_monotonic_ns": now() + 5_000_000_000u64
            }))
            .expect("json"),
        )
        .expect_err("unknown cancel target with forged post_cancel_encumbrance must be refused");
    assert_eq!(
        cancel_unknown_forged.to_string(),
        "submission refused: cancel_post_encumbrance_unproven"
    );
    let cancel_inc = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": "ord-cancel-inc",
                "origin": "kalshi",
                "asset": "USD",
                "method": "DELETE",
                "target": "/trade-api/v2/portfolio/events/orders/ex-1?market_ticker=KXDRILL",
                "post_cancel_encumbrance": "60.00",
                "worst_debit": "0.00",
                "worst_loss": "0.00",
                "deadline_monotonic_ns": now() + 5_000_000_000u64
            }))
            .expect("json"),
        )
        .expect_err("exposure-increasing cancel exceeding cash must be refused");
    assert_eq!(
        cancel_inc.to_string(),
        "submission refused: cancel_relief_refused"
    );

    // 4b. Risk-reducing DELETE cancel (`worst_debit = 0`, `worst_loss = 0`) on tracked `ex-1`
    //     MUST be admitted via `#![no_std]` `exact::certificate::check_cancel_relief`!
    let cancel_ok = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": "ord-cancel-1",
                "origin": "kalshi",
                "asset": "USD",
                "method": "DELETE",
                "target": "/trade-api/v2/portfolio/events/orders/ex-1?market_ticker=KXDRILL",
                "worst_debit": "0.00",
                "worst_loss": "0.00",
                "deadline_monotonic_ns": now() + 5_000_000_000u64
            }))
            .expect("json"),
        )
        .expect("risk-reducing cancel must succeed");
    assert_eq!(cancel_ok, "http 200");

    // Confirm server received ONLY 4 HTTP requests (ord-accept, ord-reject, ord-drop, ord-cancel),
    // NEVER ord-expired or ord-expire!
    assert_eq!(http_requests_received.load(Ordering::SeqCst), 4);

    // Stop run 1 cleanly.
    fs::write(&stop_file, b"stop").expect("stop 1");
    assert_eq!(runner.join().expect("join 1").expect("run 1"), "stop_file");
    let _ = fs::remove_file(&stop_file);
    server_done.store(true, Ordering::SeqCst);
    server.join().expect("mock venue thread");

    // 5. Append terminal partial-fill OrderState for `ord-accept` (filled=5, terminal=true) AND
    //    then a STALE out-of-order OrderState (filled=0, terminal=true) directly to the tape:
    //    `--word` MUST reject the stale zero-fill status and preserve the filled worst-loss ($8.00)!
    {
        let w = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("append fill open");
        w.append(Record::Frame {
            stream_id: 2,
            origin: "kalshi".to_owned(),
            channel: "rest/order".to_owned(),
            account: "drill-key".to_owned(),
            direction: tape::record::Direction::In,
            kind: 200,
            payload: br#"{"order":{"order_id":"ex-1","client_order_id":"ord-accept","ticker":"KXDRILL","action":"buy","side":"yes","yes_price_dollars":"0.5000","initial_count_fp":"10.00","fill_count_fp":"5.00","status":"canceled"}}"#.to_vec(),
        })
        .expect("append terminal partial fill");
        w.append(Record::Frame {
            stream_id: 3,
            origin: "kalshi".to_owned(),
            channel: "rest/order".to_owned(),
            account: "drill-key".to_owned(),
            direction: tape::record::Direction::In,
            kind: 200,
            payload: br#"{"order":{"order_id":"ex-1","client_order_id":"ord-accept","ticker":"KXDRILL","action":"buy","side":"yes","yes_price_dollars":"0.5000","initial_count_fp":"10.00","fill_count_fp":"0.00","status":"canceled"}}"#.to_vec(),
        })
        .expect("append stale zero-fill order state");
        w.close("partial").expect("close partial");
    }

    // 6. Restart custodian on same tape dir with a WEAKER word ($50.00) -> MUST NOT weaken the
    //    original $20.00 bound! Replayed exposure is $8 (filled partial) + $10 (WireUncertain)
    //    = $18 out of $20, so a $3 order MUST STILL be refused!
    let weaker_word = dir.join("word_weaker.json");
    fs::write(
        &weaker_word,
        serde_json::to_vec(&json!({
            "said": "Attempted weaker restart",
            "at": "2026-12-10T00:05:00Z",
            "given_in": "drill",
            "bound": { "asset": { "registry": "asset", "code": "USD" }, "loss": "50.00" },
            "acting": ["kalshi"]
        }))
        .expect("json"),
    )
    .expect("write weaker word");
    let mut host_overrides2 = BTreeMap::new();
    host_overrides2.insert("kalshi".to_owned(), format!("localhost:{port}"));
    let cfg2 = CaptureConfig {
        directory: dir.clone(),
        public_origins: Vec::new(),
        credentials: creds,
        host_overrides: host_overrides2,
        server_overrides: BTreeMap::new(),
        tws: None,
        stop_file: Some(stop_file.clone()),
        disk_floor_bytes: 1_024,
        retain_closed_segments: None,
        archive_dir: None,
        blob_dir: None,
        word_path: Some(weaker_word),
        trust,
        enable_feeds: false,
    };
    let runner2 = thread::spawn(move || run(cfg2, StopSignal::new()));
    for _ in 0..80 {
        if sock.exists() {
            break;
        }
        thread::sleep(Duration::from_millis(25));
    }
    let r_over = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": "ord-after-restart",
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/events/orders",
                "worst_debit": "3.00",
                "worst_loss": "3.00",
                "deadline_monotonic_ns": now() + 5_000_000_000u64,
                "body": {
                    "client_order_id": "ord-after-restart",
                    "ticker": "KXDRILL",
                    "side": "bid",
                    "count": "4.00",
                    "price": "0.5000",
                    "time_in_force": "good_till_canceled",
                    "self_trade_prevention_type": "taker_at_cross"
                }
            }))
            .expect("json"),
        )
        .expect_err("cumulative exposure across restart must refuse $3 on $2 remaining room");
    assert_eq!(
        r_over.to_string(),
        "submission refused: word_loss_room_exceeded"
    );

    fs::write(&stop_file, b"stop").expect("stop 2");
    assert_eq!(runner2.join().expect("join 2").expect("run 2"), "stop_file");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn c1_wire_order_bounds_real_pmus_buy_short_coinbase_kalshi_and_declarative_venues() {
    use capture::orders::{
        recompute_wire_order_bounds_query, recompute_wire_order_bounds_with_view,
    };
    use exact::decimal::{Exponents, read as read_decimal};
    use exact::num::Cmp;

    let q_dec = |s: &str| read_decimal(s.as_bytes(), Exponents::None).expect("dec");

    // 1. REAL RECORDED PMUS `ORDER_INTENT_BUY_SHORT` fill directly from disk folded through
    //    `codec::pmus` -> `View` (populating real `orderPriceMinTickSize` and `minimumTradeQty`
    //    directly from the venue payload, zero hardcoded fallback defaults!):
    let pmus_bytes = evidence::read("20261205T073848Z/pmus/portfolio_activities_p001.json");
    let pmus_json: serde_json::Value = serde_json::from_slice(&pmus_bytes).expect("parse json");
    let mut view = view::View::new();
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
    for ev in codec::pmus::decode("rest/activities", "pmus-acct", 1, &pmus_bytes)
        .expect("decode PMUS activities")
    {
        view.apply(cut, mk_stamp(cut), &ev);
        cut += 1;
    }
    for ev in codec::pmus::decode(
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
    for ev in codec::kalshi::decode(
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
    // KXTEN is the explicitly constructed $10 binary-contract control. Its prospective fee
    // parameters have their own scheduled native revision; an undated snapshot cannot supply it.
    for ev in codec::decode_frame(
        "kalshi", "rest/series_fee_changes", "", 1,
        br#"{"series_fee_change_arr":[{"id":"constructed-ten-dollar-fee","series_ticker":"KXTEN","scheduled_ts":"2026-11-01T00:00:00Z","fee_type":"quadratic","fee_multiplier":1}]}"#,
    ).expect("constructed effective fee declaration") {
        view.apply(cut, mk_stamp(cut), &ev);
    }
    cut += 1;
    let membership: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/account/rest_portfolio_fills.json"
    ))
    .expect("original direct-member execution report");
    let membership_stamp = original_stamp(
        cut,
        membership["captured_utc"]
            .as_str()
            .expect("native fill receipt clock"),
    );
    for ev in codec::decode_frame(
        "kalshi",
        "rest/fills",
        "k-acct",
        1,
        &serde_json::to_vec(&membership["payload"]).expect("original fills"),
    )
    .expect("source-bound direct membership")
    {
        view.apply(cut, membership_stamp, &ev);
    }
    cut += 1;
    for ev in codec::kalshi::decode(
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
    let spot_fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/coinbase/rest_product_spot.json"
    ))
    .expect("original Coinbase spot product");
    let spot_stamp = original_stamp(
        cut,
        spot_fixture["captured_utc"]
            .as_str()
            .expect("original product clock"),
    );
    for ev in codec::coinbase::decode(
        "rest/product",
        "",
        1,
        &serde_json::to_vec(&spot_fixture["payload"]).expect("original product bytes"),
    )
    .expect("decode coinbase product")
    {
        view.apply(cut, spot_stamp, &ev);
    }
    cut += 1;
    let cde_fixture: serde_json::Value = serde_json::from_slice(
        &fs::read(
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../../rows/evidence/fixtures/coinbase/rest_product_cde_future.json"),
        )
        .expect("read BIP-20DEC30-CDE fixture"),
    )
    .expect("parse CDE fixture");
    let cde_stamp = original_stamp(
        cut,
        cde_fixture["captured_utc"]
            .as_str()
            .expect("original CDE product clock"),
    );
    for ev in codec::coinbase::decode(
        "rest/product",
        "",
        1,
        &serde_json::to_vec(&cde_fixture["payload"]).expect("cde payload"),
    )
    .expect("decode CDE product")
    {
        view.apply(cut, cde_stamp, &ev);
    }
    cut += 1;
    let tx_summary_fixture: serde_json::Value =
        serde_json::from_slice(
            &fs::read(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(
                "../../rows/evidence/fixtures/coinbase/account/rest_transaction_summary.json",
            ))
            .expect("read Coinbase transaction_summary fixture"),
        )
        .expect("parse tx summary");
    let fee_cut = cut;
    let fee_stamp = original_stamp(
        fee_cut,
        tx_summary_fixture["captured_utc"]
            .as_str()
            .expect("original account-rate clock"),
    );
    let fee_at = view::terms::utc_from_wall_ns(fee_stamp.wall_ns);
    for ev in codec::coinbase::decode(
        "rest/transaction_summary",
        "cb-acct",
        1,
        &serde_json::to_vec(&tx_summary_fixture["payload"]).expect("tx summary payload"),
    )
    .expect("decode Coinbase fee_tier")
    {
        view.apply(fee_cut, fee_stamp, &ev);
    }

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

    let observed_bounds = |view: Option<&view::View>,
                           origin: &str,
                           account: &str,
                           method: &str,
                           target: &str,
                           body: Option<&serde_json::Value>| {
        recompute_wire_order_bounds_query(
            view,
            origin,
            account,
            method,
            target,
            body,
            view::terms::TermParameterQuery::Observed {
                at: &fee_at,
                cut: fee_cut,
            },
        )
    };
    // 3. Coinbase routed 100% through `#![no_std]` `exact::funding` using real `View` product +
    //    live `rest_transaction_summary.json` Intro fee_tier (0.009 taker):
    assert!(matches!(
        observed_bounds(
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
    assert!(
        observed_bounds(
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
        .is_err()
    );
    // Real Coinbase CDE perpetual short MUST be refused (no caller `declared_hard_loss_cap` bypass)!
    assert!(matches!(
        observed_bounds(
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
    // Real Coinbase `BIP-20DEC30-CDE` BUY respects `contract_size = 0.01`: 100 * 0.01 * $50,000 * 1.009 = $50,450!
    let (cde_buy, _) = observed_bounds(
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
    assert!(cde_buy == q_dec("50450"));

    // Coinbase spot BUY uses live `fee_tier.taker_fee_rate = 0.009` (`1000 * 1.009 = $1009`):
    let (cb_buy, _) = observed_bounds(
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
    let original_rate_order = json!({
        "product_id": "BTC-USD", "side": "BUY", "order_configuration": {
            "limit_limit_gtc": { "base_size": "1", "limit_price": "1000" }
        }
    });
    assert!(
        capture::orders::recompute_wire_order_bounds_at(
            Some(&view),
            "coinbase",
            "cb-acct",
            "POST",
            "/api/v3/brokerage/orders",
            Some(&original_rate_order),
            &fee_at
        )
        .is_err(),
        "the original observed fee tier does not establish an effective interval"
    );
    for (at, receipt_cut) in [
        (fee_at.clone(), fee_cut + 1),
        (
            view::terms::utc_from_wall_ns(fee_stamp.wall_ns - 1),
            fee_cut,
        ),
        (
            view::terms::utc_from_wall_ns(fee_stamp.wall_ns + 1),
            fee_cut,
        ),
    ] {
        assert!(
            recompute_wire_order_bounds_query(
                Some(&view),
                "coinbase",
                "cb-acct",
                "POST",
                "/api/v3/brokerage/orders",
                Some(&original_rate_order),
                view::terms::TermParameterQuery::Observed {
                    at: &at,
                    cut: receipt_cut
                }
            )
            .is_err(),
            "original fee observation cannot authorize a different cut or time"
        );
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

#[test]
fn persistent_order_http_pool_reuses_live_socket_and_replaces_idle_closed_socket_pre_write() {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

    let dir = scratch("order-keepalive");
    fs::create_dir_all(&dir).expect("mkdir");
    let word_file = dir.join("word.json");
    fs::write(
        &word_file,
        serde_json::to_vec(&json!({
            "said": "Keep-alive order pool drill",
            "at": "2026-12-11T03:00:00Z",
            "given_in": "keepalive-test",
            "bound": { "asset": { "registry": "asset", "code": "USD" }, "loss": "50.00" },
            "acting": ["kalshi"]
        }))
        .expect("json"),
    )
    .expect("write word");

    {
        let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("seed tape");
        let sources_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
        let kalshi_terms = fs::read(sources_dir.join("kalshi.json")).expect("read kalshi.json");
        let balance_payload = br#"{"balance":10000,"portfolio_value":0}"#.to_vec();
        writer
            .append(Record::Frame {
                stream_id: 0,
                origin: "kalshi".to_owned(),
                channel: "venue/terms".to_owned(),
                account: String::new(),
                direction: tape::record::Direction::In,
                kind: 200,
                payload: kalshi_terms,
            })
            .expect("seed terms");
        let balance_cut = writer
            .append(Record::Frame {
                stream_id: 1,
                origin: "kalshi".to_owned(),
                channel: "rest/balance".to_owned(),
                account: "drill-key".to_owned(),
                direction: tape::record::Direction::In,
                kind: 200,
                payload: balance_payload.clone(),
            })
            .expect("seed balance");
        seed_conserved_drill_account(&writer, balance_cut.seq, &balance_payload, "100");
        writer
            .append(Record::Frame {
                stream_id: 1,
                origin: "kalshi".to_owned(),
                channel: "rest/series".to_owned(),
                account: String::new(),
                direction: tape::record::Direction::In,
                kind: 200,
                payload:
                    br#"{"series":{"ticker":"S-KA","fee_type":"quadratic","fee_multiplier":1}}"#
                        .to_vec(),
            })
            .expect("seed series");
        writer
            .append(Record::Frame {
                stream_id: 1,
                origin: "kalshi".to_owned(),
                channel: "rest/events".to_owned(),
                account: String::new(),
                direction: tape::record::Direction::In,
                kind: 200,
                payload: br#"{"events":[{"event_ticker":"EV-KA","series_ticker":"S-KA","markets":[{"ticker":"KXKA","event_ticker":"EV-KA","notional_value_dollars":"1.0000","fractional_trading_enabled":true,"price_ranges":[{"start":"0.0000","end":"1.0000","step":"0.0100"}]}]}]}"#.to_vec(),
            })
            .expect("seed market");
        seed_drill_book(&writer, "KXKA");
        writer.close("seed").expect("close seed");
    }

    let CertifiedKey { cert, signing_key } =
        generate_simple_self_signed(vec!["localhost".to_owned()]).expect("cert");
    let cert_der = CertificateDer::from(cert.der().to_vec());
    let key_der = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(signing_key.serialize_der()));
    let server_cfg = Arc::new(
        ServerConfig::builder()
            .with_no_client_auth()
            .with_single_cert(vec![cert_der], key_der)
            .expect("server tls"),
    );
    let trust = Arc::new(TrustStore::from_der_roots(&[cert.der().to_vec()]).expect("trust"));
    let mut creds = Credentials::new();
    creds
        .add_origin(
            "kalshi",
            "drill-key",
            "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=",
        )
        .expect("add creds");
    let creds = Arc::new(creds);

    let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
    let port = listener.local_addr().expect("addr").port();
    let accepts = Arc::new(AtomicUsize::new(0));
    let requests = Arc::new(AtomicUsize::new(0));
    let accepts_srv = Arc::clone(&accepts);
    let requests_srv = Arc::clone(&requests);
    let server_stop = Arc::new(AtomicBool::new(false));
    let server_stop_srv = Arc::clone(&server_stop);

    // Keep-alive TLS server:
    // - Connection #1 serves 2 consecutive requests over ONE persistent TLS connection (`Connection: keep-alive`),
    //   then cleanly shuts down the socket while idle (simulating a venue idle timeout FIN).
    // - Connection #2 serves request #3 cleanly after `OrderHttpPool::check_idle_alive()` detects the FIN pre-write!
    let server = thread::spawn(move || {
        listener.set_nonblocking(true).expect("nb");
        let give_up = Instant::now() + Duration::from_secs(30);
        while !server_stop_srv.load(Ordering::SeqCst) && Instant::now() < give_up {
            let stream = match listener.accept() {
                Ok((s, _)) => s,
                Err(err) if err.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(5));
                    continue;
                }
                Err(_) => break,
            };
            let conn_num = accepts_srv.fetch_add(1, Ordering::SeqCst) + 1;
            stream.set_nonblocking(false).expect("blocking");
            let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
            let conn = ServerConnection::new(Arc::clone(&server_cfg)).expect("srv conn");
            let mut tls = StreamOwned::new(conn, stream);
            let max_reqs = if conn_num == 1 { 2 } else { 1 };
            for _ in 0..max_reqs {
                let Some((_method, _target, body)) = read_request(&mut tls) else {
                    break;
                };
                let req_idx = requests_srv.fetch_add(1, Ordering::SeqCst) + 1;
                let cid = serde_json::from_slice::<serde_json::Value>(&body).expect("json body")
                    ["client_order_id"]
                    .as_str()
                    .expect("cid")
                    .to_owned();
                let payload = format!(
                    r#"{{"order_id":"ex-ka-{req_idx}","client_order_id":"{cid}","fill_count":"0.00","remaining_count":"5.00","ts_ms":1796885233179}}"#
                );
                let resp = format!(
                    "HTTP/1.1 201 Created\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{payload}",
                    payload.len()
                );
                let _ = tls.write_all(resp.as_bytes());
                let _ = tls.flush();
            }
            // Send clean TLS close_notify + TCP FIN while idle after serving `max_reqs`.
            tls.conn.send_close_notify();
            let _ = tls.flush();
        }
    });

    let mut host_overrides = BTreeMap::new();
    host_overrides.insert("kalshi".to_owned(), format!("localhost:{port}"));
    let stop_file = dir.join("stop");
    let cfg = CaptureConfig {
        directory: dir.clone(),
        public_origins: Vec::new(),
        credentials: Arc::clone(&creds),
        host_overrides,
        server_overrides: BTreeMap::new(),
        tws: None,
        stop_file: Some(stop_file.clone()),
        disk_floor_bytes: 1024,
        retain_closed_segments: None,
        archive_dir: None,
        blob_dir: None,
        word_path: Some(word_file),
        trust,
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
    assert!(sock.exists(), "socket did not bind");

    let submitter = Submitter::new(&dir);
    let send_order = |cid: &str| {
        let now = tape::clock::now().monotonic_ns;
        submitter.send(
            &serde_json::to_vec(&json!({
                "client_order_id": cid,
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/events/orders",
                "worst_debit": "3.00",
                "worst_loss": "3.00",
                "deadline_monotonic_ns": now + 5_000_000_000u64,
                "body": {
                    "client_order_id": cid,
                    "ticker": "KXKA",
                    "side": "bid",
                    "count": "5.00",
                    "price": "0.5000",
                    "time_in_force": "good_till_canceled",
                    "self_trade_prevention_type": "taker_at_cross"
                }
            }))
            .expect("json"),
        )
    };

    // Orders 1 & 2 MUST share ONE pre-warmed persistent TLS socket (`accepts == 1`, `requests == 2`).
    assert_eq!(send_order("ka-1").expect("ka-1"), "http 201");
    assert_eq!(send_order("ka-2").expect("ka-2"), "http 201");
    assert_eq!(
        accepts.load(Ordering::SeqCst),
        1,
        "orders 1 and 2 must reuse one persistent pre-warmed TLS connection"
    );
    assert_eq!(requests.load(Ordering::SeqCst), 2);

    // Wait briefly so the server's close_notify + FIN arrives on the idle pooled socket, then send
    // order #3: `check_idle_alive()` MUST replace the socket pre-write so order #3 succeeds cleanly!
    thread::sleep(Duration::from_millis(100));
    assert_eq!(send_order("ka-3").expect("ka-3"), "http 201");
    assert_eq!(
        accepts.load(Ordering::SeqCst),
        2,
        "stale idle socket must be replaced cleanly pre-write on order 3"
    );
    assert_eq!(requests.load(Ordering::SeqCst), 3);

    fs::write(&stop_file, b"stop").expect("stop file");
    let _ = runner.join().expect("runner join").expect("clean exit");
    server_stop.store(true, Ordering::SeqCst);
    let _ = server.join();
    let _ = fs::remove_dir_all(&dir);
}
