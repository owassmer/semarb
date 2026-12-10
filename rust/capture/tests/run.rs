//! Integration tests for `capture`:
//! 1. Immediate `<1s` clean stop while actively blocked reading a slow streaming TLS HTTP peer.
//! 2. Refusal of `--word` combined with `--retain-segments`.
//! 3. Stop-file clean shutdown, durable `Record::Began`/`Record::Word`/`Record::Stopped`,
//!    allowlist + funding + loss-room + non-positive + duplicate-id refusals, and tape replay of
//!    prior reserves across restart.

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
use tape::record::{DispatchStatus, Record};
use tape::store::{TapeConfig, TapeReader, TapeWriter};
use tape::submission::{Submitter, SOCKET_NAME};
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
            let _ = tls.write_all(
                b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n",
            );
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
        kalshi_rest_host: "external-api.kalshi.com".to_owned(),
        kalshi_ws_hosts: Vec::new(),
        tws: None,
        stop_file: None,
        disk_floor_bytes: 1_024,
        retain_closed_segments: Some(4),
        word_path: Some(word_file),
        trust: Arc::new(TrustStore::webpki_mozilla()),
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
        w.close("prior stop").expect("seed close");
    }

    let cfg = CaptureConfig {
        directory: dir.clone(),
        public_origins: Vec::new(),
        credentials: Arc::new(Credentials::new()),
        kalshi_rest_host: "external-api.kalshi.com".to_owned(),
        kalshi_ws_hosts: Vec::new(),
        tws: None,
        stop_file: Some(stop_file.clone()),
        disk_floor_bytes: 1_024,
        retain_closed_segments: None,
        word_path: Some(word_file),
        trust: Arc::new(TrustStore::webpki_mozilla()),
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
                "target": "/trade-api/v2/portfolio/orders",
                "worst_debit": "6.00",
                "worst_loss": "6.00",
                "deadline_monotonic_ns": now_mono + 60_000_000_000u64
            }))
            .expect("json"),
        )
        .expect_err("ord-1 must be refused");
    assert_eq!(r1.to_string(), "submission refused: word_loss_room_exceeded");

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

    // 3. Duplicate client_order_id from prior run MUST be refused
    let r_dup = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": "prior-ord",
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/orders",
                "worst_debit": "1.00",
                "worst_loss": "1.00",
                "deadline_monotonic_ns": now_mono + 60_000_000_000u64
            }))
            .expect("json"),
        )
        .expect_err("dup must be refused");
    assert_eq!(
        r_dup.to_string(),
        "submission refused: duplicate_client_order_id"
    );

    // 4. Negative debit MUST be refused
    let r_neg = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": "ord-neg",
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/orders",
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
                "target": "/trade-api/v2/portfolio/orders",
                "worst_debit": "5.00",
                "worst_loss": "5.00",
                "deadline_monotonic_ns": now_mono + 60_000_000_000u64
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
            | Record::Stopped { .. } => {}
        }
    }
    assert!(saw_began);
    assert!(saw_word);
    assert!(saw_stopped);
    assert_eq!(ord1_refusal.as_deref(), Some("word_loss_room_exceeded"));
    assert_eq!(ord2_refusal.as_deref(), Some("balance_unproven"));
    let _ = fs::remove_dir_all(&dir);
}
