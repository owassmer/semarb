//! Integration tests for `capture`:
//! 1. Immediate `<1s` clean stop while actively blocked reading a slow streaming TLS HTTP peer (A1).
//! 2. Stop-file clean shutdown, durable `Record::Word`/`Record::Stopped`, and `--word` funding refusals.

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
use tape::record::Record;
use tape::store::TapeReader;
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
fn custodian_stop_file_closes_tape_cleanly_and_word_boundary_enforces_funding() {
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

    let cfg = CaptureConfig {
        directory: dir.clone(),
        public_origins: Vec::new(),
        credentials: Arc::new(Credentials::new()),
        kalshi_rest_host: "external-api.kalshi.com".to_owned(),
        kalshi_ws_hosts: Vec::new(),
        tws: None,
        stop_file: Some(stop_file.clone()),
        disk_floor_bytes: 1_024,
        retain_closed_segments: Some(4),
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

    // 1. Order exceeding --word loss bound must be refused
    submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": "ord-1",
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/orders",
                "worst_debit": "30.00",
                "worst_loss": "30.00",
                "deadline_monotonic_ns": now_mono + 60_000_000_000u64
            }))
            .expect("json"),
        )
        .expect("send ord-1");

    // 2. Order within --word bound but with unproven balance must be refused
    submitter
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
        .expect("send ord-2");

    thread::sleep(Duration::from_millis(120));

    let t0 = Instant::now();
    fs::write(&stop_file, b"stop").expect("write stop");
    let reason = runner.join().expect("join").expect("clean run");
    assert_eq!(reason, "stop_file");
    assert!(t0.elapsed() < Duration::from_secs(2));

    // Verify durable Record::Word, both exact refusals, and Record::Stopped on tape
    let mut reader = TapeReader::open(&dir).expect("open reader");
    let mut saw_word = false;
    let mut saw_stopped = false;
    let mut ord1_refusal = None;
    let mut ord2_refusal = None;
    while let Some(env) = reader.read_next().expect("read") {
        match env.record {
            Record::Word { .. } => saw_word = true,
            Record::Stopped { reason } if reason == "stop_file" => saw_stopped = true,
            Record::OrderOutcome {
                client_order_id,
                sent: false,
                detail,
            } if client_order_id == "ord-1" => ord1_refusal = Some(detail),
            Record::OrderOutcome {
                client_order_id,
                sent: false,
                detail,
            } if client_order_id == "ord-2" => ord2_refusal = Some(detail),
            Record::Began { .. }
            | Record::Frame { .. }
            | Record::OrderIntent { .. }
            | Record::OrderOutcome { .. }
            | Record::Forecast { .. }
            | Record::Stopped { .. } => {}
        }
    }
    assert!(saw_word);
    assert!(saw_stopped);
    assert_eq!(ord1_refusal.as_deref(), Some("word_loss_room_exceeded"));
    assert_eq!(ord2_refusal.as_deref(), Some("balance_unproven"));
    let _ = fs::remove_dir_all(&dir);
}
