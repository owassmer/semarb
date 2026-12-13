//! Isolated authenticated boundary controls. Only this unit-test binary can
//! construct the private loopback verifier; the production listener cannot.
use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::path::PathBuf;
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use crate::{CaptureConfig, StopSignal};
use rcgen::{generate_simple_self_signed, CertifiedKey};
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use rustls::{ServerConfig, ServerConnection, StreamOwned};
use serde_json::json;
use tape::record::{DispatchStatus, Record};
use tape::store::{TapeConfig, TapeReader, TapeWriter};
use tape::submission::SOCKET_NAME;
use wire::credentials::Credentials;

use intake::execution::{DecisionKey, Leg, Link, Manifest};
use tape::blob::sha256_bytes;
use wire::tls::TrustStore;

// The listener publishes its socket atomically after bind. Source loading
// and replay run before publication and share the Linux test worker.
fn await_boundary(
    socket: &std::path::Path,
    runner: thread::JoinHandle<Result<String, String>>,
) -> thread::JoinHandle<Result<String, String>> {
    let deadline = Instant::now() + Duration::from_secs(20);
    while !socket.exists() {
        if runner.is_finished() {
            panic!(
                "capture stopped before bind: {:?}",
                runner.join().expect("capture thread")
            );
        }
        assert!(Instant::now() < deadline, "order socket did not bind");
        thread::sleep(Duration::from_millis(25));
    }
    runner
}

fn run(cfg: CaptureConfig, stop: StopSignal) -> Result<String, String> {
    assert!(!cfg.enable_feeds && cfg.tws.is_none());
    assert!(cfg.host_overrides.values().all(|addr| addr
        .split_once(':')
        .is_some_and(|(host, port)| host == "localhost" && port.parse::<u16>().is_ok())));
    let word = cfg.word_path.as_ref().expect("fixture word");
    let mut json: serde_json::Value =
        serde_json::from_slice(&fs::read(word).expect("word")).expect("json");
    json["verifier"] = json!({"path":"/unit-test-only", "sha256":vec![7u8;32],"replay_timeout_ns":10_000_000_000u64});
    fs::write(word, json.to_string()).expect("fixture word");
    crate::run_with_verifier(cfg, stop, |_, _, id, _| {
        Ok(super::authority::Pinned::fixture(id))
    })
}

struct Submitter {
    dir: PathBuf,
}
impl Submitter {
    fn new(dir: &std::path::Path) -> Self {
        Self { dir: dir.into() }
    }
    fn send(&self, payload: &[u8]) -> std::io::Result<String> {
        let raw = tape::submission::Submitter::new(&self.dir);
        let mut wire: serde_json::Value = serde_json::from_slice(payload).expect("wire");
        if wire["method"] != "POST" || wire["deadline_monotonic_ns"].as_u64().is_none() {
            return raw.send(payload);
        }
        let prefix = wire["client_order_id"]
            .as_str()
            .expect("client id")
            .to_owned();
        if wire["body"]["client_order_id"] != prefix || wire["origin"] != "kalshi" {
            return raw.send(payload);
        }
        let client = format!("{prefix}-0");
        wire["client_order_id"] = json!(client);
        wire["body"]["client_order_id"] = json!(client);
        let mut tape = TapeReader::open(&self.dir).expect("open");
        let mut genesis = None;
        let (mut run_seq, mut run_id, mut word_seq) = (0, 0, 0);
        while let Some(env) = tape.read_next().expect("read") {
            if env.seq.0 == 0 {
                genesis = Some(sha256_bytes(
                    &tape::record::encode_envelope(&env).expect("genesis"),
                ));
            }
            if let Record::Began { run_id: id, .. } = env.record {
                run_id = id;
                run_seq = env.seq.0;
            }
            if matches!(env.record, Record::Word { .. }) {
                word_seq = env.seq.0;
            }
        }
        let cut = tape.next_seq().0;
        let leg = Leg {
            id: prefix.clone(),
            origin: "kalshi".into(),
            account: "drill-key".into(),
            wire_sha256: sha256_bytes(&serde_json::to_vec(&wire).expect("wire")),
        };
        let execution = Manifest {
            schema: 1,
            prefix: prefix.clone(),
            deadline_monotonic_ns: wire["deadline_monotonic_ns"].as_u64().expect("deadline"),
            legs: vec![leg],
        };
        let certificate =
            json!({"run_id":run_id,"run_seq":run_seq,"word_seq":word_seq,"control":true});
        let decision = json!({"cut":cut,"admitted":true,"failure":null,"admission_reasons":[],"selected_orders":execution.legs,"selected_declarations":[],"execution":execution,"certificate":certificate});
        let result=tape::submission::Submitter::decisions(&self.dir).send(&serde_json::to_vec(&json!({"kind":"economic_decision","cut":cut,"schema":tape::record::ECONOMIC_INLINE_SCHEMA,"decision":decision,"evidence_seqs":[cut-1]})).expect("decision"))?;
        let seq = result
            .split_once(':')
            .expect("recorded")
            .1
            .parse()
            .expect("seq");
        let key = DecisionKey {
            tape: genesis.expect("genesis"),
            seq,
            cut,
            sha256: sha256_bytes(&serde_json::to_vec(&decision).expect("payload")),
        };
        let link = Link {
            schema: 1,
            basket: execution.basket_id(&key).expect("basket"),
            decision: key,
            prefix,
            leg: 0,
        };
        wire["economic_decision"] = json!(link);
        wire["evidence_seqs"] = json!([seq]);
        raw.send(&serde_json::to_vec(&wire).expect("submission"))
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
    intake::fixture::declare(&writer, &["kalshi", "loopback-test-issuer"]);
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
        let mut fold = intake::Fold::declared().expect("checked-in declarations");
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

fn scratch(label: &str) -> PathBuf {
    PathBuf::from("/tmp").join(format!(
        "sa-cap-{label}-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns % 1_000_000
    ))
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
            "acting": ["kalshi"]
        }))
        .expect("json"),
    )
    .expect("write word");

    // Pre-seed the tape with a prior run's Word + WireUncertain 20 USD order so startup replay
    // must recover the existing 20 USD reserve. No balance is attested in this drill, so no
    // order is funded; the recovered reserve is read back from the tape at the end.
    {
        let w = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("seed open");
        intake::fixture::declare(&w, &["kalshi", "loopback-test-issuer"]);
        w.append_durable(Record::Word {
            said: "Prior run".to_owned(),
            at: "2026-12-09T21:00:00Z".to_owned(),
            given_in: "test".to_owned(),
            acting: vec!["kalshi".to_owned()],
            withdrawn_bound: None,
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
        archive_dir: None,
        blob_dir: None,
        word_path: Some(word_file),
        trust: Arc::new(TrustStore::webpki_mozilla()),
        bus: None,
        enable_feeds: false,
    };
    let stop = StopSignal::new();
    let runner = thread::spawn(move || run(cfg, stop));

    let sock = dir.join(SOCKET_NAME);
    let runner = await_boundary(&sock, runner);

    let submitter = tape::submission::Submitter::new(&dir);
    let now_mono = tape::clock::now().monotonic_ns;

    // 1. An order on a pool with no attested balance is refused before any byte is signed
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
        "submission refused: account_conservation_refused"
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

    // 3b. After the duplicate `prior-ord` refusal a fresh order is still refused. That the
    //     refusal did not wipe `prior-ord`'s $20 reserve is checked on the tape below.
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
        "submission refused: account_conservation_refused"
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

    // 5. A well-formed 5 USD order fails on the unproven balance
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
    assert_eq!(
        r2.to_string(),
        "submission refused: account_conservation_refused"
    );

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
            | Record::EconomicDecision { .. } => {}
        }
    }
    assert!(saw_began);
    assert!(saw_word);
    assert!(saw_stopped);
    assert_eq!(
        ord1_refusal.as_deref(),
        Some("account_conservation_refused")
    );
    assert_eq!(
        ord2_refusal.as_deref(),
        Some("account_conservation_refused")
    );
    // The prior run's uncertain write still holds its exact $20.00 after the restart, the
    // duplicate refusal and four further refusals.
    let mut fold = intake::Fold::new();
    let mut reader = TapeReader::open(&dir).expect("reopen reader");
    while let Some(env) = reader.read_next().expect("read") {
        fold.take(&env);
    }
    let reserves = fold.view().open_reserves();
    assert_eq!(reserves.len(), 1);
    let held = &reserves[&("kalshi".to_owned(), String::new(), "prior-ord".to_owned())];
    assert!(held.worst_debit == exact::decimal::read(b"20.00", exact::decimal::Exponents::None).expect("decimal"));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn a_word_that_states_an_amount_is_refused_at_load() {
    let dir = scratch("word-amount");
    fs::create_dir_all(&dir).expect("mkdir");
    let path = dir.join("word.json");
    let mut word = json!({
        "said": "USE IT", "at": "2026-12-13T00:00:00Z", "given_in": "test", "acting": ["kalshi"]
    });
    fs::write(&path, serde_json::to_vec(&word).expect("json")).expect("write");
    // Without an amount the word is read through to its verifier, which this fixture omits.
    let Err(unpinned) = crate::orders::load_word(&path) else {
        panic!("fixture pins no verifier");
    };
    assert_eq!(unpinned.split(':').next(), Some("word requires pinned verifier"));
    word["bound"] = json!({ "asset": { "registry": "asset", "code": "USD" }, "loss": "50" });
    fs::write(&path, serde_json::to_vec(&word).expect("json")).expect("write");
    let Err(stated) = crate::orders::load_word(&path) else {
        panic!("a word that states an amount was loaded");
    };
    assert_eq!(stated, "word states an amount; the standing mandate has none");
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
            "acting": ["kalshi"]
        }))
        .expect("json"),
    )
    .expect("write word");

    // Pre-seed tape with attested $50.00 Kalshi balance AND real `KXDRILL` market terms so
    // funding admission and zero-fallback listing lookup pass cleanly.
    {
        let w = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("seed open");
        intake::fixture::declare(&w, &["kalshi", "loopback-test-issuer"]);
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
        w.flush().expect("seed flush");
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
    let (received_tx, received_rx) = std::sync::mpsc::channel();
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
            received_tx
                .send(tape::clock::now().monotonic_ns)
                .expect("peer receive clock");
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
                        Some("ord-accept-0") => Some((
                            "201 Created",
                            br#"{"order_id":"ex-1","client_order_id":"ord-accept-0","fill_count":"5.00","remaining_count":"5.00","ts_ms":1796885233179}"#,
                        )),
                        Some("ord-reject-0") => {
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
        archive_dir: None,
        blob_dir: None,
        word_path: Some(word_file.clone()),
        trust: Arc::clone(&trust),
        bus: None,
        enable_feeds: false,
    };
    let runner = thread::spawn(move || run(cfg, StopSignal::new()));

    let sock = dir.join(SOCKET_NAME);
    let runner = await_boundary(&sock, runner);

    let submitter = Submitter::new(&dir);
    let now = || tape::clock::now().monotonic_ns;

    // 1. Accepted order for $8.00 (10 contracts @ 0.50 -> body debit $5.20 <= $8.00 declared;
    //    holds $8.00 of the pool's attested $50.00).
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
    //    The pool now holds $8 + $10 = $18 of its $50; the $9 rejection and $11 expiry were freed!).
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
    let cancel_alias = submitter.send(&serde_json::to_vec(&json!({
        "client_order_id":"cancel-mismatch","origin":"kalshi","asset":"USD","method":"DELETE",
        "target":"/trade-api/v2/portfolio/events/orders/no-such-order?market_ticker=KXDRILL",
        "cancel_client_order_id":"ord-accept-0","worst_debit":"0.00","worst_loss":"0.00",
        "deadline_monotonic_ns":now()+5_000_000_000u64
    })).expect("wire")).expect_err("a known client cannot license a different target");
    assert_eq!(
        cancel_alias.to_string(),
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

    // Check the actual TLS peer's observations against WAL, durable outcome and
    // private timing frames. Neither deadline refusal may have a write receipt.
    let mut reader = TapeReader::open(&dir).expect("read drill");
    let mut fold = intake::Fold::declared().expect("checked-in declarations");
    let mut active_run = None;
    let mut intents = BTreeMap::new();
    let mut outcomes = BTreeMap::new();
    let mut received = received_rx.into_iter();
    let mut writes = Vec::new();
    while let Some(env) = reader.read_next().expect("read") {
        assert!(fold.take(&env).decode_error.is_none());
        if let Record::Began { run_id, .. } = &env.record {
            active_run = Some(*run_id);
        }
        if let Record::OrderIntent {
            client_order_id,
            origin,
            account,
            deadline_monotonic_ns,
            ..
        } = &env.record
        {
            intents.insert(
                env.seq.0,
                (
                    client_order_id.clone(),
                    origin.clone(),
                    account.clone(),
                    env.stamp.monotonic_ns,
                    *deadline_monotonic_ns,
                ),
            );
        }
        if let Record::OrderOutcome {
            client_order_id,
            status,
            ..
        } = &env.record
        {
            outcomes.insert(client_order_id.clone(), (*status, env.stamp.monotonic_ns));
        }
        if matches!(&env.record, Record::Frame {origin,channel,..} if origin == "capture" && channel == intake::transport::CHANNEL)
        {
            let receipt = intake::transport::decode(&env).expect("transport");
            let (id, origin, account, wal, deadline) = intents
                .remove(&receipt.intent_seq)
                .expect("one WAL identity per write");
            assert_eq!(
                (id.as_str(), origin, account),
                (
                    receipt.client_order_id.as_str(),
                    receipt.origin,
                    receipt.account
                )
            );
            assert_eq!(Some(receipt.run_id), active_run);
            assert_eq!(
                receipt.write_outcome,
                intake::transport::WriteOutcome::Flushed
            );
            let (status, outcome) = outcomes[&id];
            let peer_ns = received.next().expect("matching local peer request");
            assert!(
                wal <= receipt.write_start_monotonic_ns
                    && receipt.write_start_monotonic_ns < deadline
            );
            assert!(
                receipt.write_start_monotonic_ns <= peer_ns
                    && receipt.write_end_monotonic_ns <= outcome
            );
            if id == "ord-drop-0" {
                assert_eq!(receipt.response_monotonic_ns, None);
            } else {
                let response = receipt.response_monotonic_ns.expect("complete HTTP reply");
                assert!(peer_ns <= response && response <= outcome);
            }
            println!(
                "{id} ns WAL-to-write={} write+flush={} flush-to-response={:?}",
                receipt.write_start_monotonic_ns - wal,
                receipt.write_end_monotonic_ns - receipt.write_start_monotonic_ns,
                receipt
                    .response_monotonic_ns
                    .map(|t| t - receipt.write_end_monotonic_ns)
            );
            writes.push((id, status));
        }
    }
    assert_eq!(received.next(), None);
    assert_eq!(
        writes,
        [
            ("ord-accept-0".into(), DispatchStatus::Accepted),
            ("ord-reject-0".into(), DispatchStatus::VenueRejected),
            ("ord-drop-0".into(), DispatchStatus::WireUncertain),
            ("ord-cancel-1".into(), DispatchStatus::Accepted),
        ]
    );

    // 5. Append terminal partial-fill OrderState for `ord-accept` (filled=5, terminal=true) AND
    //    then a STALE out-of-order OrderState (filled=0, terminal=true) directly to the tape:
    //    `--word` MUST reject the stale zero-fill status and preserve the filled worst-loss ($8.00)!
    {
        let w = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("append fill open");
        intake::fixture::declare(&w, &["kalshi", "loopback-test-issuer"]);
        w.append(Record::Frame {
            stream_id: 2,
            origin: "kalshi".to_owned(),
            channel: "rest/order".to_owned(),
            account: "drill-key".to_owned(),
            direction: tape::record::Direction::In,
            kind: 200,
            payload: br#"{"order":{"order_id":"ex-1","client_order_id":"ord-accept-0","ticker":"KXDRILL","action":"buy","side":"yes","yes_price_dollars":"0.5000","initial_count_fp":"10.00","fill_count_fp":"5.00","status":"canceled"}}"#.to_vec(),
        })
        .expect("append terminal partial fill");
        w.append(Record::Frame {
            stream_id: 3,
            origin: "kalshi".to_owned(),
            channel: "rest/order".to_owned(),
            account: "drill-key".to_owned(),
            direction: tape::record::Direction::In,
            kind: 200,
            payload: br#"{"order":{"order_id":"ex-1","client_order_id":"ord-accept-0","ticker":"KXDRILL","action":"buy","side":"yes","yes_price_dollars":"0.5000","initial_count_fp":"10.00","fill_count_fp":"0.00","status":"canceled"}}"#.to_vec(),
        })
        .expect("append stale zero-fill order state");
        w.close("partial").expect("close partial");
    }

    // 6. Restart the custodian on the same tape with a restated word. Replayed reserves are
    //    $8 (filled partial) + $10 (WireUncertain). The partial fill is not yet in an attested
    //    balance, so the pool does not reconcile and every new order on it MUST be refused; the
    //    reserves that survived the restart are read back from the tape below.
    let restated_word = dir.join("word_restated.json");
    fs::write(
        &restated_word,
        serde_json::to_vec(&json!({
            "said": "Restated after restart",
            "at": "2026-12-10T00:05:00Z",
            "given_in": "drill",
            "acting": ["kalshi"]
        }))
        .expect("json"),
    )
    .expect("write restated word");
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
        archive_dir: None,
        blob_dir: None,
        word_path: Some(restated_word),
        trust,
        bus: None,
        enable_feeds: false,
    };
    let runner2 = thread::spawn(move || run(cfg2, StopSignal::new()));
    let runner2 = await_boundary(&sock, runner2);

    let r_over = submitter
        .send(
            &serde_json::to_vec(&json!({
                "client_order_id": "ord-after-restart",
                "origin": "kalshi",
                "asset": "USD",
                "method": "POST",
                "target": "/trade-api/v2/portfolio/events/orders",
                "worst_debit": "33.00",
                "worst_loss": "33.00",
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
        .expect_err("an unreconciled pool admits no new order after the restart");
    assert_eq!(
        r_over.to_string(),
        "submission refused: account_conservation_refused"
    );

    fs::write(&stop_file, b"stop").expect("stop 2");
    assert_eq!(runner2.join().expect("join 2").expect("run 2"), "stop_file");
    {
        let mut fold = intake::Fold::new();
        let mut reader = TapeReader::open(&dir).expect("reopen after restart");
        while let Some(env) = reader.read_next().expect("read") {
            fold.take(&env);
        }
        let dollars = |s: &str| {
            exact::decimal::read(s.as_bytes(), exact::decimal::Exponents::None).expect("decimal")
        };
        // Exactly the two outstanding orders hold cash: the partially filled one its $8.00 and
        // the uncertain write its $10.00. The rejected and expired orders hold nothing.
        let held = fold.view().open_reserves();
        assert_eq!(held.len(), 2);
        let of = |id: &str| &held[&("kalshi".to_owned(), "drill-key".to_owned(), id.to_owned())];
        assert!(of("ord-accept-0").worst_debit == dollars("8.00"));
        assert!(of("ord-accept-0").terminal_filled_cut.is_some());
        assert!(of("ord-drop-0").worst_debit == dollars("10.00"));
    }
    let _ = fs::remove_dir_all(&dir);
}
fn seed(dir: &std::path::Path) -> (CaptureConfig, TcpListener, Arc<ServerConfig>) {
    fs::create_dir_all(dir).expect("mkdir");
    let word_file = dir.join("word.json");
    fs::write(
        &word_file,
        serde_json::to_vec(&json!({
            "said": "Keep-alive order pool drill",
            "at": "2026-12-11T03:00:00Z",
            "given_in": "keepalive-test",
            "acting": ["kalshi"]
        }))
        .expect("json"),
    )
    .expect("write word");

    {
        let writer = TapeWriter::open(dir, TapeConfig::unbounded()).expect("seed tape");
        intake::fixture::declare(&writer, &["kalshi", "loopback-test-issuer"]);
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
        writer.flush().expect("flush seed");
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
    let mut host_overrides = BTreeMap::new();
    host_overrides.insert("kalshi".to_owned(), format!("localhost:{port}"));
    let stop_file = dir.join("stop");
    let cfg = CaptureConfig {
        directory: dir.to_owned(),
        public_origins: Vec::new(),
        credentials: Arc::clone(&creds),
        host_overrides,
        server_overrides: BTreeMap::new(),
        tws: None,
        stop_file: Some(stop_file),
        disk_floor_bytes: 1024,
        archive_dir: None,
        blob_dir: None,
        word_path: Some(word_file),
        trust,
        bus: None,
        enable_feeds: false,
    };

    (cfg, listener, server_cfg)
}
fn command(cid: &str, loss: &str, budget_ns: u64) -> Vec<u8> {
    let now = tape::clock::now().monotonic_ns;
    serde_json::to_vec(&json!({
        "client_order_id": cid,
        "origin": "kalshi",
        "asset": "USD",
        "method": "POST",
        "target": "/trade-api/v2/portfolio/events/orders",
        "worst_debit": loss,
        "worst_loss": loss,
        "deadline_monotonic_ns": now + budget_ns,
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
    .expect("wire")
}

#[test]
fn excess_partial_client_gets_no_permission_and_consumes_no_wal_slot() {
    use std::os::unix::net::UnixStream;
    let dir = scratch("overload");
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("writer");
    let listener = tape::submission::Submissions::bind(&dir).expect("bind");
    let (poll, _wake) = wire::poll::WakeablePoll::new().expect("poll");
    let mut inbox = super::OrderInbox {
        limit: 1,
        ..super::OrderInbox::default()
    };
    let mut first = UnixStream::connect(dir.join(SOCKET_NAME)).expect("first");
    first.write_all(&[2, 0, 0, 0, b'{']).expect("incomplete");
    inbox.wait(&listener, &poll).expect("first");
    let mut excess = UnixStream::connect(dir.join(SOCKET_NAME)).expect("excess");
    excess
        .set_read_timeout(Some(Duration::from_secs(1)))
        .expect("timeout");
    inbox.wait(&listener, &poll).expect("overload");
    let mut reply = Vec::new();
    excess.read_to_end(&mut reply).expect("overload reply");
    assert_eq!(reply[0], 0);
    assert_eq!(&reply[5..], b"submission_overload");
    assert!(inbox.complete.is_empty());
    assert_eq!(inbox.partial.len(), 1);
    first.write_all(b"}").expect("complete");
    inbox.wait(&listener, &poll).expect("ready");
    assert_eq!(inbox.complete.pop_front().expect("one").payload, b"{}");
    assert_eq!(writer.next_seq().0, 0);
    writer.close("test").expect("close");
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn bounded_response_custody() {
    if let Some(path) = std::env::var_os("SEMARB_TEST_AFTER_WIRE_EXIT") {
        leased_drill(std::path::Path::new(&path), "crash");
        panic!("child did not exit after peer read");
    }
    for mode in ["reverse", "stop", "crash", "cooldown"] {
        let dir = scratch(mode);
        if mode == "crash" {
            let mut child =
                std::process::Command::new(std::env::current_exe().expect("test runner"));
            let status = child
                .args([
                    "--exact",
                    "orders::drills::bounded_response_custody",
                    "--nocapture",
                ])
                .env("SEMARB_TEST_AFTER_WIRE_EXIT", &dir)
                .status()
                .expect("launch crash drill");
            assert_eq!(status.code(), Some(37));
            let recovered = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("recover");
            recovered.close("restart").expect("seal");
        } else {
            leased_drill(&dir, mode);
        }
        let mut reader = TapeReader::open(&dir).expect("replay");
        let mut wals = BTreeMap::new();
        let mut completed = Vec::new();
        let mut fold = intake::Fold::declared().expect("checked-in declarations");
        let mut statuses = BTreeMap::new();
        while let Some(env) = reader.read_next().expect("read") {
            assert!(fold.take(&env).decode_error.is_none());
            if let Record::OrderIntent {
                client_order_id, ..
            } = &env.record
            {
                assert!(wals.insert(client_order_id.clone(), env.seq.0).is_none());
            }
            if let Record::OrderOutcome {
                client_order_id,
                status,
                ..
            } = &env.record
            {
                statuses.insert(client_order_id.clone(), *status);
            }
            if matches!(&env.record,Record::Frame{origin,channel,..} if origin=="capture" && channel==intake::transport::CHANNEL)
            {
                let r = intake::transport::decode(&env).expect("timing");
                assert_eq!(r.intent_seq, wals[&r.client_order_id]);
                assert_eq!(r.response_monotonic_ns.is_some(), mode != "stop");
                completed.push(r.client_order_id);
            }
        }
        let held = |id: &str| {
            fold.view().open_reserves().contains_key(&(
                "kalshi".into(),
                "drill-key".into(),
                id.into(),
            ))
        };
        assert!(held("held-0"));
        assert_eq!(wals.len(), 1 + usize::from(mode == "reverse"));
        println!("{mode}: {wals:?} {statuses:?} {completed:?}");
        match mode {
            "reverse" => {
                assert_eq!(completed, ["early-0", "held-0"]);
                assert!(held("early-0"));
                assert_eq!(statuses["over-0"], DispatchStatus::PreSendRefused);
            }
            "crash" => {
                assert!(completed.is_empty() && statuses.is_empty());
            }
            "stop" | "cooldown" => {
                assert_eq!(completed, ["held-0"]);
                assert_eq!(statuses["held-0"], DispatchStatus::WireUncertain);
            }
            _ => unreachable!(),
        }
        fs::remove_dir_all(dir).expect("cleanup");
    }
}

fn leased_drill(dir: &std::path::Path, mode: &'static str) {
    use std::sync::mpsc;
    let (cfg, listener, tls) = seed(dir);
    let (on_wire, arrived) = mpsc::channel();
    let (release, wait) = mpsc::channel();
    let server = thread::spawn(move || {
        let accept = || {
            let (stream, _) = listener.accept().expect("accept");
            stream
                .set_read_timeout(Some(Duration::from_secs(5)))
                .expect("timeout");
            let mut peer = StreamOwned::new(
                ServerConnection::new(Arc::clone(&tls)).expect("TLS"),
                stream,
            );
            let (_, _, body) = read_request(&mut peer).expect("request");
            let request: serde_json::Value = serde_json::from_slice(&body).expect("body");
            (
                request["client_order_id"]
                    .as_str()
                    .expect("client")
                    .to_owned(),
                peer,
            )
        };
        let (id, mut held) = accept();
        assert_eq!(id, "held-0");
        let answer = |peer: &mut StreamOwned<ServerConnection, std::net::TcpStream>| {
            peer.write_all(
                b"HTTP/1.1 201 Created\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
            )
            .expect("201");
            peer.flush().expect("flush");
        };
        if mode == "cooldown" {
            held.write_all(b"HTTP/1.1 429 Too Many Requests\r\nRetry-After: 3\r\nContent-Length: 2\r\nConnection: close\r\n\r\n{").expect("header");
            held.flush().expect("flush");
        }
        on_wire.send(()).expect("arrive");
        if mode == "reverse" {
            let (id, mut early) = accept();
            assert_eq!(id, "early-0");
            answer(&mut early);
        }
        wait.recv_timeout(Duration::from_secs(8)).expect("test end");
        if mode == "reverse" {
            answer(&mut held);
        }
        if mode == "cooldown" {
            held.write_all(b"}").expect("tail");
            held.flush().expect("finish");
        }
    });
    let stop = StopSignal::new();
    let signal = stop.clone();
    let runner = thread::spawn(move || run(cfg, signal));
    let start = Instant::now();
    while !dir.join(SOCKET_NAME).exists() {
        assert!(start.elapsed() < Duration::from_secs(5));
        thread::sleep(Duration::from_millis(1));
    }
    let submitter = Submitter::new(dir);
    let raw = tape::submission::Submitter::new(dir);
    assert_eq!(
        raw.send(&command("uncited", "3.00", 5_000_000_000))
            .expect_err("no receipt")
            .to_string(),
        "submission refused: missing_economic_decision"
    );
    thread::scope(|scope| {
        let first = scope.spawn(|| submitter.send(&command("held", "30.00", 5_000_000_000)));
        arrived.recv_timeout(Duration::from_secs(5)).expect("held");
        if mode == "crash" {
            std::process::exit(37);
        }
        if mode == "stop" {
            stop.trigger("test");
            assert_eq!(
                first
                    .join()
                    .expect("join")
                    .expect("in flight")
                    .split(':')
                    .next(),
                Some("wire_uncertain")
            );
            release.send(()).expect("stop");
            return;
        }
        if mode == "reverse" {
            // A refusal associated with the pending ID would remove the
            // outstanding WAL reserve before its real reply could arrive.
            let malformed = br#"{"origin":"kalshi","client_order_id":"held-0"}"#;
            assert_eq!(
                raw.send(malformed)
                    .expect_err("missing method on duplicate")
                    .to_string(),
                "submission refused: duplicate_client_order_id"
            );
            assert_eq!(
                submitter
                    .send(&command("held", "30.00", 5_000_000_000))
                    .expect_err("duplicate")
                    .to_string(),
                "submission refused: duplicate_client_order_id"
            );
            assert_eq!(
                submitter
                    .send(&command("over", "71.00", 5_000_000_000))
                    .expect_err("overbook")
                    .to_string(),
                "submission refused: insufficient_buying_power"
            );
            let sent = Instant::now();
            assert_eq!(
                submitter
                    .send(&command("early", "3.00", 5_000_000_000))
                    .expect("early"),
                "http 201"
            );
            println!(
                "second linked roundtrip with first withheld {:?}",
                sent.elapsed()
            );
        } else {
            // First final headers are sufficient for the governor. The body is
            // deliberately withheld until after the second local refusal.
            thread::sleep(Duration::from_millis(100));
            let refusal = submitter
                .send(&command("limited", "3.00", 400_000_000))
                .expect_err("cooldown");
            assert!(
                refusal.to_string() == "submission refused: deadline_expired_in_rate_governor"
                    || refusal.to_string() == "submission refused: deadline_expired"
            );
        }
        assert!(!first.is_finished());
        release.send(()).expect("release");
        let result = first.join().expect("join").expect("first");
        if mode == "reverse" {
            assert_eq!(result, "http 201");
        } else {
            assert_eq!(result, "http 429 (uncertain)");
        }
        stop.trigger("test");
    });
    runner.join().expect("join").expect("stop");
    server.join().expect("peer");
}

#[test]
fn persistent_order_http_pool_reuses_live_socket_and_replaces_idle_closed_socket_pre_write() {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

    let dir = scratch("order-keepalive");
    let (cfg, listener, server_cfg) = seed(&dir);
    let stop_file = dir.join("stop");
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

    let runner = thread::spawn(move || run(cfg, StopSignal::new()));
    let sock = dir.join(SOCKET_NAME);
    let runner = await_boundary(&sock, runner);

    let submitter = Submitter::new(&dir);
    let send_order = |cid: &str| submitter.send(&command(cid, "3.00", 5_000_000_000));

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
