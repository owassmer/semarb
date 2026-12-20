//! Order-boundary drills against a loopback venue. Each runs the whole capture process on a
//! seeded tape, so an order is admitted by the one fold and dispatched by the real order thread.
//! Only this unit-test binary accepts `localhost` as the drill account's order destination.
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

use wire::tls::TrustStore;

// The listener publishes its socket atomically after bind. Source loading
// and replay run before publication and share the Linux test worker.
#[cfg(test)]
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

fn catalog_pin(dir: &std::path::Path, code: &str) -> view::custody::PinListing {
    let blobs = tape::blob::BlobStore::for_tape_dir(dir);
    let mut catalog = intake::bus::Publisher::new(
        intake::Fold::with_blob_store(blobs).for_plane(codec::Plane::Catalog),
    );
    let mut reader = TapeReader::open(dir).expect("drill catalog");
    while let Some(env) = reader.read_next().expect("catalog frame") {
        catalog.take(&env).expect("catalog step");
    }
    let view = &catalog.folded().view;
    let listing = view.resolved_listing_by_code("kalshi", code).expect("seeded listing");
    view.extract_pin_listing("kalshi", &listing.agreement, catalog.chain(), None)
        .expect("read contract terms").expect("pin seeded listing")
}

fn run(cfg: CaptureConfig, stop: StopSignal, ticker: Option<&str>) -> Result<String, String> {
    assert!(!cfg.enable_feeds && cfg.tws.is_none());
    assert!(cfg.host_overrides.values().all(|addr| addr
        .split_once(':')
        .is_some_and(|(host, port)| host == "localhost" && port.parse::<u16>().is_ok())));
    // A tape with records on it is a custody history that already exists, so its word names
    // it by its first envelope; an empty one is begun by this run.
    let first = TapeReader::open(&cfg.directory)
        .and_then(|mut reader| reader.read_next())
        .expect("seeded tape");
    if let (Some(first), Some(path)) = (first, cfg.word_path.as_ref()) {
        let bytes = tape::record::encode_envelope(&first).expect("first envelope");
        let mut word: serde_json::Value =
            serde_json::from_slice(&fs::read(path).expect("word")).expect("word json");
        word["tape"] = json!(tape::blob::sha256_bytes(&bytes).to_vec());
        fs::write(path, word.to_string()).expect("word for this tape");
    }
    // Drive the same promotion into custody as the desk's catalog publisher.
    // The pin comes from these recorded declarations, including any halt.
    let target = ticker.map(|code| {
        let pin = catalog_pin(&cfg.directory, code);
        (code, pin)
    });
    crate::run_with(cfg, stop, |sink, streams| {
        if let Some((ticker, pin)) = target {
            sink.writer.append_durable(intake::pin::encode_record(&pin)).expect("pin in custody");
            // Each new connection states its own book after Began and the source declarations.
            let stream = streams.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            assert!(sink.enqueue(
                tape::clock::now(),
                drill_book(stream, ticker),
                tape::retention::StorageClass::Rolling,
            ));
        }
    })
}

use tape::submission::Submitter;

use super::audit::{Auditor, Finding, Verdict};

/// Every order intent on the tape in `dir`, judged by the auditor.
fn audited(dir: &std::path::Path) -> Vec<Finding> {
    let mut auditor =
        Auditor::open(dir, None, tape::blob::BlobStore::for_tape_dir(dir)).expect("auditor");
    let mut findings = Vec::new();
    while let Some(finding) = auditor.judge_next().expect("audit") {
        findings.push(finding);
    }
    findings
}

/// A copy of the tape in `dir` with `edit` applied to each record: the same sequence numbers
/// and stamps, so a reading's cut and clocks mean in the copy what they meant in the original.
fn rewritten(dir: &std::path::Path, label: &str, edit: impl Fn(&mut Record)) -> PathBuf {
    let copy = scratch(label);
    let writer = TapeWriter::open(&copy, TapeConfig::unbounded()).expect("copy");
    let mut reader = TapeReader::open(dir).expect("original");
    while let Some(mut env) = reader.read_next().expect("read") {
        edit(&mut env.record);
        writer
            .append_batch_stamped(vec![(
                env.stamp,
                env.record,
                tape::retention::StorageClass::Permanent,
            )])
            .expect("append");
    }
    writer.close("copied").expect("close");
    copy
}

/// The source declarations a drill's capture runs under: this build's own `rows/sources`, with
/// one statement added to Kalshi's capital-environment term, that `localhost` is a production
/// host. The loopback venue is then a declared destination like any other, and an order to it
/// passes the same check an order to the venue's real host does. The cited documents are the
/// real ones, reached through a link beside the copied declarations.
fn loopback_sources() -> PathBuf {
    static DIR: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    DIR.get_or_init(|| {
        let rows = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../rows");
        let root = PathBuf::from("/tmp").join(format!("sa-cap-rows-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(root.join("sources")).expect("fixture sources");
        for entry in fs::read_dir(&rows).expect("rows") {
            let entry = entry.expect("rows entry");
            if entry.file_name() != "sources" {
                let real = fs::canonicalize(entry.path()).expect("rows path");
                std::os::unix::fs::symlink(real, root.join(entry.file_name())).expect("link");
            }
        }
        for entry in fs::read_dir(rows.join("sources")).expect("sources") {
            let entry = entry.expect("source");
            let mut bytes = fs::read(entry.path()).expect("declaration");
            if entry.file_name() == "kalshi.json" {
                let mut doc: serde_json::Value = serde_json::from_slice(&bytes).expect("kalshi");
                let law = doc["terms"]
                    .as_array_mut()
                    .expect("terms")
                    .iter_mut()
                    .find(|term| term["rule"]["kind"] == "capital_environment")
                    .expect("kalshi's capital-environment term");
                law["rule"]["hosts"]["localhost"] = json!("production");
                bytes = serde_json::to_vec(&doc).expect("kalshi");
            }
            fs::write(root.join("sources").join(entry.file_name()), bytes).expect("copy");
        }
        root.join("sources")
    })
    .clone()
}

/// The word that begins custody of the drill's origin, written before anything the venue states
/// for the drill account, as a trading tape's first start writes it: its trading inception
/// (ACCEPTANCE B2).
fn seed_custody(writer: &TapeWriter) {
    writer
        .append_durable(Record::Word {
            said: "Drill custody begins".to_owned(),
            at: "2026-12-11T03:00:00Z".to_owned(),
            given_in: "drill".to_owned(),
            acting: DRILL_ORIGINS.iter().map(|origin| (*origin).to_owned()).collect(),
            withdrawn_bound: None,
        })
        .expect("seed the word");
}

/// The origins the drill's word names as acting, and so the ones whose sources its session
/// records, as capture records the sources of the origins it holds credentials for.
const DRILL_ORIGINS: [&str; 1] = ["kalshi"];

/// What a session records for the drill account after custody begins, as capture records it
/// for a real Kalshi account, read by Kalshi's declared readers: the source bundle a run writes at
/// its head (Kalshi's declaration and the documents it cites, so the walk's governing sources are
/// retained), the walk of Kalshi's declared position inventory (`rest/positions`, its request and
/// its one page, the last, stating no positions), and the balance. The account opens at that
/// statement with its whole inventory stated.
fn seed_drill_account(writer: &TapeWriter, balance_payload: &[u8]) {
    let bundle = codec::provenance::load_scoped_bundle(&loopback_sources(), |origin| DRILL_ORIGINS.contains(&origin))
        .expect("the drill's source bundle");
    for source in bundle.frames {
        writer
            .append(Record::Frame {
                stream_id: 0,
                origin: source.origin,
                channel: source.channel,
                account: String::new(),
                direction: tape::record::Direction::In,
                kind: 200,
                payload: source.payload,
            })
            .expect("seed the source bundle");
    }
    let base_path = "/trade-api/v2/portfolio/positions?settlement_status=all";
    let request = json!({
        "schema": 1, "origin": "kalshi", "channel": "rest/positions",
        "target": format!("{base_path}&limit=200"), "base_path": base_path,
        "cursor": null, "cursor_param": "cursor", "limit": 200,
        "walk_id": "drill-key:positions", "page": 1
    });
    for (origin, channel, direction, kind, payload) in [
        ("capture", "history/request", tape::record::Direction::Out, 1, serde_json::to_vec(&request).expect("request JSON")),
        ("kalshi", "rest/positions", tape::record::Direction::In, 200, br#"{"market_positions":[],"event_positions":[],"cursor":""}"#.to_vec()),
        ("kalshi", "rest/balance", tape::record::Direction::In, 200, balance_payload.to_vec()),
    ] {
        writer
            .append(Record::Frame {
                stream_id: 1,
                origin: origin.to_owned(),
                channel: channel.to_owned(),
                account: "drill-key".to_owned(),
                direction,
                kind,
                payload,
            })
            .expect("seed the drill account's session");
    }
}

fn drill_book(stream_id: u64, ticker: &str) -> Record {
    Record::Frame { stream_id, origin: "kalshi".to_owned(), channel: "ws/v2".to_owned(),
        account: String::new(), direction: tape::record::Direction::In, kind: 1,
        payload: serde_json::to_vec(&json!({"type":"orderbook_snapshot","sid":1,"seq":1,"msg":{
            "market_ticker":ticker,"yes_dollars_fp":[["0.49","1000.00"]],"no_dollars_fp":[["0.50","1000.00"]]
        }})).expect("book JSON"),
    }
}

/// The guard drills run the boundary themselves. Their single connection owns
/// the book for its entire lifetime, with the same cells and guards as the ledger.
fn drill_socket(
    cells: &Arc<tape::shm::cells::Cells>,
    guards: &Arc<intake::guards::GuardBook>,
) -> intake::book_cells::SocketCells {
    intake::book_cells::SocketCells::of(
        Arc::clone(cells),
        codec::declared().expect("declared codecs"),
        Arc::clone(guards),
        "kalshi",
        "ws/v2",
        "",
        11,
    ).expect("drill order book channel")
}

fn push_book(
    socket: &mut intake::book_cells::SocketCells,
    writer: &TapeWriter,
    frame: Record,
) {
    let env = writer.append_with_class(frame, tape::retention::StorageClass::Rolling)
        .expect("record snapshot");
    let Record::Frame { payload, .. } = &env.record else { panic!("expected frame") };
    socket.frame(payload, env.seq.0, env.stamp);
}

fn scratch(label: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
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
        intake::declarations::declare(&w, &["kalshi"]);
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
        blob_dir: None,
        sources_dir: None,
        word_path: Some(word_file),
        trust: Arc::new(TrustStore::webpki_mozilla()),
        bus: None,
        ops: None,
        enable_feeds: false,
    };
    let stop = StopSignal::new();
    let runner = thread::spawn(move || run(cfg, stop, Some("KXTEST")));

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
    let stated = crate::orders::load_word(&path).expect("a word that names its acting origins");
    assert_eq!(stated.acting, ["kalshi"]);
    assert!(stated.tape.is_none());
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
        intake::declarations::declare(&w, &["kalshi"]);
        let balance_payload = br#"{"balance":5000,"balance_dollars":"50.0000"}"#.to_vec();
        seed_custody(&w);
        w.append(Record::Frame {
                stream_id: 1,
                origin: "kalshi".to_owned(),
                channel: "rest/balance".to_owned(),
                account: "drill-key".to_owned(),
                direction: tape::record::Direction::In,
                kind: 200,
                payload: balance_payload.clone(),
            })
            .expect("seed balance");
        seed_drill_account(&w, &balance_payload);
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
        w.append(drill_book(11, "KXDRILL")).expect("prior book");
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
            // Each connection is served on its own thread, as a venue serves them: the custodian
            // keeps a second connection ready for a cancel, and it must not wait behind the first.
            let (server_cfg, req_counter, received_tx) = (
                Arc::clone(&server_cfg),
                Arc::clone(&req_counter),
                received_tx.clone(),
            );
            thread::spawn(move || {
            stream.set_nonblocking(false).expect("blocking stream");
            let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
            thread::sleep(Duration::from_millis(250));
            let conn = ServerConnection::new(Arc::clone(&server_cfg)).expect("server conn");
            let mut tls = StreamOwned::new(conn, stream);
            let Some((method, target, body)) = read_request(&mut tls) else {
                return;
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
            });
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
        blob_dir: None,
        sources_dir: Some(loopback_sources()),
        word_path: Some(word_file.clone()),
        trust: Arc::clone(&trust),
        bus: None,
        ops: None,
        enable_feeds: false,
    };
    let runner = thread::spawn(move || run(cfg, StopSignal::new(), Some("KXDRILL")));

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
        "cancel_client_order_id":"ord-accept","worst_debit":"0.00","worst_loss":"0.00",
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
            if id == "ord-drop" {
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
            ("ord-accept".into(), DispatchStatus::Accepted),
            ("ord-reject".into(), DispatchStatus::VenueRejected),
            ("ord-drop".into(), DispatchStatus::WireUncertain),
            ("ord-cancel-1".into(), DispatchStatus::Accepted),
        ]
    );

    // The auditor derives each of those admissions again from the recording, with a fold of
    // its own advanced to the cut the intent names. Every intent the order thread wrote is
    // supported by the tape it wrote it to.
    let judged = audited(&dir);
    assert_eq!(
        judged
            .iter()
            .map(|f| (f.client_order_id.as_str(), &f.verdict))
            .collect::<Vec<_>>(),
        [
            ("ord-accept", &Verdict::Supported),
            ("ord-reject", &Verdict::Supported),
            ("ord-drop", &Verdict::Supported),
            ("ord-cancel-1", &Verdict::Supported),
        ]
    );
    // The same recording with one intent changed is contradicted at that intent and nowhere
    // else: a debit the pool's recorded cash does not fund, and a reading that names a cut
    // before the account's balance was on the tape.
    let overdrawn = rewritten(&dir, "audit-overdrawn", |record| {
        if let Record::OrderIntent { client_order_id, worst_debit, .. } = record {
            if client_order_id == "ord-reject" {
                *worst_debit = "1000000.00".to_owned();
            }
        }
    });
    assert_eq!(
        audited(&overdrawn)
            .into_iter()
            .map(|f| (f.client_order_id, f.verdict))
            .collect::<Vec<_>>(),
        [
            ("ord-accept".to_owned(), Verdict::Supported),
            ("ord-reject".to_owned(), Verdict::Contradicted("insufficient_buying_power".to_owned())),
            ("ord-drop".to_owned(), Verdict::Supported),
            ("ord-cancel-1".to_owned(), Verdict::Supported),
        ]
    );
    let early = rewritten(&dir, "audit-early", |record| {
        if let Record::OrderIntent { client_order_id, payload, .. } = record {
            if client_order_id == "ord-accept" {
                let mut meta: serde_json::Value = serde_json::from_slice(payload).expect("meta");
                meta["admitted"]["cut"] = json!(1);
                *payload = serde_json::to_vec(&meta).expect("meta");
            }
        }
    });
    let first = audited(&early).into_iter().next().expect("first intent");
    assert_eq!(first.client_order_id, "ord-accept");
    assert!(matches!(first.verdict, Verdict::Contradicted(_)), "{:?}", first.verdict);
    let unread = rewritten(&dir, "audit-unrecorded", |record| {
        if let Record::OrderIntent { payload, .. } = record {
            let mut meta: serde_json::Value = serde_json::from_slice(payload).expect("meta");
            meta.as_object_mut().expect("object").remove("admitted");
            *payload = serde_json::to_vec(&meta).expect("meta");
        }
    });
    assert!(audited(&unread).iter().all(|f| f.verdict == Verdict::Unrecorded));
    for copy in [overdrawn, early, unread] {
        let _ = fs::remove_dir_all(copy);
    }

    // 5. Append terminal partial-fill OrderState for `ord-accept` (filled=5, terminal=true) AND
    //    then a STALE out-of-order OrderState (filled=0, terminal=true) directly to the tape:
    //    `--word` MUST reject the stale zero-fill status and preserve the filled worst-loss ($8.00)!
    {
        let w = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("append fill open");
        intake::declarations::declare(&w, &["kalshi"]);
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
        blob_dir: None,
        sources_dir: Some(loopback_sources()),
        word_path: Some(restated_word),
        trust,
        bus: None,
        ops: None,
        enable_feeds: false,
    };
    let runner2 = thread::spawn(move || run(cfg2, StopSignal::new(), Some("KXDRILL")));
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
        assert!(of("ord-accept").worst_debit == dollars("8.00"));
        assert!(of("ord-accept").terminal_filled_cut.is_some());
        assert!(of("ord-drop").worst_debit == dollars("10.00"));
    }
    let _ = fs::remove_dir_all(&dir);
}
fn seed(dir: &std::path::Path) -> (CaptureConfig, TcpListener, Arc<ServerConfig>) {
    seed_with(dir, |_| {})
}

/// `seed`, with `then` writing further frames after the seeded book.
fn seed_with(
    dir: &std::path::Path,
    then: impl Fn(&TapeWriter),
) -> (CaptureConfig, TcpListener, Arc<ServerConfig>) {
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
        intake::declarations::declare(&writer, &["kalshi"]);
        let sources_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
        let kalshi_terms = fs::read(sources_dir.join("kalshi.json")).expect("read kalshi.json");
        let balance_payload = br#"{"balance":10000,"portfolio_value":0}"#.to_vec();
        seed_custody(&writer);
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
        writer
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
        seed_drill_account(&writer, &balance_payload);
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
        writer.append(drill_book(11, "KXKA")).expect("prior book");
        then(&writer);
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
        blob_dir: None,
        sources_dir: Some(loopback_sources()),
        word_path: Some(word_file),
        trust,
        bus: None,
        ops: None,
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
    inbox.wait(&listener, &poll, false).expect("first");
    let mut excess = UnixStream::connect(dir.join(SOCKET_NAME)).expect("excess");
    excess
        .set_read_timeout(Some(Duration::from_secs(1)))
        .expect("timeout");
    inbox.wait(&listener, &poll, false).expect("overload");
    let mut reply = Vec::new();
    excess.read_to_end(&mut reply).expect("overload reply");
    assert_eq!(reply[0], 0);
    assert_eq!(&reply[5..], b"submission_overload");
    assert!(inbox.complete.is_empty());
    assert_eq!(inbox.partial.len(), 1);
    first.write_all(b"}").expect("complete");
    inbox.wait(&listener, &poll, false).expect("ready");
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
        assert!(held("held"));
        assert_eq!(wals.len(), 1 + usize::from(mode == "reverse"));
        println!("{mode}: {wals:?} {statuses:?} {completed:?}");
        match mode {
            "reverse" => {
                assert_eq!(completed, ["early", "held"]);
                assert!(held("early"));
                assert_eq!(statuses["over"], DispatchStatus::PreSendRefused);
            }
            "crash" => {
                assert!(completed.is_empty() && statuses.is_empty());
            }
            "stop" | "cooldown" => {
                assert_eq!(completed, ["held"]);
                assert_eq!(statuses["held"], DispatchStatus::WireUncertain);
            }
            _ => unreachable!(),
        }
        fs::remove_dir_all(dir).expect("cleanup");
    }
}

#[cfg(test)]
fn leased_drill(dir: &std::path::Path, mode: &'static str) {
    use std::sync::mpsc;
    let (cfg, listener, tls) = seed(dir);
    let (on_wire, arrived) = mpsc::channel();
    let (release, wait) = mpsc::channel();
    let server = thread::spawn(move || {
        // Every connection is read on its own thread, and the requests are taken in the order
        // they arrive: the custodian also keeps a connection ready that carries none.
        let (asked, requests) = mpsc::channel();
        thread::spawn(move || {
            listener.set_nonblocking(false).expect("blocking listener");
            for stream in listener.incoming() {
                let Ok(stream) = stream else { break };
                let (tls, asked) = (Arc::clone(&tls), asked.clone());
                thread::spawn(move || {
                    stream
                        .set_read_timeout(Some(Duration::from_secs(20)))
                        .expect("timeout");
                    let mut peer =
                        StreamOwned::new(ServerConnection::new(tls).expect("TLS"), stream);
                    let Some((_, _, body)) = read_request(&mut peer) else {
                        return;
                    };
                    let request: serde_json::Value = serde_json::from_slice(&body).expect("body");
                    let id = request["client_order_id"].as_str().expect("client").to_owned();
                    let _ = asked.send((id, peer));
                });
            }
        });
        // The server waits out the custodian's start, however long the machine takes over it:
        // what the drill times is the test's own wait, from the submission, below.
        let patience = Duration::from_secs(60);
        let accept = || requests.recv_timeout(patience).expect("request");
        let (id, mut held) = accept();
        assert_eq!(id, "held");
        let answer = |peer: &mut StreamOwned<ServerConnection, std::net::TcpStream>, id: &str| {
            let body = format!(r#"{{"order_id":"ex-{id}","client_order_id":"{id}","fill_count":"0.00","remaining_count":"5.00","ts_ms":1796885233179}}"#);
            write!(peer, "HTTP/1.1 201 Created\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}", body.len()).expect("201");
            peer.flush().expect("flush");
        };
        if mode == "cooldown" {
            held.write_all(b"HTTP/1.1 429 Too Many Requests\r\nRetry-After: 3\r\nContent-Length: 2\r\nConnection: close\r\n\r\n{").expect("header");
            held.flush().expect("flush");
        }
        on_wire.send(()).expect("arrive");
        if mode == "reverse" {
            let (id, mut early) = accept();
            assert_eq!(id, "early");
            answer(&mut early, "early");
        }
        wait.recv_timeout(patience).expect("test end");
        if mode == "reverse" {
            answer(&mut held, "held");
        }
        if mode == "cooldown" {
            held.write_all(b"}").expect("tail");
            held.flush().expect("finish");
        }
    });
    let stop = StopSignal::new();
    let signal = stop.clone();
    let runner = await_boundary(&dir.join(SOCKET_NAME), thread::spawn(move || run(cfg, signal, Some("KXKA"))));
    let submitter = Submitter::new(dir);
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
            let malformed = br#"{"origin":"kalshi","client_order_id":"held"}"#;
            assert_eq!(
                submitter.send(malformed)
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
    // The connection, in the order accepted, that served each request.
    let served = Arc::new(std::sync::Mutex::new(Vec::<usize>::new()));
    let served_srv = Arc::clone(&served);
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
            let (server_cfg, requests_srv) = (Arc::clone(&server_cfg), Arc::clone(&requests_srv));
            let served_srv = Arc::clone(&served_srv);
            thread::spawn(move || {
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
                served_srv.lock().expect("served").push(conn_num);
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
            });
        }
    });

    let runner = thread::spawn(move || run(cfg, StopSignal::new(), Some("KXKA")));
    let sock = dir.join(SOCKET_NAME);
    let runner = await_boundary(&sock, runner);

    let submitter = Submitter::new(&dir);
    let send_order = |cid: &str| submitter.send(&command(cid, "3.00", 5_000_000_000));

    // The custodian keeps two connections ready: one for orders, and one held for a cancel.
    let both_ready = Instant::now() + Duration::from_secs(10);
    while accepts.load(Ordering::SeqCst) < 2 && Instant::now() < both_ready {
        thread::sleep(Duration::from_millis(5));
    }
    assert_eq!(accepts.load(Ordering::SeqCst), 2, "a connection ready for each purpose");
    // Orders 1 & 2 MUST share ONE persistent TLS socket, the first: the one held for a cancel
    // carries neither (it would end after one request), and neither does the connection the
    // custodian opens to stay ready while the first is in use.
    assert_eq!(send_order("ka-1").expect("ka-1"), "http 201");
    assert_eq!(send_order("ka-2").expect("ka-2"), "http 201");
    assert_eq!(
        *served.lock().expect("served"),
        vec![1, 1],
        "orders 1 and 2 must reuse one persistent pre-warmed TLS connection"
    );
    assert_eq!(requests.load(Ordering::SeqCst), 2);

    // Wait briefly so the server's close_notify + FIN arrives on the idle pooled socket, then send
    // order #3: `check_idle_alive()` MUST replace the socket pre-write so order #3 succeeds cleanly!
    thread::sleep(Duration::from_millis(100));
    assert_eq!(send_order("ka-3").expect("ka-3"), "http 201");
    // The order's socket is replaced by one that was ready, and a connection that has carried
    // no order is still held for a cancel: the custodian opened more than the orders used.
    let served = served.lock().expect("served").clone();
    assert_eq!(served.len(), 3);
    assert!(
        served[2] != 1,
        "stale idle socket must be replaced cleanly pre-write on order 3"
    );
    let carried: std::collections::BTreeSet<usize> = served.iter().copied().collect();
    let spare_by = Instant::now() + Duration::from_secs(10);
    while accepts.load(Ordering::SeqCst) <= carried.len() && Instant::now() < spare_by {
        thread::sleep(Duration::from_millis(5));
    }
    assert!(
        accepts.load(Ordering::SeqCst) > carried.len(),
        "a connection no order has used stays ready for a cancel"
    );
    assert_eq!(requests.load(Ordering::SeqCst), 3);

    fs::write(&stop_file, b"stop").expect("stop file");
    let _ = runner.join().expect("runner join").expect("clean exit");
    server_stop.store(true, Ordering::SeqCst);
    let _ = server.join();
    let _ = fs::remove_dir_all(&dir);
}

/// A 2xx reply whose body the venue's decoder refuses is recorded like any other reply. From
/// that receipt the world state lacks what the venue said about that order, so the origin
/// takes no new order for the rest of the run, with the refused receipt as the stated reason.
/// The orders admitted before it stand, and the recording supports each of them.
#[test]
fn a_reply_the_decoder_refuses_closes_its_origin_to_new_orders_for_the_run() {
    use std::sync::atomic::{AtomicBool, Ordering};

    let dir = scratch("order-undecoded");
    let (cfg, listener, server_cfg) = seed(&dir);
    let stop_file = dir.join("stop");
    let server_stop = Arc::new(AtomicBool::new(false));
    let server_stopped = Arc::clone(&server_stop);
    let server = thread::spawn(move || {
        listener.set_nonblocking(true).expect("nb");
        while !server_stopped.load(Ordering::SeqCst) {
            let stream = match listener.accept() {
                Ok((s, _)) => s,
                Err(err) if err.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(5));
                    continue;
                }
                Err(_) => break,
            };
            let server_cfg = Arc::clone(&server_cfg);
            thread::spawn(move || {
            stream.set_nonblocking(false).expect("blocking");
            let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
            let conn = ServerConnection::new(Arc::clone(&server_cfg)).expect("srv conn");
            let mut tls = StreamOwned::new(conn, stream);
            while let Some((_method, _target, body)) = read_request(&mut tls) {
                let cid = serde_json::from_slice::<serde_json::Value>(&body).expect("json body")
                    ["client_order_id"]
                    .as_str()
                    .expect("cid")
                    .to_owned();
                let payload = if cid == "garbled" {
                    "{".to_owned()
                } else {
                    format!(
                        r#"{{"order_id":"ex-{cid}","client_order_id":"{cid}","fill_count":"0.00","remaining_count":"5.00","ts_ms":1796885233179}}"#
                    )
                };
                let resp = format!(
                    "HTTP/1.1 201 Created\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{payload}",
                    payload.len()
                );
                let _ = tls.write_all(resp.as_bytes());
                let _ = tls.flush();
            }
            });
        }
    });

    let runner = thread::spawn(move || run(cfg, StopSignal::new(), Some("KXKA")));
    let runner = await_boundary(&dir.join(SOCKET_NAME), runner);
    let submitter = Submitter::new(&dir);
    let send_order = |cid: &str| submitter.send(&command(cid, "3.00", 5_000_000_000));

    assert_eq!(send_order("before").expect("before"), "http 201");
    assert!(send_order("garbled").expect("in flight").split_once(": ")
        .is_some_and(|(status, _)| status == "wire_uncertain"));
    let refusal = send_order("after")
        .expect_err("the origin's state has a gap")
        .to_string();
    assert_eq!(
        refusal.split(' ').take(3).collect::<Vec<_>>(),
        ["submission", "refused:", "undecoded_receipt"],
        "{refusal}"
    );

    fs::write(&stop_file, b"stop").expect("stop file");
    let _ = runner.join().expect("runner join").expect("clean exit");
    server_stop.store(true, Ordering::SeqCst);
    let _ = server.join();

    // The refused order has an outcome and no intent; the two before it are supported by the
    // recording, the second because the gap opens only at its own reply.
    let mut outcome = None;
    let mut reader = TapeReader::open(&dir).expect("reader");
    while let Some(env) = reader.read_next().expect("read") {
        match env.record {
            Record::OrderIntent { client_order_id, .. } => assert_ne!(client_order_id, "after"),
            Record::OrderOutcome { client_order_id, status, detail, .. }
                if client_order_id == "after" =>
            {
                outcome = Some((status, detail));
            }
            Record::OrderOutcome { .. }
            | Record::Began { .. }
            | Record::Stopped { .. }
            | Record::Frame { .. }
            | Record::Word { .. }
            | Record::Forecast { .. }
            | Record::EconomicDecision { .. } => {}
        }
    }
    let (status, detail) = outcome.expect("the refusal is on the tape");
    assert_eq!(status, DispatchStatus::PreSendRefused);
    assert_eq!(format!("submission refused: {detail}"), refusal);
    assert_eq!(
        audited(&dir)
            .into_iter()
            .map(|f| (f.client_order_id, f.verdict))
            .collect::<Vec<_>>(),
        [
            ("before".to_owned(), Verdict::Supported),
            ("garbled".to_owned(), Verdict::Supported),
        ]
    );
    let _ = fs::remove_dir_all(&dir);
}

/// A reply to a wrapped order is about the dispatch's venue, not the local
/// recorder. Hold the applier inside a read through the whole completion.
#[test]
fn wrapped_reply_refuses_the_dispatch_origin_before_the_fold_and_on_replay() {
    use super::{http_dispatch, uncertain_dispatch, Dispatch};
    use crate::applier::{spawn_custody, Undecoded};
    use std::sync::mpsc;
    use tape::record::Seq;
    use wire::write::WriteProbe;

    let dir = scratch("wrapped-ack");
    let writer = Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).expect("open"));
    let stop = StopSignal::new();
    let (fold, ledger) = spawn_custody(
        writer.clone(), writer.tap(usize::MAX).expect("tap"), None, &crate::applier::Shared::detached(),
        Arc::new(crate::latency::LatencyRegistry::new()), stop.clone(),
    ).expect("applier");
    let run_id = tape::clock::now().wall_ns;
    writer.append_durable(Record::Began {
        run_id, monotonic_clock: tape::clock::MONOTONIC_CLOCK.into(), binary_sha256: [0; 32],
    }).expect("begin");
    let origin = "polymarket-us";
    let account = "drill-account";
    let client = "wrapped";
    let intent_seq = writer.append_durable(Record::OrderIntent {
        client_order_id: client.into(), origin: origin.into(), account: account.into(),
        asset: "USD".into(), worst_debit: "1.00".into(), worst_loss: "1.00".into(),
        deadline_monotonic_ns: u64::MAX, payload: b"{}".to_vec(),
    }).expect("intent").seq.0;
    let dispatch = Dispatch {
        quote_receipt: None,
        pending: None, client_order_id: client.into(), origin: origin.into(), account: account.into(),
        host: "localhost".into(), port: 443, ack_channel: Some(intake::entry::CHANNEL.into()),
        reply_order_id_path: vec!["id".into()], cancel_native_id: None, run_id, intent_seq,
        probe: WriteProbe::new(|| tape::clock::now().monotonic_ns, u64::MAX, Instant::now()),
        is_cancel: false, cancel_target_client: None,
    };
    let codecs = codec::declared().expect("declared");
    let reply = |body: &[u8]| http_dispatch(wire::http1::Response {
        status: 200, headers: vec![], body: body.to_vec(),
    }, &dispatch, &codecs);
    let ((accepted, ..), native) = reply(br#"{"id":"a","executions":[{"order":{"id":"a"}}]}"#);
    assert_eq!(accepted, DispatchStatus::Accepted);
    assert_eq!(native.as_deref(), Some("a"));
    for bad in [b"".as_slice(), b"{", br#"{"id":""}"#, br#"{"id":"a","executions":{}}"#] {
        let ((status, ..), native) = reply(bad);
        assert_eq!(status, DispatchStatus::WireUncertain);
        assert!(native.is_none());
    }
    let (result, native) = reply(br#"{"id":"a","executions":[{"order":{"id":"b"}}]}"#);
    assert!(native.is_none());
    let (signal, frozen) = mpsc::channel();
    let (resume, wait) = mpsc::channel();
    let blocked = ledger.ask(writer.next_seq(), move |_| {
        signal.send(()).expect("frozen");
        let _ = wait.recv();
    }).expect("freeze");
    frozen.recv_timeout(Duration::from_secs(5)).expect("frozen");
    let finished = dispatch.finish(result, None, &writer, &stop, &ledger, &mut []);
    assert_eq!(finished.status, DispatchStatus::WireUncertain);
    let refusal = ledger.undecoded(origin).expect("blocked before fold");
    assert_eq!(refusal.seq, Seq(intent_seq + 1));
    assert_eq!(ledger.undecoded("capture"), None);
    assert_eq!(ledger.undecoded("kalshi"), None);
    resume.send(()).expect("resume");
    blocked.wait().expect("release");
    assert!(ledger.now(move |f| f.view.open_reserves().contains_key(&(
        origin.into(), account.into(), client.into(),
    ))).expect("reserve"));
    stop.trigger("done");
    writer.close("done").expect("close");
    fold.join().expect("join");
    let mut cold = Undecoded::default();
    let mut reader = TapeReader::open(&dir).expect("read");
    let mut wrapped = false;
    while let Some(env) = reader.read_next().expect("read") {
        cold.note(&env, uncertain_dispatch(&env).as_ref());
        if let Record::Frame { origin: wrapper, channel, payload, .. } = env.record {
            assert_eq!(wrapper, "capture");
            assert_eq!(channel, intake::entry::CHANNEL);
            let actual: intake::entry::Reply = serde_json::from_slice(&payload).expect("wrapper");
            assert_eq!((actual.origin.as_str(), actual.intent_seq, actual.run_id), (origin, intent_seq, run_id));
            wrapped = true;
        }
    }
    assert!(wrapped);
    assert_eq!(cold.of(origin), Some(&refusal));
    assert_eq!(cold.of("capture"), None);
    fs::remove_dir_all(dir).expect("scratch");
}

/// An order request names an order and nothing of the venue's wire. Capture writes the venue's
/// body from the venue's own terms, prices it, admits it and sends it, and the venue receives
/// the body those terms state. A cancel names the order by the id it was entered under.
#[test]
fn an_order_request_reaches_the_venue_as_the_wire_its_terms_state() {
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::mpsc;
    use view::encoding::Encoded;

    let dir = scratch("order-request");
    let (cfg, listener, server_cfg) = seed(&dir);
    // The state a decision below is made on: every seeded record, and the bus chain's digest
    // through them as a follower of capture's bus sees it.
    let (decided_at, chain) = {
        let mut reader = TapeReader::open(&dir).expect("reader");
        let mut publisher = intake::bus::join::Publishers::new(reader.blob_store());
        while let Some(env) = reader.read_next().expect("read") {
            publisher.take(&env).expect("publish");
        }
        (publisher.heads().next(), publisher.chain())
    };
    let stop_file = dir.join("stop");
    let server_stop = Arc::new(AtomicBool::new(false));
    let server_stopped = Arc::clone(&server_stop);
    let (received, at_venue) = mpsc::channel::<(String, String, serde_json::Value)>();
    let server = thread::spawn(move || {
        listener.set_nonblocking(true).expect("nb");
        while !server_stopped.load(Ordering::SeqCst) {
            let stream = match listener.accept() {
                Ok((s, _)) => s,
                Err(err) if err.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(5));
                    continue;
                }
                Err(_) => break,
            };
            let (server_cfg, received) = (Arc::clone(&server_cfg), received.clone());
            thread::spawn(move || {
            stream.set_nonblocking(false).expect("blocking");
            let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
            let conn = ServerConnection::new(Arc::clone(&server_cfg)).expect("srv conn");
            let mut tls = StreamOwned::new(conn, stream);
            while let Some((method, target, body)) = read_request(&mut tls) {
                let body = match serde_json::from_slice::<serde_json::Value>(&body) {
                    Ok(body) => body,
                    Err(_) => serde_json::Value::Null,
                };
                let payload = match body["client_order_id"].as_str() {
                    Some(cid) => format!(
                        r#"{{"order_id":"ex-{cid}","client_order_id":"{cid}","fill_count":"0.00","remaining_count":"5.00","ts_ms":1796885233179}}"#
                    ),
                    None => r#"{"order_id":"ex-typed","reduced_by":"5.00","ts_ms":1796885253069}"#
                        .to_owned(),
                };
                received.send((method, target, body)).expect("venue log");
                let resp = format!(
                    "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{payload}",
                    payload.len()
                );
                let _ = tls.write_all(resp.as_bytes());
                let _ = tls.flush();
            }
            });
        }
    });

    let runner = thread::spawn(move || run(cfg, StopSignal::new(), Some("KXKA")));
    let runner = await_boundary(&dir.join(SOCKET_NAME), runner);
    let submitter = Submitter::new(&dir);
    let send = |request: &view::OrderRequest| {
        let mut bytes = Vec::new();
        request.encode(&mut bytes);
        submitter.send(&bytes)
    };
    let decimal = |text: &str| {
        exact::decimal::read(text.as_bytes(), exact::decimal::Exponents::None).expect("decimal")
    };
    let within = || tape::clock::now().monotonic_ns + 5_000_000_000;
    let enter = |id: &str, code: &[u8]| view::OrderRequest {
        client_order_id: id.to_owned(),
        origin: "kalshi".to_owned(),
        account: None,
        act: view::Act::Enter {
            listing: exact::name::Agreement::of(exact::name::Scoped::of(b"kalshi market", code)),
            intent: view::OrderIntent::BuyLong,
            quantity: decimal("5"),
            limit: decimal("0.5"),
            immediate: false,
            post_only: false,
        },
        deadline_monotonic_ns: within(),
        decision: None,
        guards: Vec::new(),
        contingent: None,
        semantic: None,
    };

    // The venue receives exactly the body a hand-written wire for this order states.
    assert_eq!(send(&enter("typed", b"KXKA")).expect("typed"), "http 200");
    let (method, target, body) = at_venue.recv_timeout(Duration::from_secs(5)).expect("at venue");
    let by_hand: serde_json::Value =
        serde_json::from_slice(&command("typed", "3.00", 5_000_000_000)).expect("wire");
    assert_eq!((method.as_str(), target.as_str()), ("POST", by_hand["target"].as_str().expect("target")));
    assert_eq!(body, by_hand["body"]);

    // A decision cites a cut of the tape. One that cites a cut the tape has not reached was not
    // made on this tape's state and is refused; nothing is sent for it.
    let mut ahead = enter("ahead", b"KXKA");
    ahead.decision = Some(view::DecisionRef { menu: [7; 32], alternative: 0, chain: [9; 32], cut: u64::MAX });
    assert_eq!(
        send(&ahead).expect_err("a later cut").to_string(),
        "submission refused: decision_cites_a_later_cut"
    );
    assert!(at_venue.try_recv().is_err());

    // An unknown listing fails locally. Exercise cannot ask the catalog.
    let tape_dir = dir.clone();
    let (missing, checked) = mpsc::channel();
    let catalog = super::catalog::test_server::LoopbackCatalog::bind(dir.join("catalog"), move |req| {
        let view::custody::CatalogRequest::Pin { origin, listing, at_least } = req else {
            panic!("expected a pin request")
        };
        let mut reader = TapeReader::open(&tape_dir).expect("read catalog tape");
        let mut publisher = intake::bus::Publisher::new(
            intake::Fold::with_blob_store(tape::blob::BlobStore::for_tape_dir(&tape_dir)).for_plane(codec::Plane::Catalog),
        );
        while let Some(env) = reader.read_next().expect("catalog frame") {
            publisher.take(&env).expect("catalog step");
        }
        let cut = publisher.taken();
        assert!(cut >= at_least);
        assert_eq!(listing.id().code(), b"KXNONE");
        assert!(publisher.view().extract_pin_listing(&origin, &listing, publisher.chain(), None)
            .expect("read declaration").is_none());
        missing.send(cut).expect("reported cut");
        view::custody::CatalogReply::Unknown {
            why: "the catalog holds no declaration of this listing at its cut".into(),
            cut,
        }
    }).expect("catalog socket");
    let refused = send(&enter("undeclared", b"KXNONE")).expect_err("no such listing");
    assert_eq!(refused.to_string(), "submission refused: custody_listing_unbound");
    assert!(checked.try_recv().is_err());
    let mut client = super::CatalogClient::new(dir.join("catalog"), StopSignal::new());
    let request = enter("undeclared", b"KXNONE");
    let view::Act::Enter { listing, .. } = request.act else { unreachable!() };
    let Err(reason) = client.pin("kalshi", &listing, 0) else { panic!("accepted unknown listing") };
    let cut = checked.try_recv().expect("catalog consulted");
    assert_eq!(
        reason,
        format!("catalog_unknown@{cut}:the catalog holds no declaration of this listing at its cut")
    );
    drop(catalog);
    // A cancel of an id this desk holds no open order under is refused the same way.
    let cancel = |id: &str, entered: &str| view::OrderRequest {
        client_order_id: id.to_owned(),
        origin: "kalshi".to_owned(),
        account: None,
        act: view::Act::Cancel { client_order_id: entered.to_owned() },
        deadline_monotonic_ns: within(),
        decision: None,
        guards: Vec::new(),
        contingent: None,
        semantic: None,
    };
    // Reuse native requests on the real submission socket. A resumed
    // cancellation has priority even after the entries were classified.
    {
        let path = scratch("cancel-priority");
        fs::create_dir_all(&path).unwrap();
        let lane = tape::submission::Submissions::bind(&path).unwrap();
        let client = Submitter::new(&path);
        let mut inbox = super::OrderInbox::default();
        let enqueue = |inbox: &mut super::OrderInbox, request: view::OrderRequest| {
            let mut bytes = Vec::new();
            request.encode(&mut bytes);
            let pending = client.begin(&bytes).unwrap();
            let peer = lane.try_begin().unwrap().unwrap();
            let mut retained = inbox.payload_bytes();
            inbox.advance(peer, &mut retained);
            assert_eq!(inbox.payload_bytes(), retained);
            (pending, bytes)
        };
        let (_a, first) = enqueue(&mut inbox, enter("first", b"KXKA"));
        let (_b, second) = enqueue(&mut inbox, enter("second", b"KXKA"));
        let (_c, priority) = enqueue(&mut inbox, cancel("priority", "typed"));
        let resumed = inbox.next_order().unwrap();
        assert_eq!(resumed.payload, priority);
        assert_eq!(inbox.entries.len(), 2);
        inbox.complete.push_back(resumed);
        assert_eq!(inbox.next_order().unwrap().payload, priority);
        assert_eq!(inbox.next_order().unwrap().payload, first);
        assert_eq!(inbox.next_order().unwrap().payload, second);
        assert!(inbox.next_order().is_none());
        drop(lane);
        fs::remove_dir_all(path).unwrap();
    }
    assert_eq!(
        send(&cancel("cancel-none", "never-entered")).expect_err("no open order").to_string(),
        "submission refused: cancel_names_no_open_order"
    );
    assert!(at_venue.try_recv().is_err());
    // The order entered above is cancelled by the id it was entered under; the venue is
    // addressed by the id its own reply gave the order.
    assert_eq!(send(&cancel("typed-cancel", "typed")).expect("cancel"), "http 200");
    let (method, target, _) = at_venue.recv_timeout(Duration::from_secs(5)).expect("at venue");
    assert_eq!(method, "DELETE");
    // Kalshi routes a cancel to the order's shard by its market ticker, so the cancel states it.
    assert_eq!(target.rsplit('/').next(), Some("ex-typed?market_ticker=KXKA"));

    // Column zero is a real decision. Only the recorded request can consume it.
    let mut decided = enter("decided", b"KXKA");
    let menu = [3u8; 32];
    decided.decision = Some(view::DecisionRef { menu, alternative: 0, chain, cut: decided_at });
    let mut canonical = decided.clone();
    canonical.deadline_monotonic_ns = 0;
    let mut bytes = Vec::new();
    canonical.encode(&mut bytes);
    let decisions = Submitter::decisions(&dir);
    let cursor: intake::execution::PolicyCursor = serde_json::from_str(
        &decisions.send(br#"{"kind":"policy_cursor"}"#).expect("policy cursor")
    ).unwrap();
    let decision = |published: [u8; 32]| json!({
        "kind": "economic_decision", "schema": tape::record::ECONOMIC_INLINE_SCHEMA,
        "cut": decided_at, "evidence_seqs": [], "decision": {
            "cut": decided_at, "menu": tape::blob::digest_hex(&menu),
            "chain": tape::blob::digest_hex(&published), "acts": [{"column": 0}],
            "issuance": intake::execution::Issuance { cursor: cursor.clone(), content: tape::blob::sha256_bytes(&bytes) },
            "orders": ["decided"], "authorizations": [{
                "cut": decided_at, "menu": menu, "alternative": 0, "chain": published,
                "pin": decided.pin_target(),
                "client_order_id": "decided", "request_sha256": tape::blob::sha256_bytes(&bytes),
                "expires_monotonic_ns": decided.deadline_monotonic_ns,
            }],
        }
    }).to_string();
    assert_eq!(send(&decided).expect_err("no publication").to_string(), "submission refused: unrecorded_decision_order");
    let mut elsewhere = chain;
    elsewhere[0] ^= 1;
    assert_eq!(decisions.send(decision(elsewhere).as_bytes()).expect_err("foreign chain").to_string(), "submission refused: decision_chain_mismatch");
    let ack = decisions.send(decision(chain).as_bytes()).expect("decision");
    let ("recorded", number) = ack.split_once(':').unwrap() else { panic!("decision receipt") };
    let seq: u64 = number.parse().unwrap();
    let mut template = Vec::new();
    view::Exercise { request: canonical, reads: Vec::new() }.encode(&mut template);
    let prepare = json!({"kind":"prepare_grant", "seq":seq, "requests":[template]});
    let ready: intake::execution::GrantReady = serde_json::from_str(
        &decisions.send(prepare.to_string().as_bytes()).expect("prepare"),
    ).unwrap();
    assert_eq!(ready.ready, vec!["decided"]);
    assert!(ready.through > seq);
    let mut changed = decided.clone();
    changed.decision.as_mut().expect("reference").alternative = 1;
    assert_eq!(send(&changed).expect_err("other column").to_string(), "submission refused: decision_reference_mismatch");
    changed = decided.clone();
    changed.deadline_monotonic_ns += 1;
    assert_eq!(send(&changed).expect_err("extended").to_string(), "submission refused: decision_order_expired_or_extended");
    changed = decided.clone();
    if let view::Act::Enter { quantity, .. } = &mut changed.act {
        *quantity = decimal("4");
    }
    assert_eq!(send(&changed).expect_err("other quantity").to_string(), "submission refused: decision_order_changed");
    assert!(at_venue.try_recv().is_err());
    decided.deadline_monotonic_ns -= 1;
    assert_eq!(send(&decided).expect("decided"), "http 200");
    at_venue.recv_timeout(Duration::from_secs(5)).expect("at venue");
    assert!(send(&decided).is_err());
    assert!(at_venue.try_recv().is_err());

    fs::write(&stop_file, b"stop").expect("stop file");
    let _ = runner.join().expect("runner join").expect("clean exit");
    server_stop.store(true, Ordering::SeqCst);
    let _ = server.join();

    // The intent on the tape states what the venue's terms price the body at, and the
    // recording supports it.
    let mut reader = TapeReader::open(&dir).expect("reader");
    let mut priced = None;
    let mut entered_at = None;
    let mut trips = Vec::new();
    let mut fold = intake::Fold::declared().expect("checked-in declarations");
    while let Some(env) = reader.read_next().expect("read") {
        trips.extend(fold.take(&env).routes);
        if let Record::OrderIntent { client_order_id, worst_debit, worst_loss, .. } = env.record {
            if client_order_id == "typed" {
                priced = Some((worst_debit, worst_loss));
                entered_at = Some(env.seq.0);
            }
        }
    }
    // Each order that was written to the venue is one round trip on the bus, joined to its
    // intent by sequence: written, then flushed, then answered, on one clock.
    let [intake::Route::OrderRoundTrip {
        origin,
        client_order_id,
        intent_seq,
        write_start_ns,
        write_end_ns,
        flushed: true,
        receive_ns: Some(receive_ns),
    }, intake::Route::OrderRoundTrip { client_order_id: cancelled, .. }, decided_trips @ ..] = trips.as_slice()
    else {
        panic!("three orders reached the venue, found {} round trips", trips.len());
    };
    assert_eq!(decided_trips.len(), 1);
    assert_eq!((origin.as_str(), client_order_id.as_str()), ("kalshi", "typed"));
    assert_eq!(Some(*intent_seq), entered_at);
    assert!(write_start_ns <= write_end_ns && write_end_ns <= receive_ns);
    assert_eq!(cancelled, "typed-cancel");
    // Five contracts at 0.50 commit 2.50 of principal before any fee, so the bound the terms
    // give is at least that, and for a claim bought outright the worst loss is the debit.
    let (debit, loss) = priced.expect("the typed order's intent");
    assert_eq!(debit, loss);
    assert!(!matches!(
        decimal(&debit).compare(&decimal("2.50")),
        exact::num::Cmp::Less
    ));
    let findings: Vec<_> =
        audited(&dir).into_iter().map(|f| (f.client_order_id, f.verdict)).collect();
    assert_eq!(
        findings[..3],
        [
            ("typed".to_owned(), Verdict::Supported),
            ("typed-cancel".to_owned(), Verdict::Supported),
            ("decided".to_owned(), Verdict::Supported),
        ]
    );
    assert_eq!(findings.len(), 3);
    let forged = rewritten(&dir, "grant-tamper", |r| {
        if let Record::OrderIntent { client_order_id, payload, .. } = r {
            if client_order_id == "decided" {
                let mut meta: serde_json::Value = serde_json::from_slice(payload).expect("meta");
                meta["decision"]["chain"] = json!(elsewhere);
                *payload = serde_json::to_vec(&meta).expect("meta");
            }
        }
    });
    assert_eq!(audited(&forged)[2].verdict, Verdict::Contradicted(format!(
        "the decision cites chain {} at cut {decided_at}; the tape's chain there is {}",
        tape::blob::digest_hex(&elsewhere), tape::blob::digest_hex(&chain)
    )));
    fs::remove_dir_all(forged).expect("tampered tape");
    let _ = fs::remove_dir_all(&dir);
}

/// An order on a listing its venue last called halted is refused at admission with that record
/// as the witness, and nothing reaches the venue. The listing is otherwise one the drill admits
/// (`an_order_request_reaches_the_venue_as_the_wire_its_terms_state`).
#[test]
fn an_order_on_a_listing_its_venue_halted_is_refused_and_nothing_is_sent() {
    let dir = scratch("halted-listing");
    let halted_at = std::cell::Cell::new(0);
    let (cfg, listener, _) = seed_with(&dir, |writer| {
        let halt = writer
            .append(Record::Frame {
                stream_id: 11,
                origin: "kalshi".to_owned(),
                channel: "ws/v2".to_owned(),
                account: String::new(),
                direction: tape::record::Direction::In,
                kind: 1,
                payload: serde_json::to_vec(&json!({"type":"market_lifecycle_v2","sid":2,"seq":1,
                    "msg":{"market_ticker":"KXKA","event_type":"deactivated"}}))
                .expect("lifecycle JSON"),
            })
            .expect("seed the halt");
        halted_at.set(halt.seq.0);
    });
    listener.set_nonblocking(true).expect("nb");
    let stop_file = dir.join("stop");
    let runner = thread::spawn(move || run(cfg, StopSignal::new(), Some("KXKA")));
    let runner = await_boundary(&dir.join(SOCKET_NAME), runner);
    let request = view::OrderRequest {
        client_order_id: "on-halted".to_owned(),
        origin: "kalshi".to_owned(),
        account: None,
        act: view::Act::Enter {
            listing: exact::name::Agreement::of(exact::name::Scoped::of(b"kalshi market", b"KXKA")),
            intent: view::OrderIntent::BuyLong,
            quantity: exact::decimal::read(b"5", exact::decimal::Exponents::None).expect("5"),
            limit: exact::decimal::read(b"0.5", exact::decimal::Exponents::None).expect("0.5"),
            immediate: false,
            post_only: false,
        },
        deadline_monotonic_ns: tape::clock::now().monotonic_ns + 5_000_000_000,
        decision: None,
        guards: Vec::new(),
        contingent: None,
        semantic: None,
    };
    let mut bytes = Vec::new();
    view::encoding::Encoded::encode(&request, &mut bytes);
    let refused = Submitter::new(&dir).send(&bytes).expect_err("a halted listing").to_string();
    assert_eq!(refused, format!("submission refused: listing_halted at {}", halted_at.get()));
    fs::write(&stop_file, b"stop").expect("stop file");
    let _ = runner.join().expect("runner join").expect("clean exit");
    drop(listener);
    // No intent was written for it, so nothing was reserved or sent.
    let mut reader = TapeReader::open(&dir).expect("reader");
    while let Some(env) = reader.read_next().expect("read") {
        if let Record::OrderIntent { client_order_id, .. } = &env.record {
            assert_ne!(client_order_id, "on-halted", "no intent for a refused order");
        }
    }
    let _ = fs::remove_dir_all(&dir);
}

/// Consecutive orders admitted on `as_folded` before the fold takes earlier intents overlay those
/// intents (duplicate IDs, pool cash, displayed liquidity, and `VenueRejected` release), and the
/// offline auditor independently reproduces the exact same overlay from the tape.
#[test]
fn pending_intent_overlay_prevents_double_spend_and_matches_auditor_without_waiting_on_fold() {
    let dir = scratch("pending-overlay");
    let (_cfg, _listener, _) = seed_with(&dir, |writer| {
        // Override KXKA's displayed ask at 0.50 (NO bid 0.50) to 120.00 contracts so depth
        // exhaustion across burst orders is exercised directly alongside $100.00 pool cash.
        writer
            .append(Record::Frame {
                stream_id: 11,
                origin: "kalshi".to_owned(),
                channel: "ws/v2".to_owned(),
                account: String::new(),
                direction: tape::record::Direction::In,
                kind: 1,
                payload: serde_json::to_vec(&json!({
                    "type": "orderbook_snapshot",
                    "sid": 1,
                    "seq": 2,
                    "msg": {
                        "market_ticker": "KXKA",
                        "yes_dollars_fp": [["0.49", "1000.00"]],
                        "no_dollars_fp": [["0.50", "120.00"]]
                    }
                }))
                .expect("book JSON"),
            })
            .expect("seed 120-contract ask");
    });
    let path = crate::applier::cells_path(&dir, None);
    let cells = Arc::new(tape::shm::cells::Cells::create(&path, 1).expect("cells"));
    let (guards, _breaches) = intake::guards::GuardBook::new();
    let mut socket = drill_socket(&cells, &guards);
    let mut publisher = intake::bus::Publisher::new(intake::Fold::exact_with_blob_store(
        tape::blob::BlobStore::for_tape_dir(&dir),
    ));
    let mut reader = TapeReader::open(&dir).expect("read seed");
    while let Some(env) = reader.read_next().expect("next") {
        if let Record::Frame { stream_id: 11, payload, .. } = &env.record {
            socket.frame(payload, env.seq.0, env.stamp);
        }
        if let Some(step) = publisher.take(&env).expect("publish") {
            assert!(step.step.decode_error.is_none(), "{:?}", step.step.decode_error);
        }
    }
    let mut reader = tape::shm::cells::CellsReader::open(&path).expect("open cells");
    let slot = reader.slot("kalshi", b"kalshi market", b"KXKA").expect("KXKA");
    let mut depth = tape::shm::cells::CellRead::default();
    assert!(reader.read(slot, &mut depth));
    let cell = Some((slot, &depth));
    let folded = publisher.folded();
    let cut = folded.view.cut_u64();
    let now = tape::clock::now();
    let local = super::Local {
        wall_ns: now.wall_ns,
        monotonic_ns: now.monotonic_ns,
        host: Some("api.elections.kalshi.com:443".into()),
        credential_account: "drill-key".into(),
        credentialed: true,
        sessions: Default::default(),
    };
    let deadline = now.monotonic_ns + 60_000_000_000;
    let make_req = |id: &str, count: &str, price: &str, debit: &str| {
        json!({
            "client_order_id": id,
            "origin": "kalshi",
            "asset": "USD",
            "method": "POST",
            "target": "/trade-api/v2/portfolio/events/orders",
            "worst_debit": debit,
            "worst_loss": debit,
            "deadline_monotonic_ns": deadline,
            "body": {
                "client_order_id": id,
                "ticker": "KXKA",
                "side": "bid",
                "count": count,
                "price": price,
                "time_in_force": "good_till_canceled",
                "self_trade_prevention_type": "taker_at_cross"
            }
        })
    };

    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open for burst");
    let mut overlay: Vec<super::PendingIntent> = Vec::new();
    let commit_admitted = |writer: &TapeWriter,
                           overlay: &mut Vec<super::PendingIntent>,
                           req: &serde_json::Value,
                           admitted: super::Admitted| {
        let mut meta = json!({
            "method": admitted.method,
            "target": admitted.target,
            "body": req.get("body"),
            "admitted": super::audit::Reading {
                cut: admitted.cut,
                wall_ns: local.wall_ns,
                monotonic_ns: local.monotonic_ns,
                host: admitted.host.clone(),
                broker_client: None,
                cell_witness: admitted.cell_witness,
            },
        });
        if let Some(ref liq) = admitted.liquidity {
            meta["liquidity"] = liq.encoded().expect("encode liquidity");
        }
        // The signed decision cites an exact step. Its later market receipt
        // must still be legal evidence when the following intent replays.
        let encoded = meta.to_string().into_bytes();
        let restored = codec::liquidity::reservation_from_intent(&encoded, &folded.view, depth.receipt + 1)
            .expect("replay the same reservation after a market-only tail")
            .expect("reservation");
        if !restored.uses.is_empty() {
            assert_eq!(restored.cut, (depth.receipt + 1).max(cut));
            let mut forged = meta.clone();
            forged["liquidity"]["cut"] = json!(depth.receipt);
            assert!(codec::liquidity::reservation_from_intent(
                &forged.to_string().into_bytes(), &folded.view, depth.receipt + 1,
            ).is_err());
        }
        let env = writer
            .append_durable(Record::OrderIntent {
                client_order_id: req["client_order_id"].as_str().expect("id").to_owned(),
                origin: "kalshi".to_owned(),
                account: admitted.account.clone(),
                asset: admitted.asset.clone(),
                worst_debit: admitted.worst_debit.clone(),
                worst_loss: admitted.worst_loss.clone(),
                deadline_monotonic_ns: admitted.deadline_monotonic_ns,
                payload: encoded,
            })
            .expect("append intent");
        overlay.push(super::PendingIntent {
            seq: env.seq.0,
            origin: "kalshi".to_owned(),
            account: admitted.account,
            client_order_id: req["client_order_id"].as_str().expect("id").to_owned(),
            asset: exact::name::Asset::of(exact::name::Scoped::of(b"asset", b"USD")),
            worst_debit: admitted.effective_debit,
            listing_code: admitted.listing_code,
            position: admitted.position,
            liquidity: admitted.liquidity.map(|c| c.reservation),
            released: admitted.cancel,
            acted: false,
        });
    };

    // 1. Order 1 crosses 100 of 120 displayed ask depth at 0.50 ($52.00 worst debit).
    let req1 = make_req("ord-1", "100.00", "0.5000", "52.00");
    let adm1 = super::admit_with_overlay_and_cell(folded, &overlay, &req1, &local, cell).expect("ord-1 admitted");
    assert_eq!(adm1.cut, cut);
    commit_admitted(&writer, &mut overlay, &req1, adm1);

    // Duplicate ID against pending overlay is refused without waiting on the fold.
    let Err(dup) = super::admit_with_overlay_and_cell(folded, &overlay, &req1, &local, cell) else {
        panic!("duplicate must be refused");
    };
    assert_eq!(dup.reason, "duplicate_client_order_id");

    // 2. Trying to cross 30 contracts at 0.50 (only 20 remain) fails liquidity even though $16
    //    fits inside the $48 remaining cash.
    let req_depth = make_req("ord-depth", "30.00", "0.5000", "16.00");
    let Err(depth_err) = super::admit_with_overlay_and_cell(folded, &overlay, &req_depth, &local, cell) else {
        panic!("depth exceeded");
    };
    assert_eq!(depth_err.reason, "liquidity_capacity_exceeded");

    // 3. Order 2 crosses the remaining 20 contracts at 0.50 ($11.00 debit; total $63 <= $100).
    let req2 = make_req("ord-2", "20.00", "0.5000", "11.00");
    let adm2 = super::admit_with_overlay_and_cell(folded, &overlay, &req2, &local, cell).expect("ord-2 admitted");
    assert_eq!(adm2.cut, cut);
    commit_admitted(&writer, &mut overlay, &req2, adm2);

    // 4. Passive bid at 0.48 ($40.00 debit; total $103 > $100) fails pool buying power.
    let req_over = make_req("ord-over", "80.00", "0.4800", "40.00");
    let Err(cash_err) = super::admit_with_overlay_and_cell(folded, &overlay, &req_over, &local, cell) else {
        panic!("cash exceeded");
    };
    assert_eq!(cash_err.reason, "insufficient_buying_power");

    // 5. Order 3 passive bid at 0.48 ($30.00 debit; total $93 <= $100) admits, blocking a $10 bid
    //    until Order 3 receives VenueRejected.
    let req_rej = make_req("ord-rej", "60.00", "0.4800", "30.00");
    let adm_rej =
        super::admit_with_overlay_and_cell(folded, &overlay, &req_rej, &local, cell).expect("ord-rej admitted");
    commit_admitted(&writer, &mut overlay, &req_rej, adm_rej);
    super::prepare::check_residual_handoff(&folded.view, &overlay, now.monotonic_ns);

    let req4 = make_req("ord-after-rej", "20.00", "0.4800", "10.00");
    let Err(blocked) = super::admit_with_overlay_and_cell(folded, &overlay, &req4, &local, cell) else {
        panic!("blocked while ord-rej is pending");
    };
    assert_eq!(blocked.reason, "insufficient_buying_power");

    writer
        .append_durable(Record::OrderOutcome {
            client_order_id: "ord-rej".to_owned(),
            origin: "kalshi".to_owned(),
            account: "drill-key".to_owned(),
            status: DispatchStatus::VenueRejected,
            detail: "http 400 rejected".to_owned(),
        })
        .expect("append VenueRejected");
    super::note_pending_outcome(
        &mut overlay,
        "kalshi",
        "drill-key",
        "ord-rej",
        DispatchStatus::VenueRejected,
    );

    // Rejected ID still cannot be reused, while its cash headroom is freed for ord-after-rej.
    let Err(dup_rej) = super::admit_with_overlay_and_cell(folded, &overlay, &req_rej, &local, cell) else {
        panic!("rejected id cannot be reused");
    };
    assert_eq!(dup_rej.reason, "duplicate_client_order_id");

    let adm4 =
        super::admit_with_overlay_and_cell(folded, &overlay, &req4, &local, cell).expect("ord-after-rej admitted");
    commit_admitted(&writer, &mut overlay, &req4, adm4);
    writer.close("overlay-drill").expect("close");

    // Auditor independently derives the exact same overlay from the tape: all 4 intents Supported.
    let verdicts: Vec<_> = audited(&dir)
        .into_iter()
        .map(|f| (f.client_order_id, f.verdict))
        .collect();
    assert_eq!(
        verdicts,
        [
            ("ord-1".to_owned(), Verdict::Supported),
            ("ord-2".to_owned(), Verdict::Supported),
            ("ord-rej".to_owned(), Verdict::Supported),
            ("ord-after-rej".to_owned(), Verdict::Supported),
        ]
    );

    // A decision-free taker binds the exact image admitted from this
    // socket. Moving that same book fences both WAL and dispatch.
    let listing = exact::name::Agreement::of(exact::name::Scoped::of(b"kalshi market", b"KXKA"));
    let request = view::OrderRequest {
        client_order_id: "direct-depth".into(), origin: "kalshi".into(), account: None,
        act: view::Act::Enter {
            listing: listing.clone(), intent: view::OrderIntent::BuyLong,
            quantity: exact::num::Q::one(), limit: exact::decimal::read(
                b"0.50", exact::decimal::Exponents::None,
            ).unwrap(),
            immediate: true, post_only: false,
        },
        deadline_monotonic_ns: deadline, decision: None, guards: Vec::new(), contingent: None, semantic: None,
    };
    let mut inbox = super::OrderInbox { cells_path: Some(path.clone()), ..Default::default() };
    assert!(inbox.read_shm_cell("kalshi", &listing, 2).is_none());
    let (_, image, book) = inbox.read_shm_cell("kalshi", &listing, 1).expect("same run");
    assert_eq!(image.seq, depth.seq);
    let proof = super::prepare::Direct::bind(
        &folded.view, &request, "drill-key", now.wall_ns, Some((book, image.seq)),
    ).expect("direct taker");
    proof.check().expect("unchanged image");
    proof.check_dispatch().expect("unchanged feed");
    let moved = serde_json::to_vec(&json!({
        "type": "orderbook_snapshot", "sid": 1, "seq": 3,
        "msg": {"market_ticker":"KXKA", "yes_dollars_fp":[["0.49","1000.00"]],
                "no_dollars_fp":[["0.50","1.00"]]}
    })).unwrap();
    socket.frame(&moved, cut, tape::clock::now());
    assert_eq!(proof.check(), Err("market_book_changed"));
    assert_eq!(proof.check_dispatch(), Err("market_book_changed"));

    // Adversarial 1: raising ord-1's recorded debit to $95 leaves $5, so Auditor contradicts ord-2.
    let overdrawn = rewritten(&dir, "overlay-overdrawn", |record| {
        if let Record::OrderIntent {
            client_order_id,
            worst_debit,
            ..
        } = record
        {
            if client_order_id == "ord-1" {
                *worst_debit = "95.00".to_owned();
            }
        }
    });
    let over_verdicts: Vec<_> = audited(&overdrawn)
        .into_iter()
        .map(|f| (f.client_order_id, f.verdict))
        .collect();
    assert_eq!(
        over_verdicts[1],
        (
            "ord-2".to_owned(),
            Verdict::Contradicted("insufficient_buying_power".to_owned())
        )
    );

    // Adversarial 2: changing ord-rej's outcome from VenueRejected to Accepted keeps its $30
    // reserve live in Auditor's overlay, contradicting ord-after-rej ($52+$11+$30+$10 = $103).
    let unrejected = rewritten(&dir, "overlay-unrejected", |record| {
        if let Record::OrderOutcome {
            client_order_id,
            status,
            ..
        } = record
        {
            if client_order_id == "ord-rej" {
                *status = DispatchStatus::Accepted;
            }
        }
    });
    let unrej_verdicts: Vec<_> = audited(&unrejected)
        .into_iter()
        .map(|f| (f.client_order_id, f.verdict))
        .collect();
    assert_eq!(
        unrej_verdicts[3],
        (
            "ord-after-rej".to_owned(),
            Verdict::Contradicted("insufficient_buying_power".to_owned())
        )
    );
    let _ = fs::remove_dir_all(&dir);
    let _ = fs::remove_dir_all(&overdrawn);
    let _ = fs::remove_dir_all(&unrejected);
}

#[cfg(test)]
mod guard_cancel_drills {
    use super::*;
    use crate::orders::{extract_reply_order_id, guard_channel, serve_order_boundary_with_planes, GuardBreach, PlaneBoundaryConfig};
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::{mpsc, Barrier};
    use tape::retention::StorageClass;
    use tape::submission::Submissions;
    use view::VenueTermRule;

    #[test]
    fn reply_order_id_path_declarations_extract_venue_ids_for_kalshi_pmus_and_coinbase() {
        let rows = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
        let bundle =
            codec::provenance::load_scoped_bundle(&rows, |_| true).expect("load source bundle");
        let mut paths: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for event in &bundle.declarations {
            if let view::Event::VenueTermDeclared(term) = event {
                if let VenueTermRule::OrderEndpoints(cfg) = &term.rule {
                    paths.insert(term.origin.clone(), cfg.reply_order_id_path.clone());
                }
            }
        }
        assert_eq!(
            paths.get("kalshi").map(Vec::as_slice),
            Some(&["order_id".to_owned()][..])
        );
        assert_eq!(
            paths.get("polymarket-us").map(Vec::as_slice),
            Some(&["id".to_owned()][..])
        );
        assert_eq!(
            paths.get("coinbase").map(Vec::as_slice),
            Some(&["success_response".to_owned(), "order_id".to_owned()][..])
        );

        assert_eq!(
            extract_reply_order_id(
                br#"{"order_id":"k-123","status":"resting"}"#,
                &paths["kalshi"],
            ),
            Some("k-123".to_owned())
        );
        assert_eq!(
            extract_reply_order_id(br#"{"id":"pm-456"}"#, &paths["polymarket-us"]),
            Some("pm-456".to_owned())
        );
        assert_eq!(
            extract_reply_order_id(
                br#"{"success":true,"success_response":{"order_id":"cb-789"}}"#,
                &paths["coinbase"],
            ),
            Some("cb-789".to_owned())
        );
        // Adversarial: empty path, missing field, empty string, and non-string fail closed.
        assert_eq!(extract_reply_order_id(br#"{"id":"x"}"#, &[]), None);
        assert_eq!(
            extract_reply_order_id(br#"{"order_id":""}"#, &paths["kalshi"]),
            None
        );
        assert_eq!(
            extract_reply_order_id(br#"{"order_id":42}"#, &paths["kalshi"]),
            None
        );
        assert_eq!(
            extract_reply_order_id(br#"{"success_response":{}}"#, &paths["coinbase"]),
            None
        );
    }

    #[test]
    fn guard_cancel_fires_under_5ms_with_frozen_fold_handles_cancel_on_ack_and_passes_auditor() {
        let dir = scratch("guard-cancel-m3");
        let _ = fs::remove_dir_all(&dir);
        let (cfg, listener, server_cfg) = seed(&dir);
        let run_id = tape::clock::now().wall_ns;
        let writer =
            Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).expect("open_live"));
        let stop = StopSignal::new();

        // Spawn the real fold applier and seed the exact production source bundle + word.
        let running = crate::applier::spawn_run(
            &writer, None, None, run_id, &Arc::new(crate::latency::LatencyRegistry::new()), &stop,
        ).expect("start both planes");
        let (fold_handle, ledger) = running.custody;

        writer
            .append_durable(Record::Began {
                run_id,
                monotonic_clock: tape::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0; 32],
            })
            .expect("began");
        let bundle =
            codec::provenance::load_scoped_bundle(&loopback_sources(), |origin| origin == "kalshi")
                .expect("loopback bundle");
        let governor = Arc::new(crate::governor::RateGovernor::new());
        let _ = governor.configure_from_term_events(&bundle.declarations);
        for source in bundle.frames {
            writer
                .append_with_class(
                    Record::Frame {
                        stream_id: 99,
                        origin: source.origin,
                        channel: source.channel,
                        account: String::new(),
                        direction: tape::record::Direction::In,
                        kind: 200,
                        payload: source.payload,
                    },
                    StorageClass::Permanent,
                )
                .expect("bundle frame");
        }
        writer
            .append_durable(Record::Word {
                said: "Guard cancel loopback drill".to_owned(),
                at: "2026-12-14T21:00:00Z".to_owned(),
                given_in: "guard-cancel-drill".to_owned(),
                acting: vec!["kalshi".to_owned()],
                withdrawn_bound: None,
            })
            .expect("word");
        let pin = super::catalog_pin(&dir, "KXKA");
        writer.append_durable(intake::pin::encode_record(&pin)).expect("pin in custody");
        let _ = ledger.now(|folded| folded.view.cut_u64()).expect("synced");
        // The drill's books as its sockets state them: the fold holds no market (intake::split), so
        // the boundary reads a taking order's depth, and the guards their books, from these cells.
        let mut market = drill_socket(ledger.cells().expect("ledger cells"), ledger.guards());
        push_book(&mut market, &writer, drill_book(11, "KXKA"));
        let cells_path = crate::applier::cells_path(&dir, None);

        // Loopback TLS server tracking accepted connections, cancel wire arrivals, and a hold gate
        // for testing the in-flight `cancel_on_ack` race on `ord-race`.
        let accepts = Arc::new(AtomicUsize::new(0));
        let server_stop = Arc::new(AtomicBool::new(false));
        let (cancel_tx, cancel_rx) = mpsc::channel::<(String, String, Instant)>();
        let (race_seen_tx, race_seen_rx) = mpsc::channel::<()>();
        let (race_release_tx, race_release_rx) = mpsc::channel::<()>();
        let race_release_rx = Arc::new(std::sync::Mutex::new(race_release_rx));

        let accepts_srv = Arc::clone(&accepts);
        let server_stop_srv = Arc::clone(&server_stop);
        let server = thread::spawn(move || {
            listener.set_nonblocking(true).expect("nb");
            let give_up = Instant::now() + Duration::from_secs(30);
            while !server_stop_srv.load(Ordering::SeqCst) && Instant::now() < give_up {
                let stream = match listener.accept() {
                    Ok((s, _)) => s,
                    Err(err) if err.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(1));
                        continue;
                    }
                    Err(_) => break,
                };
                accepts_srv.fetch_add(1, Ordering::SeqCst);
                let server_cfg = Arc::clone(&server_cfg);
                let cancel_tx = cancel_tx.clone();
                let race_seen_tx = race_seen_tx.clone();
                let race_release_rx = Arc::clone(&race_release_rx);
                thread::spawn(move || {
                    stream.set_nonblocking(false).expect("blocking");
                    let _ = stream.set_read_timeout(Some(Duration::from_secs(10)));
                    let conn = ServerConnection::new(server_cfg).expect("srv conn");
                    let mut tls = StreamOwned::new(conn, stream);
                    while let Some((method, target, body)) = read_request(&mut tls) {
                        if method == "DELETE" {
                            let arrived = Instant::now();
                            let path_part = target.split('?').next().expect("delete target path");
                            let oid = path_part.rsplit('/').next().expect("delete order id");
                            let _ = cancel_tx.send((method, target.clone(), arrived));
                            let payload = format!(
                                r#"{{"order_id":"{oid}","reduced_by":"5.00","ts_ms":1796885253069}}"#
                            );
                            let resp = format!(
                                "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{payload}",
                                payload.len()
                            );
                            let _ = tls.write_all(resp.as_bytes());
                            let _ = tls.flush();
                            continue;
                        }
                        let cid = serde_json::from_slice::<serde_json::Value>(&body)
                            .expect("order json")["client_order_id"]
                            .as_str()
                            .expect("cid")
                            .to_owned();
                        if cid == "ord-rej" {
                            let payload = br#"{"error":{"code":"post_only_cross"}}"#;
                            let resp = format!(
                                "HTTP/1.1 400 Bad Request\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n",
                                payload.len()
                            );
                            let _ = tls.write_all(resp.as_bytes());
                            let _ = tls.write_all(payload);
                            let _ = tls.flush();
                            continue;
                        }
                        if cid == "ord-race" {
                            let _ = race_seen_tx.send(());
                            let _ = race_release_rx.lock().expect("lock").recv();
                        }
                        let order_id = format!("ex-{cid}");
                        let payload = format!(
                            r#"{{"order_id":"{order_id}","client_order_id":"{cid}","fill_count":"0.00","remaining_count":"5.00","ts_ms":1796885233179}}"#
                        );
                        let resp = format!(
                            "HTTP/1.1 201 Created\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{payload}",
                            payload.len()
                        );
                        let _ = tls.write_all(resp.as_bytes());
                        let _ = tls.flush();
                    }
                });
            }
        });

        let (guard_tx, guard_ch) = guard_channel().expect("guard channel");
        let submissions = Submissions::bind(&dir).expect("bind submissions");
        let boundary_writer = Arc::clone(&writer);
        let boundary_ledger = ledger.clone();
        let boundary_creds = Arc::clone(&cfg.credentials);
        let boundary_trust = Arc::clone(&cfg.trust);
        let boundary_overrides = cfg.host_overrides.clone();
        let boundary_gov = Arc::clone(&governor);
        let boundary_stop = stop.clone();
        let boundary = thread::spawn(move || {
            serve_order_boundary_with_planes(
                submissions,
                boundary_writer,
                boundary_ledger,
                boundary_creds,
                boundary_trust,
                boundary_overrides,
                None,
                boundary_gov,
                boundary_stop,
                run_id,
                Some(guard_ch),
                PlaneBoundaryConfig { cells_path: Some(cells_path), ..PlaneBoundaryConfig::default() },
                codec::declared().expect("fixture bindings"),
            );
        });

        // Wait until both pre-warmed connections (Purpose::Order and Purpose::Cancel) are ready.
        let ready_deadline = Instant::now() + Duration::from_secs(10);
        while accepts.load(Ordering::SeqCst) < 2 && Instant::now() < ready_deadline {
            thread::sleep(Duration::from_millis(5));
        }
        assert!(
            accepts.load(Ordering::SeqCst) >= 2,
            "order and cancel sockets pre-warmed"
        );

        let submitter = Submitter::new(&dir);

        // 1. Positive control: enter `ord-fast`, freeze the fold thread solid, fire GuardBreach,
        //    and verify the signed DELETE reaches the loopback server in <5 ms with ZERO fold read.
        assert_eq!(
            submitter
                .send(&command("ord-fast", "3.00", 5_000_000_000))
                .expect("ord-fast"),
            "http 201"
        );
        let freeze_entered = Arc::new(Barrier::new(2));
        let freeze_release = Arc::new(Barrier::new(2));
        let fe_bg = Arc::clone(&freeze_entered);
        let fr_bg = Arc::clone(&freeze_release);
        let freeze_ledger = ledger.clone();
        let freezer = thread::spawn(move || {
            let _ = freeze_ledger.as_folded(move |_| {
                fe_bg.wait();
                fr_bg.wait();
            });
        });
        // Wait until the fold thread is provably blocked inside our closure!
        freeze_entered.wait();

        let breach_sent = Instant::now();
        guard_tx
            .send(GuardBreach {
                client_order_id: "ord-fast".to_owned(),
                origin: "kalshi".to_owned(),
                account: "drill-key".to_owned(),
                cut: 999,
            })
            .expect("send guard breach");
        let (method, target, arrived) = cancel_rx
            .recv_timeout(Duration::from_secs(5))
            .expect("guard cancel reached wire while fold frozen");
        let breach_to_wire = arrived.duration_since(breach_sent);
        println!(
            "guard-cancel breach-to-wire with frozen fold: {} us",
            breach_to_wire.as_micros()
        );
        assert_eq!(method, "DELETE");
        assert_eq!(
            target,
            "/trade-api/v2/portfolio/events/orders/ex-ord-fast?market_ticker=KXKA"
        );
        assert!(
            breach_to_wire < Duration::from_millis(5),
            "guard cancel exceeded 5 ms budget: {:?}",
            breach_to_wire
        );

        // Release the frozen fold.
        freeze_release.wait();
        freezer.join().expect("freezer");

        // 2. Positive control (`cancel_on_ack` in-flight race): submit `ord-race`, trigger breach
        //    while HTTP 201 is withheld, verify zero premature DELETE, then release HTTP 201 and
        //    verify immediate automatic DELETE without a second breach.
        let dir_race = dir.clone();
        let race_submit = thread::spawn(move || {
            Submitter::new(&dir_race)
                .send(&command("ord-race", "3.00", 5_000_000_000))
                .expect("ord-race")
        });
        race_seen_rx
            .recv_timeout(Duration::from_secs(5))
            .expect("server saw ord-race POST");
        guard_tx
            .send(GuardBreach {
                client_order_id: "ord-race".to_owned(),
                origin: "kalshi".to_owned(),
                account: "drill-key".to_owned(),
                cut: 1000,
            })
            .expect("send in-flight breach");
        assert!(
            cancel_rx.recv_timeout(Duration::from_millis(25)).is_err(),
            "no cancel may fire before HTTP 201 supplies the venue order id"
        );
        let ack_released = Instant::now();
        race_release_tx.send(()).expect("release ord-race 201");
        let (race_method, race_target, race_arrived) = cancel_rx
            .recv_timeout(Duration::from_secs(5))
            .expect("cancel_on_ack fired immediately on HTTP 201");
        let ack_to_cancel = race_arrived.duration_since(ack_released);
        println!(
            "guard-cancel cancel_on_ack latency: {} us",
            ack_to_cancel.as_micros()
        );
        assert_eq!(race_method, "DELETE");
        assert_eq!(
            race_target,
            "/trade-api/v2/portfolio/events/orders/ex-ord-race?market_ticker=KXKA"
        );
        assert_eq!(race_submit.join().expect("race thread"), "http 201");

        // 3. Adversarial/idempotency controls: rejected order, duplicate breaches on canceled
        //    orders, and unknown order breach produce zero wire cancels; normal orders still work.
        let rej = submitter
            .send(&command("ord-rej", "3.00", 5_000_000_000))
            .expect_err("ord-rej rejected");
        assert_eq!(
            rej.to_string(),
            "submission refused: http 400 rejected (post_only_cross)"
        );
        for cid in ["ord-fast", "ord-race", "ord-rej", "ord-never-existed"] {
            guard_tx
                .send(GuardBreach {
                    client_order_id: cid.to_owned(),
                    origin: "kalshi".to_owned(),
                    account: "drill-key".to_owned(),
                    cut: 1001,
                })
                .expect("send noop breach");
        }
        assert_eq!(
            submitter
                .send(&command("ord-after", "3.00", 5_000_000_000))
                .expect("ord-after"),
            "http 201"
        );
        assert!(
            cancel_rx.recv_timeout(Duration::from_millis(30)).is_err(),
            "duplicate, rejected, and unknown breaches must emit zero extra wire cancels"
        );

        // Shut down cleanly and verify full Auditor replay on the recorded tape.
        stop.trigger("guard_cancel_drill_done");
        server_stop.store(true, Ordering::SeqCst);
        boundary.join().expect("boundary join");
        writer.close("guard_cancel_drill_done").expect("close");
        fold_handle.join().expect("fold join");
        running.catalog.0.join().expect("catalog join");
        let _ = server.join();

        let findings = audited(&dir);
        let summary: Vec<(String, Verdict)> = findings
            .iter()
            .map(|f| (f.client_order_id.clone(), f.verdict.clone()))
            .collect();
        assert_eq!(
            summary.len(),
            6,
            "expected 4 enters + 2 guard cancels, got {summary:?}"
        );
        for (cid, verdict) in &summary {
            assert_eq!(
                *verdict,
                Verdict::Supported,
                "intent {cid} was not Supported: {verdict:?}"
            );
        }

        // The second recorded intent is the guard cancel for `ord-fast`.
        let gc_fast_id = findings[1].client_order_id.clone();

        // Adversarial audit 1: rewriting a guard cancel's admitted cut to 0 must be Contradicted.
        let bad_cut = rewritten(&dir, "guard-cancel-bad-cut", |record| {
            if let Record::OrderIntent {
                client_order_id,
                payload,
                ..
            } = record
            {
                if *client_order_id == gc_fast_id {
                    let mut meta: serde_json::Value =
                        serde_json::from_slice(payload).expect("meta");
                    meta["admitted"]["cut"] = json!(0);
                    *payload = meta.to_string().into_bytes();
                }
            }
        });
        let bad_cut_finding = audited(&bad_cut)
            .into_iter()
            .find(|f| f.client_order_id == gc_fast_id)
            .expect("bad cut finding");
        assert!(
            matches!(bad_cut_finding.verdict, Verdict::Contradicted(_)),
            "forged guard-cancel cut 0 must be Contradicted, got {:?}",
            bad_cut_finding.verdict
        );

        // Adversarial audit 2: forging a nonexistent venue order_id in a guard cancel's target
        // must fail closed as Contradicted("cancel_post_encumbrance_unproven").
        let forged_target = rewritten(&dir, "guard-cancel-forged-target", |record| {
            if let Record::OrderIntent {
                client_order_id,
                payload,
                ..
            } = record
            {
                if *client_order_id == gc_fast_id {
                    let mut meta: serde_json::Value =
                        serde_json::from_slice(payload).expect("meta");
                    meta["target"] = json!(
                        "/trade-api/v2/portfolio/events/orders/ex-forged?market_ticker=KXKA"
                    );
                    *payload = meta.to_string().into_bytes();
                }
            }
        });
        let forged_finding = audited(&forged_target)
            .into_iter()
            .find(|f| f.client_order_id == gc_fast_id)
            .expect("forged target finding");
        assert_eq!(
            forged_finding.verdict,
            Verdict::Contradicted("cancel_post_encumbrance_unproven".to_owned())
        );

        let _ = fs::remove_dir_all(&dir);
        let _ = fs::remove_dir_all(&bad_cut);
        let _ = fs::remove_dir_all(&forged_target);
    }

    #[test]
    fn live_market_lane_breach_on_order_request_guards_fires_cancel_and_passes_auditor() {
        use exact::name::{Agreement, Scoped};
        use exact::num::{PosMag, PosQ, Sign, Q};
        use view::{Act, GuardSource, OrderIntent, OrderRequest, QuoteGuard};

        let dir = scratch("guard-lane-m3");
        let _ = fs::remove_dir_all(&dir);
        let (cfg, listener, server_cfg) = seed(&dir);
        let run_id = tape::clock::now().wall_ns;
        let writer =
            Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).expect("open_live"));
        let stop = StopSignal::new();

        let running = crate::applier::spawn_run(
            &writer, None, None, run_id, &Arc::new(crate::latency::LatencyRegistry::new()), &stop,
        ).expect("start both planes");
        let (fold_handle, ledger) = running.custody;

        writer
            .append_durable(Record::Began {
                run_id,
                monotonic_clock: tape::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0; 32],
            })
            .expect("began");
        let bundle =
            codec::provenance::load_scoped_bundle(&loopback_sources(), |origin| origin == "kalshi")
                .expect("loopback bundle");
        let governor = Arc::new(crate::governor::RateGovernor::new());
        let _ = governor.configure_from_term_events(&bundle.declarations);
        for source in bundle.frames {
            writer
                .append_with_class(
                    Record::Frame {
                        stream_id: 99,
                        origin: source.origin,
                        channel: source.channel,
                        account: String::new(),
                        direction: tape::record::Direction::In,
                        kind: 200,
                        payload: source.payload,
                    },
                    StorageClass::Permanent,
                )
                .expect("bundle frame");
        }
        writer
            .append_durable(Record::Word {
                said: "Live MarketLane guard drill".to_owned(),
                at: "2026-12-14T21:00:00Z".to_owned(),
                given_in: "guard-lane-drill".to_owned(),
                acting: vec!["kalshi".to_owned()],
                withdrawn_bound: None,
            })
            .expect("word");
        let pin = super::catalog_pin(&dir, "KXKA");
        writer.append_durable(intake::pin::encode_record(&pin)).expect("pin in custody");
        let _ = ledger.now(|folded| folded.view.cut_u64()).expect("synced");
        // The drill's books as its sockets state them: the fold holds no market (intake::split), so
        // the boundary reads a taking order's depth, and the guards their books, from these cells.
        let mut market = drill_socket(ledger.cells().expect("ledger cells"), ledger.guards());
        push_book(&mut market, &writer, drill_book(11, "KXKA"));
        let cells_path = crate::applier::cells_path(&dir, None);

        let accepts = Arc::new(AtomicUsize::new(0));
        let server_stop = Arc::new(AtomicBool::new(false));
        let (cancel_tx, cancel_rx) = mpsc::channel::<(String, String, Instant)>();
        let accepts_srv = Arc::clone(&accepts);
        let server_stop_srv = Arc::clone(&server_stop);
        let server = thread::spawn(move || {
            listener.set_nonblocking(true).expect("nb");
            let give_up = Instant::now() + Duration::from_secs(30);
            while !server_stop_srv.load(Ordering::SeqCst) && Instant::now() < give_up {
                let stream = match listener.accept() {
                    Ok((s, _)) => s,
                    Err(err) if err.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(1));
                        continue;
                    }
                    Err(_) => break,
                };
                accepts_srv.fetch_add(1, Ordering::SeqCst);
                let server_cfg = Arc::clone(&server_cfg);
                let cancel_tx = cancel_tx.clone();
                thread::spawn(move || {
                    stream.set_nonblocking(false).expect("blocking");
                    let _ = stream.set_read_timeout(Some(Duration::from_secs(10)));
                    let conn = ServerConnection::new(server_cfg).expect("srv conn");
                    let mut tls = StreamOwned::new(conn, stream);
                    while let Some((method, target, body)) = read_request(&mut tls) {
                        if method == "DELETE" {
                            let arrived = Instant::now();
                            let path_part = target.split('?').next().expect("delete path");
                            let oid = path_part.rsplit('/').next().expect("delete oid");
                            let _ = cancel_tx.send((method, target.clone(), arrived));
                            let payload = format!(
                                r#"{{"order_id":"{oid}","reduced_by":"5.00","ts_ms":1796885253069}}"#
                            );
                            let resp = format!(
                                "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{payload}",
                                payload.len()
                            );
                            let _ = tls.write_all(resp.as_bytes());
                            let _ = tls.flush();
                            continue;
                        }
                        let cid = serde_json::from_slice::<serde_json::Value>(&body)
                            .expect("order json")["client_order_id"]
                            .as_str()
                            .expect("cid")
                            .to_owned();
                        let payload = format!(
                            r#"{{"order_id":"ex-{cid}","client_order_id":"{cid}","fill_count":"0.00","remaining_count":"5.00","ts_ms":1796885233179}}"#
                        );
                        let resp = format!(
                            "HTTP/1.1 201 Created\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{payload}",
                            payload.len()
                        );
                        let _ = tls.write_all(resp.as_bytes());
                        let _ = tls.flush();
                    }
                });
            }
        });

        // Production wiring: `guards: None` — breaches come strictly from `ledger.take_guard_breaches()`
        // driven by `MarketLane` checking the `OrderRequest.guards` registered on enter!
        let submissions = Submissions::bind(&dir).expect("bind submissions");
        let boundary_writer = Arc::clone(&writer);
        let boundary_ledger = ledger.clone();
        let boundary_creds = Arc::clone(&cfg.credentials);
        let boundary_trust = Arc::clone(&cfg.trust);
        let boundary_overrides = cfg.host_overrides.clone();
        let boundary_gov = Arc::clone(&governor);
        let boundary_stop = stop.clone();
        let boundary = thread::spawn(move || {
            serve_order_boundary_with_planes(
                submissions,
                boundary_writer,
                boundary_ledger,
                boundary_creds,
                boundary_trust,
                boundary_overrides,
                None,
                boundary_gov,
                boundary_stop,
                run_id,
                None,
                PlaneBoundaryConfig { cells_path: Some(cells_path), ..PlaneBoundaryConfig::default() },
                codec::declared().expect("fixture bindings"),
            );
        });

        let ready_deadline = Instant::now() + Duration::from_secs(10);
        while accepts.load(Ordering::SeqCst) < 2 && Instant::now() < ready_deadline {
            thread::sleep(Duration::from_millis(5));
        }
        assert!(accepts.load(Ordering::SeqCst) >= 2);

        let ratio = |num: u64, den: u64| {
            Q::Of {
                sign: Sign::Pos,
                size: PosQ::of(
                    PosMag::from_u64(num).expect("num"),
                    PosMag::from_u64(den).expect("den"),
                ),
            }
        };
        let listing = Agreement::of(Scoped::of(b"kalshi market", b"KXKA"));
        let req = OrderRequest {
            client_order_id: "ord-lane".to_owned(),
            origin: "kalshi".to_owned(),
            account: Some("drill-key".to_owned()),
            act: Act::Enter {
                listing: listing.clone(),
                intent: OrderIntent::BuyLong,
                quantity: Q::from_u64(5),
                limit: ratio(45, 100),
                immediate: false,
                post_only: true,
            },
            deadline_monotonic_ns: tape::clock::now().monotonic_ns + 5_000_000_000,
            decision: None,
            guards: vec![QuoteGuard {
                source: GuardSource::Book {
                    origin: "kalshi".to_owned(),
                    listing,
                },
                low: Some(ratio(46, 100)),
                high: None,
            }],
            contingent: None,
            semantic: None,
        };
        let mut encoded = Vec::new();
        view::encoding::Encoded::encode(&req, &mut encoded);
        assert_eq!(
            Submitter::new(&dir).send(&encoded).expect("ord-lane"),
            "http 201"
        );

        // The socket that stated KXKA's book (stream 11, the seed's) states a snapshot dropping the
        // best YES bid from 0.49 to 0.40 (< 0.46). Its writer checks the book's guards on its own
        // thread as it writes the cell, and the breach wakes the boundary to fire the DELETE.
        let pushed = Instant::now();
        push_book(
            &mut market,
            &writer,
            Record::Frame {
                stream_id: 11,
                origin: "kalshi".to_owned(),
                channel: "ws/v2".to_owned(),
                account: String::new(),
                direction: tape::record::Direction::In,
                kind: 1,
                payload: br#"{"type":"orderbook_snapshot","sid":1,"seq":2,"msg":{"market_ticker":"KXKA","yes_dollars_fp":[["0.4000","20.00"]],"no_dollars_fp":[["0.5000","20.00"]]}}"#.to_vec(),
            },
        );

        let (method, target, arrived) = cancel_rx
            .recv_timeout(Duration::from_secs(5))
            .expect("the socket writer's guard breach fired the cancel");
        println!(
            "live MarketLane book-snapshot-to-wire guard cancel: {} us",
            arrived.duration_since(pushed).as_micros()
        );
        assert_eq!(method, "DELETE");
        assert_eq!(
            target,
            "/trade-api/v2/portfolio/events/orders/ex-ord-lane?market_ticker=KXKA"
        );

        stop.trigger("guard_lane_drill_done");
        server_stop.store(true, Ordering::SeqCst);
        boundary.join().expect("boundary join");
        writer.close("guard_lane_drill_done").expect("close");
        fold_handle.join().expect("fold join");
        running.catalog.0.join().expect("catalog join");
        let _ = server.join();

        let findings = audited(&dir);
        assert_eq!(findings.len(), 2, "enter + MarketLane guard cancel");
        assert_eq!(findings[0].verdict, Verdict::Supported);
        assert_eq!(findings[1].verdict, Verdict::Supported);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn semantic_guard_refuses_stale_pre_send_and_cancels_resting_on_catalog_rule_edit() {
        use exact::name::{Agreement, Scoped};
        use exact::num::{PosMag, PosQ, Sign, Q};
        use view::{Act, OrderIntent, OrderRequest, SemanticGuard};

        let dir = scratch("semantic-guard-drill");
        let _ = fs::remove_dir_all(&dir);
        let (cfg, listener, server_cfg) = seed(&dir);
        let run_id = tape::clock::now().wall_ns;
        let writer =
            Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).expect("open_live"));
        let stop = StopSignal::new();

        let running = crate::applier::spawn_run(
            &writer, None, None, run_id, &Arc::new(crate::latency::LatencyRegistry::new()), &stop,
        ).expect("start both planes");
        let (fold_handle, ledger) = running.custody;

        writer
            .append_durable(Record::Began {
                run_id,
                monotonic_clock: tape::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0; 32],
            })
            .expect("began");
        let bundle =
            codec::provenance::load_scoped_bundle(&loopback_sources(), |origin| origin == "kalshi")
                .expect("loopback bundle");
        let governor = Arc::new(crate::governor::RateGovernor::new());
        let _ = governor.configure_from_term_events(&bundle.declarations);
        for source in bundle.frames {
            writer
                .append_with_class(
                    Record::Frame {
                        stream_id: 99,
                        origin: source.origin,
                        channel: source.channel,
                        account: String::new(),
                        direction: tape::record::Direction::In,
                        kind: 200,
                        payload: source.payload,
                    },
                    StorageClass::Permanent,
                )
                .expect("bundle frame");
        }
        writer
            .append_durable(Record::Word {
                said: "SemanticGuard pre-send and resting cancel drill".to_owned(),
                at: "2026-12-14T21:00:00Z".to_owned(),
                given_in: "semantic-guard-drill".to_owned(),
                acting: vec!["kalshi".to_owned()],
                withdrawn_bound: None,
            })
            .expect("word");
        let pin = super::catalog_pin(&dir, "KXKA");
        writer.append_durable(intake::pin::encode_record(&pin)).expect("pin in custody");
        let listing = Agreement::of(Scoped::of(b"kalshi market", b"KXKA"));
        let decl_key = view::declaration_key(b'L', listing.id());
        let actual_digest = ledger
            .now({
                let decl_key = decl_key.clone();
                move |folded| folded.view.semantic_declared(&decl_key).copied()
            })
            .expect("synced")
            .expect("KXKA declaration digest in custody");
        let cells_path = crate::applier::cells_path(&dir, None);

        let accepts = Arc::new(AtomicUsize::new(0));
        let server_stop = Arc::new(AtomicBool::new(false));
        let (cancel_tx, cancel_rx) = mpsc::channel::<(String, String, Instant)>();
        let accepts_srv = Arc::clone(&accepts);
        let server_stop_srv = Arc::clone(&server_stop);
        let server = thread::spawn(move || {
            listener.set_nonblocking(true).expect("nb");
            let give_up = Instant::now() + Duration::from_secs(30);
            while !server_stop_srv.load(Ordering::SeqCst) && Instant::now() < give_up {
                let stream = match listener.accept() {
                    Ok((s, _)) => s,
                    Err(err) if err.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(1));
                        continue;
                    }
                    Err(_) => break,
                };
                accepts_srv.fetch_add(1, Ordering::SeqCst);
                let server_cfg = Arc::clone(&server_cfg);
                let cancel_tx = cancel_tx.clone();
                thread::spawn(move || {
                    stream.set_nonblocking(false).expect("blocking");
                    let _ = stream.set_read_timeout(Some(Duration::from_secs(10)));
                    let conn = ServerConnection::new(server_cfg).expect("srv conn");
                    let mut tls = StreamOwned::new(conn, stream);
                    while let Some((method, target, body)) = read_request(&mut tls) {
                        if method == "DELETE" {
                            let arrived = Instant::now();
                            let path_part = target.split('?').next().expect("delete path");
                            let oid = path_part.rsplit('/').next().expect("delete oid");
                            let _ = cancel_tx.send((method, target.clone(), arrived));
                            let payload = format!(
                                r#"{{"order_id":"{oid}","reduced_by":"5.00","ts_ms":1796885253069}}"#
                            );
                            let resp = format!(
                                "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{payload}",
                                payload.len()
                            );
                            let _ = tls.write_all(resp.as_bytes());
                            let _ = tls.flush();
                            continue;
                        }
                        let cid = serde_json::from_slice::<serde_json::Value>(&body)
                            .expect("order json")["client_order_id"]
                            .as_str()
                            .expect("cid")
                            .to_owned();
                        let payload = format!(
                            r#"{{"order_id":"ex-{cid}","client_order_id":"{cid}","fill_count":"0.00","remaining_count":"5.00","ts_ms":1796885233179}}"#
                        );
                        let resp = format!(
                            "HTTP/1.1 201 Created\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{payload}",
                            payload.len()
                        );
                        let _ = tls.write_all(resp.as_bytes());
                        let _ = tls.flush();
                    }
                });
            }
        });

        let submissions = Submissions::bind(&dir).expect("bind submissions");
        let boundary_writer = Arc::clone(&writer);
        let boundary_ledger = ledger.clone();
        let boundary_creds = Arc::clone(&cfg.credentials);
        let boundary_trust = Arc::clone(&cfg.trust);
        let boundary_overrides = cfg.host_overrides.clone();
        let boundary_gov = Arc::clone(&governor);
        let boundary_stop = stop.clone();
        let boundary = thread::spawn(move || {
            serve_order_boundary_with_planes(
                submissions,
                boundary_writer,
                boundary_ledger,
                boundary_creds,
                boundary_trust,
                boundary_overrides,
                None,
                boundary_gov,
                boundary_stop,
                run_id,
                None,
                PlaneBoundaryConfig { cells_path: Some(cells_path), ..PlaneBoundaryConfig::default() },
                codec::declared().expect("fixture bindings"),
            );
        });

        let ready_deadline = Instant::now() + Duration::from_secs(10);
        while accepts.load(Ordering::SeqCst) < 2 && Instant::now() < ready_deadline {
            thread::sleep(Duration::from_millis(5));
        }
        assert!(accepts.load(Ordering::SeqCst) >= 2);

        let ratio = |num: u64, den: u64| {
            Q::Of {
                sign: Sign::Pos,
                size: PosQ::of(
                    PosMag::from_u64(num).expect("num"),
                    PosMag::from_u64(den).expect("den"),
                ),
            }
        };
        let make_req = |id: &str, sem: SemanticGuard| {
            let req = OrderRequest {
                client_order_id: id.to_owned(),
                origin: "kalshi".to_owned(),
                account: Some("drill-key".to_owned()),
                act: Act::Enter {
                    listing: listing.clone(),
                    intent: OrderIntent::BuyLong,
                    quantity: Q::from_u64(5),
                    limit: ratio(45, 100),
                    immediate: false,
                    post_only: true,
                },
                deadline_monotonic_ns: tape::clock::now().monotonic_ns + 5_000_000_000,
                decision: None,
                guards: Vec::new(),
                contingent: None,
                semantic: Some(sem),
            };
            let mut bytes = Vec::new();
            view::encoding::Encoded::encode(&req, &mut bytes);
            bytes
        };
        let now_wall = tape::clock::now().wall_ns;
        let lx_key = view::scoped_key(listing.id());

        // Adversarial 1: expired `valid_until_ns` refuses pre-send before touching the wire.
        let expired_bytes = make_req(
            "ord-sem-exp",
            SemanticGuard {
                declarations: vec![(decl_key.clone(), actual_digest)],
                open_listings: vec![lx_key.clone()],
                sources: Vec::new(),
                valid_until_ns: Some(now_wall - 1),
                sem_gens: Vec::new(),
            },
        );
        let exp_err = Submitter::new(&dir).send(&expired_bytes).expect_err("expired guard must refuse").to_string();
        assert_eq!(exp_err, "submission refused: semantic_guard_expired");

        // Adversarial 2: mismatched declaration digest refuses pre-send before touching the wire.
        let mut bad_digest = actual_digest;
        bad_digest[0] ^= 0xff;
        let stale_bytes = make_req(
            "ord-sem-stale",
            SemanticGuard {
                declarations: vec![(decl_key.clone(), bad_digest)],
                open_listings: vec![lx_key.clone()],
                sources: Vec::new(),
                valid_until_ns: Some(now_wall + 60_000_000_000),
                sem_gens: Vec::new(),
            },
        );
        let stale_err = Submitter::new(&dir).send(&stale_bytes).expect_err("stale declaration digest must refuse").to_string();
        assert_eq!(stale_err, "submission refused: semantic_guard_declaration_changed");

        // Positive: valid SemanticGuard enters cleanly (HTTP 201) and registers on GuardBook.
        let valid_bytes = make_req(
            "ord-sem-live",
            SemanticGuard {
                declarations: vec![(decl_key, actual_digest)],
                open_listings: vec![lx_key],
                sources: Vec::new(),
                valid_until_ns: Some(now_wall + 60_000_000_000),
                sem_gens: Vec::new(),
            },
        );
        assert_eq!(
            Submitter::new(&dir).send(&valid_bytes).expect("valid semantic guard enters"),
            "http 201"
        );

        // Live catalog-plane rule edit for KXKA arrives on the tape: catalog applier -> MarketLane
        // -> GuardBook::check detects the changed declaration digest and immediately fires DELETE!
        let pushed = Instant::now();
        writer
            .append_with_class(
                Record::Frame {
                    stream_id: 99,
                    origin: "kalshi".to_owned(),
                    channel: "rest/events".to_owned(),
                    account: String::new(),
                    direction: tape::record::Direction::In,
                    kind: 200,
                    payload: serde_json::json!({
                        "events": [{
                            "event_ticker": "EVKA",
                            "series_ticker": "KXKA",
                            "title": "Amended KXKA rules",
                            "markets": [{
                                "ticker": "KXKA",
                                "event_ticker": "EVKA",
                                "title": "Amended KXKA market",
                                "rules_primary": "Amended governing settlement text v2",
                                "status": "active",
                                "can_close_early": false,
                                "fractional_trading_enabled": true,
                                "price_ranges": [{
                                    "start": "0.0000",
                                    "end": "1.0000",
                                    "step": "0.0100"
                                }]
                            }]
                        }]
                    })
                    .to_string()
                    .into_bytes(),
                },
                StorageClass::Permanent,
            )
            .expect("append amended KXKA catalog frame");

        let (method, target, arrived) = cancel_rx
            .recv_timeout(Duration::from_secs(5))
            .expect("catalog-plane rule edit must trigger wire DELETE cancel");
        println!(
            "live catalog-plane SemanticGuard rule-edit-to-wire cancel: {} us",
            arrived.duration_since(pushed).as_micros()
        );
        assert_eq!(method, "DELETE");
        assert_eq!(
            target,
            "/trade-api/v2/portfolio/events/orders/ex-ord-sem-live?market_ticker=KXKA"
        );

        stop.trigger("semantic_guard_drill_done");
        server_stop.store(true, Ordering::SeqCst);
        boundary.join().expect("boundary join");
        writer.close("semantic_guard_drill_done").expect("close");
        fold_handle.join().expect("fold join");
        running.catalog.0.join().expect("catalog join");
        let _ = server.join();

        let findings = audited(&dir);
        assert_eq!(findings.len(), 2, "enter + SemanticGuard cancel");
        assert_eq!(findings[0].verdict, Verdict::Supported);
        assert_eq!(findings[1].verdict, Verdict::Supported);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn semgen_shm_refutation_refuses_pre_send_and_cancels_resting_order_on_cross_claim_invalidation() {
        use exact::name::{Agreement, Scoped};
        use exact::num::{PosMag, PosQ, Sign, Q};
        use view::{Act, OrderIntent, OrderRequest, SemanticGuard};

        let dir = scratch("semgen-shm-drill");
        let _ = fs::remove_dir_all(&dir);
        let (cfg, listener, server_cfg) = seed(&dir);
        let run_id = tape::clock::now().wall_ns;
        let writer =
            Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).expect("open_live"));
        let stop = StopSignal::new();

        let running = crate::applier::spawn_run(
            &writer, None, None, run_id, &Arc::new(crate::latency::LatencyRegistry::new()), &stop,
        ).expect("start both planes");
        let (fold_handle, ledger) = running.custody;

        writer
            .append_durable(Record::Began {
                run_id,
                monotonic_clock: tape::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0; 32],
            })
            .expect("began");
        let bundle =
            codec::provenance::load_scoped_bundle(&loopback_sources(), |origin| origin == "kalshi")
                .expect("loopback bundle");
        let governor = Arc::new(crate::governor::RateGovernor::new());
        let _ = governor.configure_from_term_events(&bundle.declarations);
        for source in bundle.frames {
            writer
                .append_with_class(
                    Record::Frame {
                        stream_id: 99,
                        origin: source.origin,
                        channel: source.channel,
                        account: String::new(),
                        direction: tape::record::Direction::In,
                        kind: 200,
                        payload: source.payload,
                    },
                    StorageClass::Permanent,
                )
                .expect("bundle frame");
        }
        writer
            .append_durable(Record::Word {
                said: "SemGen SHM cross-claim refutation drill".to_owned(),
                at: "2026-12-14T21:00:00Z".to_owned(),
                given_in: "semgen-shm-drill".to_owned(),
                acting: vec!["kalshi".to_owned()],
                withdrawn_bound: None,
            })
            .expect("word");
        let pin = super::catalog_pin(&dir, "KXKA");
        writer.append_durable(intake::pin::encode_record(&pin)).expect("pin in custody");
        let listing = Agreement::of(Scoped::of(b"kalshi market", b"KXKA"));
        let decl_key = view::declaration_key(b'L', listing.id());
        let actual_digest = ledger
            .now({
                let decl_key = decl_key.clone();
                move |folded| folded.view.semantic_declared(&decl_key).copied()
            })
            .expect("synced")
            .expect("KXKA declaration digest in custody");
        let cells_path = crate::applier::cells_path(&dir, None);

        // Publish live `catalog.semgen` beside the tape (as `semarb-catalog` does).
        let semgen_path = tape::shm::semgen::path_for_tape(&dir);
        let mut semgen_writer =
            tape::shm::semgen::SemGenWriter::create(&semgen_path, [0x55; 32], 0, 256)
                .expect("create catalog.semgen");
        let kx_key_hash = 0x1234_5678_9abc_def0u64;
        let digest_v1 = 0xaaaa_1111_2222_3333u64;
        let digest_refuted = 0xbbbb_4444_5555_6666u64;
        semgen_writer.set(kx_key_hash, digest_v1).expect("seed semgen");
        semgen_writer.commit(10, 0, [0x10; 32]);

        let accepts = Arc::new(AtomicUsize::new(0));
        let server_stop = Arc::new(AtomicBool::new(false));
        let (cancel_tx, cancel_rx) = mpsc::channel::<(String, String, Instant)>();
        let accepts_srv = Arc::clone(&accepts);
        let server_stop_srv = Arc::clone(&server_stop);
        let server = thread::spawn(move || {
            listener.set_nonblocking(true).expect("nb");
            let give_up = Instant::now() + Duration::from_secs(30);
            while !server_stop_srv.load(Ordering::SeqCst) && Instant::now() < give_up {
                let stream = match listener.accept() {
                    Ok((s, _)) => s,
                    Err(err) if err.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(1));
                        continue;
                    }
                    Err(_) => break,
                };
                accepts_srv.fetch_add(1, Ordering::SeqCst);
                let server_cfg = Arc::clone(&server_cfg);
                let cancel_tx = cancel_tx.clone();
                thread::spawn(move || {
                    stream.set_nonblocking(false).expect("blocking");
                    let _ = stream.set_read_timeout(Some(Duration::from_secs(10)));
                    let conn = ServerConnection::new(server_cfg).expect("srv conn");
                    let mut tls = StreamOwned::new(conn, stream);
                    while let Some((method, target, body)) = read_request(&mut tls) {
                        if method == "DELETE" {
                            let arrived = Instant::now();
                            let path_part = target.split('?').next().expect("delete path");
                            let oid = path_part.rsplit('/').next().expect("delete oid");
                            let _ = cancel_tx.send((method, target.clone(), arrived));
                            let payload = format!(
                                r#"{{"order_id":"{oid}","reduced_by":"5.00","ts_ms":1796885253069}}"#
                            );
                            let resp = format!(
                                "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{payload}",
                                payload.len()
                            );
                            let _ = tls.write_all(resp.as_bytes());
                            let _ = tls.flush();
                            continue;
                        }
                        let cid = serde_json::from_slice::<serde_json::Value>(&body)
                            .expect("order json")["client_order_id"]
                            .as_str()
                            .expect("cid")
                            .to_owned();
                        let payload = format!(
                            r#"{{"order_id":"ex-{cid}","client_order_id":"{cid}","fill_count":"0.00","remaining_count":"5.00","ts_ms":1796885233179}}"#
                        );
                        let resp = format!(
                            "HTTP/1.1 201 Created\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{payload}",
                            payload.len()
                        );
                        let _ = tls.write_all(resp.as_bytes());
                        let _ = tls.flush();
                    }
                });
            }
        });

        let submissions = Submissions::bind(&dir).expect("bind submissions");
        let boundary_writer = Arc::clone(&writer);
        let boundary_ledger = ledger.clone();
        let boundary_creds = Arc::clone(&cfg.credentials);
        let boundary_trust = Arc::clone(&cfg.trust);
        let boundary_overrides = cfg.host_overrides.clone();
        let boundary_gov = Arc::clone(&governor);
        let boundary_stop = stop.clone();
        let boundary = thread::spawn(move || {
            serve_order_boundary_with_planes(
                submissions,
                boundary_writer,
                boundary_ledger,
                boundary_creds,
                boundary_trust,
                boundary_overrides,
                None,
                boundary_gov,
                boundary_stop,
                run_id,
                None,
                PlaneBoundaryConfig { cells_path: Some(cells_path), ..PlaneBoundaryConfig::default() },
                codec::declared().expect("fixture bindings"),
            );
        });

        let ready_deadline = Instant::now() + Duration::from_secs(10);
        while accepts.load(Ordering::SeqCst) < 2 && Instant::now() < ready_deadline {
            thread::sleep(Duration::from_millis(5));
        }
        assert!(accepts.load(Ordering::SeqCst) >= 2);

        let ratio = |num: u64, den: u64| {
            Q::Of {
                sign: Sign::Pos,
                size: PosQ::of(
                    PosMag::from_u64(num).expect("num"),
                    PosMag::from_u64(den).expect("den"),
                ),
            }
        };
        let now_wall = tape::clock::now().wall_ns;
        let lx_key = view::scoped_key(listing.id());
        let make_req = |id: &str, sem_digest: u64| {
            let req = OrderRequest {
                client_order_id: id.to_owned(),
                origin: "kalshi".to_owned(),
                account: Some("drill-key".to_owned()),
                act: Act::Enter {
                    listing: listing.clone(),
                    intent: OrderIntent::BuyLong,
                    quantity: Q::from_u64(5),
                    limit: ratio(45, 100),
                    immediate: false,
                    post_only: true,
                },
                deadline_monotonic_ns: tape::clock::now().monotonic_ns + 5_000_000_000,
                decision: None,
                guards: Vec::new(),
                contingent: None,
                semantic: Some(SemanticGuard {
                    declarations: vec![(decl_key.clone(), actual_digest)],
                    open_listings: vec![lx_key.clone()],
                    sources: Vec::new(),
                    valid_until_ns: Some(now_wall + 60_000_000_000),
                    sem_gens: vec![(kx_key_hash, sem_digest)],
                }),
            };
            let mut bytes = Vec::new();
            view::encoding::Encoded::encode(&req, &mut bytes);
            bytes
        };

        // Adversarial 1: order citing a stale `SemGen` digest refuses pre-send before touching wire.
        let stale_bytes = make_req("ord-semgen-stale", digest_refuted);
        let stale_err = Submitter::new(&dir)
            .send(&stale_bytes)
            .expect_err("stale SemGen digest must refuse pre-send")
            .to_string();
        assert_eq!(stale_err, "submission refused: semantic_guard_semgen_changed");

        // Positive: order citing live `digest_v1` enters cleanly (HTTP 201) and registers on GuardBook.
        let live_bytes = make_req("ord-semgen-live", digest_v1);
        assert_eq!(
            Submitter::new(&dir).send(&live_bytes).expect("matching SemGen enters"),
            "http 201"
        );

        // Adversarial 2 (Cross-Claim Gamma Refutation): ZERO listing rule bytes change!
        // `semarb-catalog` flips `kx_key_hash` in SHM `catalog.semgen` -> `capture::orders`
        // detects the bumped SHM revision in `GuardBook::check_semgen` and fires wire DELETE!
        let pushed = Instant::now();
        semgen_writer.set(kx_key_hash, digest_refuted).expect("flip semgen");
        semgen_writer.commit(20, 0, [0x20; 32]);

        let (method, target, arrived) = cancel_rx
            .recv_timeout(Duration::from_secs(5))
            .expect("SHM SemGen flip must trigger wire DELETE cancel");
        println!(
            "live SHM SemGen cross-claim refutation-to-wire cancel: {} us",
            arrived.duration_since(pushed).as_micros()
        );
        assert_eq!(method, "DELETE");
        assert_eq!(
            target,
            "/trade-api/v2/portfolio/events/orders/ex-ord-semgen-live?market_ticker=KXKA"
        );

        stop.trigger("semgen_shm_drill_done");
        server_stop.store(true, Ordering::SeqCst);
        boundary.join().expect("boundary join");
        writer.close("semgen_shm_drill_done").expect("close");
        fold_handle.join().expect("fold join");
        running.catalog.0.join().expect("catalog join");
        let _ = server.join();

        let findings = audited(&dir);
        assert_eq!(findings.len(), 2, "enter + SemGen SHM guard cancel");
        assert_eq!(findings[0].verdict, Verdict::Supported);
        assert_eq!(findings[1].verdict, Verdict::Supported);
        let _ = fs::remove_dir_all(&dir);
    }
}

#[cfg(test)]
mod custody_recovered_audit_drills {
    use super::*;

    fn write_custody_wal(dir: &std::path::Path, env: &tape::record::Envelope) {
        let mut framed = tape::record::encode_envelope(env).expect("encode wal env");
        let digest = tape::blob::sha256_bytes(&framed);
        framed.extend_from_slice(&digest);
        fs::write(dir.join("write_ahead"), framed).expect("write write_ahead");
    }

    #[test]
    fn auditor_marks_write_ahead_recovered_intent_crash_recovered_and_contradicts_forged_or_unrecovered_cuts(
    ) {
        // 1. Seed a normal Kalshi drill tape with custody, terms, balance, and book.
        let dir = scratch("audit-crash-recovered");
        let (_cfg, _listener, _srv) = seed(&dir);
        let next_seq = {
            let mut r = TapeReader::open(&dir).expect("read seed");
            let mut n = 0u64;
            while r.read_next().expect("next").is_some() {
                n += 1;
            }
            n
        };

        // 2. Simulate an abrupt crash where transient market frames `next_seq..next_seq+25` never
        //    reached disk, while an OrderIntent admitted at cut `next_seq + 20` and sequenced at
        //    `original_seq = next_seq + 25` WAS durably synced in `write_ahead`.
        let original_seq = next_seq + 25;
        let admitted_cut = next_seq + 20;
        let now = tape::clock::now();
        let meta = json!({
            "method": "POST",
            "target": "/trade-api/v2/portfolio/events/orders",
            "body": {
                "client_order_id": "crashed-ord",
                "ticker": "KXKA",
                "side": "bid",
                "count": "5.00",
                "price": "0.5000",
                "time_in_force": "good_till_canceled",
                "self_trade_prevention_type": "taker_at_cross"
            },
            "admitted": super::super::audit::Reading {
                cut: admitted_cut,
                wall_ns: now.wall_ns,
                monotonic_ns: now.monotonic_ns,
                host: "localhost:443".to_owned(),
                broker_client: None,
                cell_witness: None,
            }
        });
        let wal_env = tape::record::Envelope {
            seq: tape::record::Seq(original_seq),
            stamp: now,
            record: Record::OrderIntent {
                client_order_id: "crashed-ord".to_owned(),
                origin: "kalshi".to_owned(),
                account: "drill-key".to_owned(),
                asset: "USD".to_owned(),
                worst_debit: "3.00".to_owned(),
                worst_loss: "3.00".to_owned(),
                deadline_monotonic_ns: now.monotonic_ns + 5_000_000_000,
                payload: meta.to_string().into_bytes(),
            },
        };
        write_custody_wal(&dir, &wal_env);

        // Reopen tape -> `take_custody` recovers the intent at `tape_seq == next_seq` and commits
        // `RetentionRecord::CustodyRecovered { tape_seq: next_seq, original_seq }`.
        {
            let w = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("reopen recover");
            assert_eq!(w.next_seq(), tape::record::Seq(next_seq + 1));
            w.close("after-crash-recovery").expect("close");
        }

        // Positive control: Auditor emits non-halting `Verdict::CrashRecovered` (since
        // `reading.cut > tape_seq` and `reading.cut <= original_seq` per `CustodyRecovered`).
        let findings = audited(&dir);
        assert_eq!(findings.len(), 1);
        assert_eq!(findings[0].client_order_id, "crashed-ord");
        assert_eq!(findings[0].intent, tape::record::Seq(next_seq));
        assert_eq!(findings[0].verdict, Verdict::CrashRecovered);

        // Adversarial control 1: forging `reading.cut = original_seq + 1` (> original_seq!) on a
        // crash-recovered tape MUST fail closed as `Verdict::Contradicted`.
        let forged_above_orig = scratch("audit-crash-forged-orig");
        let (_cfg2, _l2, _s2) = seed(&forged_above_orig);
        let mut forged_env = wal_env.clone();
        if let Record::OrderIntent { payload, .. } = &mut forged_env.record {
            let mut m: serde_json::Value = serde_json::from_slice(payload).expect("meta");
            m["admitted"]["cut"] = json!(original_seq + 1);
            *payload = m.to_string().into_bytes();
        }
        write_custody_wal(&forged_above_orig, &forged_env);
        {
            let w = TapeWriter::open(&forged_above_orig, TapeConfig::unbounded()).expect("reopen");
            w.close("forged-orig").expect("close");
        }
        let forged_findings = audited(&forged_above_orig);
        assert_eq!(forged_findings.len(), 1);
        assert!(
            matches!(forged_findings[0].verdict, Verdict::Contradicted(_)),
            "reading.cut > original_seq must be Contradicted, got {:?}",
            forged_findings[0].verdict
        );

        // Adversarial control 2: an intent appended normally (NO `CustodyRecovered` retention
        // record!) with `reading.cut > env.seq.0` MUST remain `Verdict::Contradicted`.
        let unrecovered = rewritten(&dir, "audit-unrecovered-high-cut", |_| {});
        let unrec_findings = audited(&unrecovered);
        assert_eq!(unrec_findings.len(), 1);
        assert!(
            matches!(unrec_findings[0].verdict, Verdict::Contradicted(_)),
            "unrecovered intent with reading.cut > env.seq.0 must be Contradicted, got {:?}",
            unrec_findings[0].verdict
        );

        let _ = fs::remove_dir_all(&dir);
        let _ = fs::remove_dir_all(&forged_above_orig);
        let _ = fs::remove_dir_all(&unrecovered);
    }
}

#[cfg(test)]
mod plane1_custody_drills {
    use super::*;
    use std::num::NonZeroU64;
    use std::sync::{mpsc, Arc};
    use std::thread;
    use std::time::{Duration, Instant};

    use exact::name::{Agreement, Scoped};
    use exact::num::{PosMag, Sign, Q};
    use rustls::{ServerConnection, StreamOwned};
    use tape::clock;
    use tape::record::{Direction, Record};
    use tape::retention::StorageClass;
    use tape::shm::cells::{CellBook, Cells, NO_BOOK};
    use tape::store::{TapeConfig, TapeWriter};
    use tape::submission::{Submissions, Submitter};
    use view::custody::{CatalogReply, CatalogRequest, PinListing};
    use view::encoding::Encoded;
    use view::{Act, Folded, OrderIntent, OrderRequest};

    use super::super::audit::{Auditor, Verdict};
    use super::super::catalog::test_server::LoopbackCatalog;
    use super::super::{
        guard_channel, serve_order_boundary_with_planes, GuardBreach, PlaneBoundaryConfig,
    };

    fn ratio(numer: u64, denom: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("nonzero"))
    }

    fn build_plane3_kalshi_view(ticker: &str, event_code: &str, series_code: &str) -> Folded {
        let mut fold = intake::Fold::declared().expect("declared codecs");
        let stamp = tape::clock::Stamp { wall_ns: 1_000, monotonic_ns: 1_000 };
        let series_payload = json!({
            "series": {
                "ticker": series_code,
                "fee_type": "quadratic",
                "fee_multiplier": 1
            }
        })
        .to_string()
        .into_bytes();
        let events_payload = json!({
            "events": [{
                "event_ticker": event_code,
                "series_ticker": series_code,
                "markets": [{
                    "ticker": ticker,
                    "event_ticker": event_code,
                    "notional_value_dollars": "1.0000",
                    "fractional_trading_enabled": true,
                    "price_ranges": [{
                        "start": "0.0000",
                        "end": "1.0000",
                        "step": "0.0100"
                    }]
                }]
            }]
        })
        .to_string()
        .into_bytes();
        let _ = fold.take(&tape::record::Envelope {
            seq: tape::record::Seq(1),
            stamp,
            record: Record::Frame {
                stream_id: 1,
                origin: "kalshi".to_owned(),
                channel: "rest/series".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: series_payload,
            },
        });
        let _ = fold.take(&tape::record::Envelope {
            seq: tape::record::Seq(2),
            stamp,
            record: Record::Frame {
                stream_id: 1,
                origin: "kalshi".to_owned(),
                channel: "rest/events".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: events_payload,
            },
        });
        fold.folded().clone()
    }

    fn encode_order_req(req: &OrderRequest) -> Vec<u8> {
        let mut buf = Vec::new();
        req.encode(&mut buf);
        buf
    }

    #[test]
    fn unpinned_enter_pins_via_catalog_admits_on_as_custody_and_shm_cells_guard_cancels_and_audits_supported() {
        paired_execution(Timing::Frozen);
    }

    #[test]
    fn paired_execution_after_take_and_ack_have_folded() {
        paired_execution(Timing::Folded);
    }

    #[test]
    fn paired_execution_after_take_with_contended_renewal() {
        paired_execution(Timing::Contended);
    }

    enum Timing {
        Frozen,
        Folded,
        Contended,
    }

    fn paired_execution(timing: Timing) {
        let dir = scratch("plane1-e2e");
        let _ = fs::remove_dir_all(&dir);
        let (cfg, listener, server_cfg) = seed(&dir);
        let run_id = clock::now().wall_ns;
        let writer = Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).expect("open"));
        let stop = StopSignal::new();

        // Spawn ONLY a Plane 1 Custody applier (`Fold::custody()`, `Market::apart()`).
        let (fold_handle, ledger) = crate::applier::spawn_custody(
            Arc::clone(&writer),
            writer.tap(usize::MAX).expect("tap"),
            None,
            &crate::applier::Shared::detached(),
            Arc::new(crate::latency::LatencyRegistry::new()),
            stop.clone(),
        )
        .expect("spawn custody applier");

        let began = writer
            .append_durable(Record::Began {
                run_id,
                monotonic_clock: clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0; 32],
            })
            .expect("began");
        let bundle =
            codec::provenance::load_scoped_bundle(&loopback_sources(), |origin| origin == "kalshi")
                .expect("loopback bundle");
        let governor = Arc::new(crate::governor::RateGovernor::new());
        let _ = governor.configure_from_term_events(&bundle.declarations);
        for source in bundle.frames {
            writer
                .append_with_class(
                    Record::Frame {
                        stream_id: 99,
                        origin: source.origin,
                        channel: source.channel,
                        account: String::new(),
                        direction: Direction::In,
                        kind: 200,
                        payload: source.payload,
                    },
                    StorageClass::Permanent,
                )
                .expect("bundle frame");
        }
        writer
            .append_durable(Record::Word {
                said: "Plane 1 custody e2e drill".to_owned(),
                at: "2026-12-14T23:00:00Z".to_owned(),
                given_in: "plane1-e2e-drill".to_owned(),
                acting: vec!["kalshi".to_owned()],
                withdrawn_bound: None,
            })
            .expect("word");
        // Record 10 unpinned noise markets on rest/markets (must be skipped by Plane 1 Custody!).
        let noise_markets: Vec<serde_json::Value> = (0..10)
            .map(|i| {
                json!({
                    "ticker": format!("KXNOISE-{i}"),
                    "event_ticker": "EVNOISE",
                    "status": "active",
                    "yes_bid_dollars": "0.4000",
                    "yes_ask_dollars": "0.6000",
                    "close_time": "2027-01-01T00:00:00Z"
                })
            })
            .collect();
        writer
            .append_with_class(
                Record::Frame {
                    stream_id: 2,
                    origin: "kalshi".to_owned(),
                    channel: "rest/markets".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload: json!({ "markets": noise_markets }).to_string().into_bytes(),
                },
                StorageClass::Permanent,
            )
            .expect("noise catalog frame");

        // Record ws/v2 orderbook_snapshot for KXPIN1 (YES bid 0.48 x 10, NO bid 0.50 x 10 => YES ask 0.50 x 10).
        let snap_payload = json!({
            "type": "orderbook_snapshot",
            "sid": 1,
            "seq": 1,
            "msg": {
                "market_ticker": "KXPIN1",
                "yes_dollars_fp": [["0.4800", "10.00"]],
                "no_dollars_fp": [["0.5000", "10.00"]]
            }
        })
        .to_string()
        .into_bytes();
        let snap_env = writer
            .append_with_class(
                Record::Frame {
                    stream_id: 7,
                    origin: "kalshi".to_owned(),
                    channel: "ws/v2".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 1,
                    payload: snap_payload,
                },
                StorageClass::Permanent,
            )
            .expect("book snapshot frame");

        let _ = ledger.now(|f| f.view.cut_u64()).expect("synced");
        // Verify Plane 1 Custody dropped 100% of noise catalog listings and held 0 books!
        let (cust_listings, cust_apart) = ledger
            .as_custody(|f| (f.view.listings().len(), f.market.is_apart()))
            .expect("as_custody");
        assert_eq!(cust_listings, 0, "custody fold must hold 0 unpinned listings");
        assert!(cust_apart, "custody fold must have Market::apart()");

        // Populate Plane 2 SHM book cells file (`plane2.cells`) with KXPIN1's live snapshot at `snap_env.seq`.
        let cells_path = dir.join("plane2.cells");
        let cells_writer = Cells::create(&cells_path, run_id).expect("cells");
        let kxka = Agreement::of(Scoped::of(b"kalshi market", b"KXPIN1"));
        let kxka_slot = cells_writer
            .slot("kalshi", kxka.id().registry(), kxka.id().code())
            .expect("kxka slot");
        assert!(cells_writer.claim(kxka_slot, 1), "the drill's writer holds the book");
        let cell_sequence = cells_writer.write(
            kxka_slot,
            &CellBook {
                book_sequence: 1,
                receipt: snap_env.seq.0,
                epoch: 0,
                wall_ns: snap_env.stamp.wall_ns,
                monotonic_ns: snap_env.stamp.monotonic_ns,
                // The socket the snapshot's frame came on, as the auditor's replay states it.
                stream_id: 7,
                bid_scales: (2, 0),
                ask_scales: (2, 0),
                flags: 0,
                bids: &[(48, 10)],
                asks: &[(50, 10)],
            },
        )
        .expect("the book is written to its cell");

        // Start Plane 3 mode-0600 `catalog` Unix socket serving KXPIN1 (`market -> event -> series`),
        // returning `Unknown` for KXUNKNOWN, and returning a tampered unchained pin for KXTAMPERED.
        let p3_view = build_plane3_kalshi_view("KXPIN1", "EVPIN1", "SERPIN1");
        let valid_kxka_pin: PinListing = p3_view
            .view
            .extract_pin_listing("kalshi", &kxka, [0xABu8; 32], None)
            .expect("the KXKA pin's documents are read")
            .expect("extract KXKA pin");
        let tampered_market = Agreement::of(Scoped::of(b"kalshi market", b"KXTAMPERED"));
        let mut tampered_pin = valid_kxka_pin.clone();
        tampered_pin.listing = tampered_market.clone();
        tampered_pin.agreements.push((
            Agreement::of(Scoped::of(b"kalshi event", b"EV-FORGED")),
            Vec::new(),
        ));
        let catalog_path = dir.join("catalog");
        let valid_pin_srv = valid_kxka_pin.clone();
        let tampered_pin_srv = tampered_pin.clone();
        let kxka_srv = kxka.clone();
        let tampered_srv = tampered_market.clone();
        let catalog_srv = LoopbackCatalog::bind(catalog_path.clone(), move |req| match req {
            CatalogRequest::Pin { origin, listing, at_least }
                if origin == "kalshi" && listing == kxka_srv =>
            {
                let mut pin = valid_pin_srv.clone();
                assert!(at_least > pin.catalog_cut, "the catalog must cover the watch");
                pin.catalog_cut = at_least;
                CatalogReply::Pinned(Box::new(pin))
            }
            CatalogRequest::Pin { origin, listing, at_least }
                if origin == "kalshi" && listing == tampered_srv =>
            {
                let mut pin = tampered_pin_srv.clone();
                pin.catalog_cut = at_least;
                CatalogReply::Pinned(Box::new(pin))
            }
            CatalogRequest::Pin { .. } => CatalogReply::Unknown {
                why: "not_in_catalog".to_owned(),
                cut: 3,
            },
            CatalogRequest::Search { .. } => CatalogReply::Found {
                cut: 3,
                listings: Vec::new(),
                complete: Vec::new(),
            },
            CatalogRequest::Factors { claims, .. } => CatalogReply::Lowered {
                cursor: view::custody::SemanticCursor { epoch: [1; 32], next: 3, chain: [2; 32], revision: 0, continuation: [0; 32] },
                complete: claims.is_empty(),
                digest: [0; 32],
                form: [0u8; 32],
                census: Vec::new(),
                relation: Vec::new(),
            },
            CatalogRequest::FactorsSince { from, .. } => CatalogReply::Changes {
                from,
                to: view::custody::SemanticCursor { next: 3, ..from },
                digest: [0; 32],
                form: [0u8; 32],
                census: Vec::new(),
                removed: Vec::new(),
                replaced: Vec::new(),
            },
        })
        .expect("bind loopback catalog");

        // Derive the decision prefix before opening idle TLS sockets. A cold
        // tape scan is independent of the lifetime of a venue connection.
        let cut = snap_env.seq.0;
        let menu = [17; 32];
        let mut publication = crate::decisions::grants::Publication::new(None, intake::execution::PolicyOwner {
            tape: crate::orders::tape_identity(&writer).unwrap().1, epoch: began.seq.0, run: run_id,
        });
        let chain = publication.chain(&writer, cut).expect("decision cut");

        // Loopback TLS venue server accepting enters + DELETE guard cancels.
        // The drill controls whether the first response precedes the second trigger.
        let (take_seen, on_wire) = mpsc::channel();
        let (release_take, held) = mpsc::channel();
        let held = Arc::new(std::sync::Mutex::new(held));
        let (handshake_tx, handshake_rx) = mpsc::channel();
        let (server_lifetime, shutdown) = mpsc::channel::<()>();
        let (cancel_tx, cancel_rx) = mpsc::channel::<(String, Instant)>();
        let server = thread::spawn(move || {
            listener.set_nonblocking(true).expect("nb");
            // Dropping the sender also terminates the listener on test unwind.
            while matches!(shutdown.try_recv(), Err(mpsc::TryRecvError::Empty)) {
                let stream = match listener.accept() {
                    Ok((s, _)) => s,
                    Err(err) if err.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(1));
                        continue;
                    }
                    Err(_) => break,
                };
                let server_cfg = Arc::clone(&server_cfg);
                let cancel_tx = cancel_tx.clone();
                let handshake_tx = handshake_tx.clone();
                let take_seen = take_seen.clone();
                let held = Arc::clone(&held);
                thread::spawn(move || {
                    stream.set_nonblocking(false).expect("blocking");
                    let _ = stream.set_read_timeout(Some(Duration::from_secs(10)));
                    let conn = ServerConnection::new(server_cfg).expect("srv conn");
                    let mut tls = StreamOwned::new(conn, stream);
                    while tls.conn.is_handshaking() {
                        if tls.conn.complete_io(&mut tls.sock).is_err() {
                            return;
                        }
                    }
                    let _ = handshake_tx.send(());
                    while let Some((method, target, body)) = read_request(&mut tls) {
                        if method == "DELETE" {
                            let _ = cancel_tx.send((target.clone(), Instant::now()));
                            let path = target.split('?').next().expect("path");
                            let oid = path.rsplit('/').next().expect("oid");
                            let payload = format!(
                                r#"{{"order_id":"{oid}","reduced_by":"2.00","ts_ms":1796885253069}}"#
                            );
                            let resp = format!(
                                "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{}",
                                payload.len(),
                                payload
                            );
                            if tls.write_all(resp.as_bytes()).is_err() || tls.flush().is_err() {
                                break;
                            }
                            continue;
                        }
                        let req_json: serde_json::Value = match serde_json::from_slice(&body) {
                            Ok(v) => v,
                            Err(_) => json!({}),
                        };
                        let cid = match req_json["client_order_id"].as_str() {
                            Some(s) => s.to_owned(),
                            None => "ord".to_owned(),
                        };
                        if cid == "p1-take-1" {
                            take_seen.send(()).unwrap();
                            held.lock().unwrap().recv_timeout(Duration::from_secs(10))
                                .expect("rest must arrive before the take ACK");
                        }
                        let oid = format!("exch-{cid}");
                        let payload = json!({
                            "order_id": oid,
                            "client_order_id": cid,
                            "fill_count": "0.00",
                            "remaining_count": req_json["count"].as_str().expect("submitted quantity"),
                            "ts_ms": 1796885233179u64
                        })
                        .to_string();
                        let resp = format!(
                            "HTTP/1.1 201 Created\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{}",
                            payload.len(),
                            payload
                        );
                        if tls.write_all(resp.as_bytes()).is_err() || tls.flush().is_err() {
                            break;
                        }
                    }
                });
            }
        });

        let (guard_tx, guard_ch) = guard_channel().expect("guard channel");
        let submissions = Submissions::bind(&dir).expect("bind submissions");
        let submitter = Submitter::new(&dir);
        let grants = publication.grants.clone();
        let warmup = Arc::new(super::super::Warmup::default());
        let boundary = {
            let writer = Arc::clone(&writer);
            let ledger = ledger.clone();
            let creds = Arc::clone(&cfg.credentials);
            let trust = Arc::clone(&cfg.trust);
            let host_overrides = cfg.host_overrides.clone();
            let governor = Arc::clone(&governor);
            let stop = stop.clone();
            let planes = PlaneBoundaryConfig {
                grants,
                warmup: warmup.clone(),
                catalog_socket: Some(catalog_path.clone()),
                catalog_ledger: None,
                cells_path: Some(cells_path.clone()),
                local_orders: None,
            };
            thread::spawn(move || {
                serve_order_boundary_with_planes(
                    submissions,
                    writer,
                    ledger,
                    creds,
                    trust,
                    host_overrides,
                    None,
                    governor,
                    stop,
                    run_id,
                    Some(guard_ch),
                    planes,
                    codec::declared().expect("fixture bindings"),
                );
            })
        };

        let deadline = || clock::now().monotonic_ns + 15_000_000_000;

        // Exercise an IOC on the actual published book. The custody chain
        // omits catalog and market evidence. The decision cites the full one.
        // Price from the ledger prefix before the triggering publication.
        let source = view::GuardSource::Book { origin: "kalshi".into(), listing: kxka.clone() };
        let read = view::MarketRead {
            source: source.clone(), run: run_id, slot: kxka_slot, cell_sequence, cut: snap_env.seq.0 + 1,
            stamp: view::Stamp { wall_ns: snap_env.stamp.wall_ns, monotonic_ns: snap_env.stamp.monotonic_ns },
            epoch: Some(0), stream_id: Some(7), stream_label: None, valid_ns: None,
            generation: cut, version: menu, max_age_ns: deadline() - snap_env.stamp.monotonic_ns,
        };
        let take_req = OrderRequest {
            client_order_id: "p1-take-1".to_owned(),
            origin: "kalshi".to_owned(),
            account: None,
            act: Act::Enter {
                listing: kxka.clone(),
                intent: OrderIntent::BuyLong,
                quantity: ratio(5, 1),
                limit: ratio(50, 100),
                immediate: true,
                post_only: false,
            },
            deadline_monotonic_ns: snap_env.stamp.monotonic_ns + read.max_age_ns,
            decision: Some(view::DecisionRef { menu, chain, alternative: 0, cut }),
            guards: vec![view::QuoteGuard { source, low: Some(ratio(47, 100)), high: Some(ratio(51, 100)) }],
            contingent: None,
            semantic: None,
        };
        let mut canonical = take_req.clone();
        canonical.deadline_monotonic_ns = 0;
        let exercise = view::Exercise { request: take_req, reads: vec![read.clone(), read] };
        let order = &exercise.request;
        let mut grant = json!({
            "cut": cut, "menu": tape::blob::digest_hex(&menu),
            "chain": tape::blob::digest_hex(&chain), "acts": [{"column": 0}],
            "orders": [order.client_order_id], "authorizations": [{
                "cut": cut, "menu": menu, "chain": chain, "alternative": 0,
                "client_order_id": order.client_order_id,
                "pin": order.pin_target(),
                "request_sha256": tape::blob::sha256_bytes(&encode_order_req(&canonical)),
                "market_sha256": view::MarketRead::commitment(&exercise.reads),
                "expires_monotonic_ns": order.deadline_monotonic_ns,
            }],
        });
        // One bad pin must block its whole alternative, including the valid
        // sibling sharing the first alternative's listing.
        grant["acts"].as_array_mut().unwrap().push(json!({"column": 1}));
        let mut siblings = Vec::new();
        for (id, listing) in [
            ("p1-sibling", kxka.clone()),
            ("p1-missing", Agreement::of(Scoped::of(b"kalshi market", b"KXUNKNOWN"))),
        ] {
            let mut request = canonical.clone();
            request.client_order_id = id.to_owned();
            request.decision.as_mut().unwrap().alternative = 1;
            request.guards.clear();
            request.act = Act::Enter {
                listing, intent: OrderIntent::BuyLong, quantity: ratio(1, 1),
                limit: ratio(50, 100), immediate: false, post_only: true,
            };
            grant["orders"].as_array_mut().unwrap().push(json!(id));
            grant["authorizations"].as_array_mut().unwrap().push(json!({
                "cut": cut, "menu": menu, "chain": chain, "alternative": 1,
                "client_order_id": id, "pin": request.pin_target(),
                "request_sha256": tape::blob::sha256_bytes(&encode_order_req(&request)),
                "expires_monotonic_ns": order.deadline_monotonic_ns,
            }));
            let mut bytes = Vec::new();
            view::Exercise { request, reads: Vec::new() }.encode(&mut bytes);
            siblings.push(bytes);
        }
        let mut rest_req = OrderRequest {
            client_order_id: "p1-rest-1".to_owned(),
            origin: "kalshi".to_owned(),
            account: None,
            act: Act::Enter {
                listing: kxka.clone(),
                intent: OrderIntent::BuyLong,
                quantity: ratio(2, 1),
                limit: ratio(48, 100),
                immediate: false,
                post_only: true,
            },
            deadline_monotonic_ns: 0,
            decision: Some(view::DecisionRef { menu, chain, alternative: 2, cut }),
            guards: Vec::new(),
            contingent: None,
            semantic: None,
        };
        grant["acts"].as_array_mut().unwrap().push(json!({"column": 2}));
        grant["orders"].as_array_mut().unwrap().push(json!(rest_req.client_order_id));
        grant["authorizations"].as_array_mut().unwrap().push(json!({
            "cut": cut, "menu": menu, "chain": chain, "alternative": 2,
            "client_order_id": rest_req.client_order_id, "pin": rest_req.pin_target(),
            "request_sha256": tape::blob::sha256_bytes(&encode_order_req(&rest_req)),
            "expires_monotonic_ns": order.deadline_monotonic_ns,
        }));
        let mut rest_template = Vec::new();
        view::Exercise { request: rest_req.clone(), reads: Vec::new() }.encode(&mut rest_template);
        siblings.push(rest_template);
        rest_req.deadline_monotonic_ns = order.deadline_monotonic_ns;
        grant["order_attribution"] = json!([order, &rest_req].map(|request| json!({
            "client_order_id": request.client_order_id, "origin": request.origin,
            "account": "drill-key", "listing": request.pin_target().unwrap().1,
            "sleeve": "LipQuoting", "is_short_leg": false, "is_buy": true,
        })));
        grant["issuance"] = json!(intake::execution::Issuance {
            cursor: publication.cursor_for(""), content: tape::blob::sha256_bytes(&serde_json::to_vec(&grant).unwrap()),
        });
        let seq = publication.record(&writer, Record::EconomicDecision {
            cut: tape::record::Seq(cut), schema: tape::record::ECONOMIC_INLINE_SCHEMA,
            payload: serde_json::to_vec(&grant).expect("grant bytes"),
        }, &[snap_env.seq]).expect("publish decision");
        let mut preparation = super::super::prepare::Context {
            warmup,
            hosts: cfg.host_overrides.clone(),
            sources: super::super::exercise::Sources::new(cells_path.clone(), run_id),
            ledger: ledger.clone(),
            credentials: cfg.credentials.clone(),
            catalog: super::super::PinSource::Remote(super::super::CatalogClient::new(catalog_path.clone(), stop.clone())),
            stop: stop.clone(),
            reactor: None,
        };
        let mut template = exercise.clone();
        view::encoding::GrantTrigger::reset(&mut template);
        let mut encoded = Vec::new();
        template.encode(&mut encoded);
        let mut requests = vec![encoded];
        requests.extend(siblings);
        let prepare = |requests| super::super::prepare::Request::Prepare {
            seq: seq.0,
            requests,
            triggers: None,
        };
        requests.swap(1, 2);
        assert!(matches!(
            preparation.prepare(&writer, &publication.grants, prepare(requests.clone())),
            Err(reason) if reason == "grant_membership_mismatch"
        ));
        // Invalid membership must not expand the independent entry/cancel pair.
        for _ in 0..2 {
            handshake_rx.recv_timeout(Duration::from_secs(5)).expect("initial TLS reserve");
        }
        assert!(handshake_rx.try_recv().is_err());
        requests.swap(1, 2);
        let ready = preparation.prepare(&writer, &publication.grants, prepare(requests.clone())).unwrap();
        let through = writer.next_seq();
        let retried = preparation.prepare(&writer, &publication.grants, prepare(requests.clone())).unwrap();
        assert_eq!(ready, retried);
        assert_eq!(writer.next_seq(), through);
        let decode = |ack: &intake::execution::GrantReady, at, run| {
            intake::execution::GrantReady::decode_activation(&ack.activation().unwrap(), at, Some((began.seq.0, run)))
        };
        assert_eq!(decode(&ready, through.0 - 1, run_id).unwrap(), ready);
        assert!(decode(&ready, through.0, run_id ^ 1).is_err());
        assert!(decode(&ready, ready.through - 1, run_id).is_err());
        let mut overlap = ready.clone();
        overlap.ready[0] = overlap.ready[1].clone();
        assert!(decode(&overlap, through.0, run_id).is_err());
        assert!(publication.grants.lock().unwrap().activate(Arc::new(ready.clone())).is_err());
        assert_eq!(ready.orders, 4);
        let digest = tape::blob::sha256_bytes(&serde_json::to_vec(&grant).unwrap());
        ready.binding.verify(digest).unwrap();
        let first = ready.binding.policy;
        assert_eq!((first.owner_epoch, first.generation), (began.seq.0, 1));
        assert!(ready.binding.predecessors.is_empty());
        let owner = &ready.binding.owner;
        let next = intake::execution::PolicyBinding::successor(owner, Some(first), digest).unwrap();
        assert_ne!(next.policy.digest, first.digest);
        assert_eq!(next.predecessors, [first]);
        let mut forged = next.clone();
        forged.predecessors.clear();
        assert!(forged.verify(digest).is_err());
        let mut foreign = owner.clone();
        foreign.tape[0] ^= 1;
        assert!(intake::execution::PolicyBinding::successor(&foreign, Some(first), digest).is_err());
        let mut restarted = owner.clone();
        restarted.epoch += 1;
        assert!(intake::execution::PolicyBinding::successor(&restarted, Some(first), digest).is_err());
        // All four authenticated templates start warming before pin checks.
        // Even a failed sibling cannot consume the separate cancellation reserve.
        for _ in 0..2 {
            handshake_rx.recv_timeout(Duration::from_secs(5)).expect("grant TLS fanout");
        }
        assert_eq!(ready.failed["p1-sibling"], "alternative_incomplete");
        assert_eq!(ready.failed["p1-missing"], "catalog_unknown@3:not_in_catalog");
        for index in [1, 2] {
            assert!(matches!(publication.grants.lock().unwrap().slot(seq.0, index), Err("grant_not_prepared")));
        }
        assert_eq!(ready.ready, vec![order.client_order_id.clone(), rest_req.client_order_id.clone()]);
        assert!(ready.through > seq.0);
        // A valuation interruption must neither replace the prepared slot
        // nor change the sequence used for the following compact exercise.
        // The standalone chain below reads the compressed tape. GrantReady
        // can already be durable in custody while that archive trails it.
        let interrupted_cut = writer.published_cut().expect("publish the activation to the tape");
        assert_eq!(interrupted_cut, through);
        let interrupted_chain = publication.chain(&writer, interrupted_cut.0).unwrap();
        let mut interrupted = json!({
            "issuance": intake::execution::Issuance { cursor: publication.cursor_for(""), content: interrupted_chain },
            "cut": interrupted_cut.0, "menu": tape::blob::digest_hex(&menu),
            "chain": tape::blob::digest_hex(&interrupted_chain),
            "acts": [], "orders": [], "authorizations": [], "retain_grant": true,
            "search_interrupted": true, "evidence": {"search_budget_hit": true},
            "sleeves": {"halted": []}, "tier": null, "chosen": null, "holding": null,
        });
        let interruption = |value: &serde_json::Value| Record::EconomicDecision {
            cut: interrupted_cut, schema: tape::record::ECONOMIC_INLINE_SCHEMA,
            payload: serde_json::to_vec(value).unwrap(),
        };
        for (field, invalid) in [
            ("search_interrupted", json!(false)),
            ("holding", json!({"lower": "0"})),
            ("sleeves", json!({"halted": ["entry"]})),
            ("chain", json!("unbound")),
            ("acts", json!([{"column": 0}])),
        ] {
            let original = interrupted[field].take();
            interrupted[field] = invalid;
            assert!(publication.record(&writer, interruption(&interrupted), &[seq]).is_err());
            interrupted[field] = original;
        }
        let both = json!([rest_req.client_order_id, order.client_order_id]);
        for (halted, owner, clients) in [
            ("LipQuoting", seq.0, both.clone()),
            ("SpreadMm", seq.0 + 1, both.clone()),
            ("SpreadMm", seq.0, json!([order.client_order_id])),
            ("SpreadMm", seq.0, json!([rest_req.client_order_id, "p1-sibling", order.client_order_id])),
        ] {
            interrupted["sleeves"] = json!({"halted": [halted],
                "retained_policy": {"seq": owner, "clients": clients}});
            assert!(publication.record(&writer, interruption(&interrupted), &[seq]).is_err());
        }
        interrupted["sleeves"] = json!({"halted": ["SpreadMm"],
            "retained_policy": {"seq": seq.0, "clients": both}});
        publication.record(&writer, interruption(&interrupted), &[seq]).unwrap();
        // A durable replacement that is not yet fully prepared cannot
        // revoke the standing pair. Exercise it through both attempts.
        let mut pending = grant.clone();
        pending["issuance"]["cursor"] = json!(publication.cursor_for(""));
        let replacement = publication.record(&writer, Record::EconomicDecision {
            cut: tape::record::Seq(cut), schema: tape::record::ECONOMIC_INLINE_SCHEMA,
            payload: serde_json::to_vec(&pending).unwrap(),
        }, &[snap_env.seq]).unwrap();
        {
            let active = publication.grants.lock().unwrap();
            let (candidate, previous) = active.preparation(replacement.0).unwrap();
            assert!(previous.is_none());
            let mut partial = ready.clone();
            partial.seq = replacement.0;
            partial.through = replacement.0 + 1;
            partial.binding = candidate.policy().unwrap().clone();
            // A fresh successor decision with valid ready orders supersedes the prior
            // decision even when some candidate orders failed prepare (no stale-grant deadlock).
            assert_eq!(active.verify_switch(&candidate, &partial), Ok(()));
            assert!(active.preparation(seq.0).unwrap().1.as_deref() == Some(&ready));
        }
        let mut invalid = requests;
        invalid.swap(1, 2);
        assert!(matches!(preparation.prepare(&writer, &publication.grants,
            super::super::prepare::Request::Prepare {
                seq: replacement.0,
                requests: invalid,
                triggers: None,
            }),
            Err(reason) if reason == "grant_membership_mismatch"));
        assert_eq!(publication.grants.lock().unwrap().seq, Some(seq.0));
        let key = view::scoped_key(kxka.id());
        assert!(ledger.view_as_folded(move |v| v.held_pin(&key).is_some()).unwrap());
        let mut forged = exercise.clone();
        forged.reads[0].generation += 1;
        let mut bytes = Vec::new();
        forged.encode(&mut bytes);
        assert_eq!(submitter.send(&bytes).expect_err("changed generation").to_string(),
            "submission refused: market_decision_mismatch");
        let mut forged = exercise.clone();
        forged.reads[0].max_age_ns += 1;
        bytes.clear();
        forged.encode(&mut bytes);
        assert_eq!(submitter.send(&bytes).expect_err("extended authorization").to_string(),
            "submission refused: decision_market_changed");
        bytes.clear();
        view::encoding::GrantTrigger::write(&mut bytes, seq.0, 0, order.deadline_monotonic_ns, &exercise.reads);
        // A deferred HTTP or quota retry must reuse the original allocation,
        // even when an earlier admission still holds the exercise.
        {
            use view::encoding::GrantTrigger;
            let slot = publication.grants.lock().unwrap().slot(seq.0, 0).unwrap().clone();
            let trigger = GrantTrigger::decode(&bytes).unwrap().unwrap();
            let digest = tape::blob::sha256_bytes(&serde_json::to_vec(&grant).unwrap());
            let proof = || super::super::DurableIntent {
                seq: seq.0, identity: slot.identity, payload_sha256: digest,
            };
            let verify = |receipt| super::super::DurableIntent::verify(receipt, seq.0, Some(&slot), Some(digest));
            assert_eq!(verify(Some(proof())), Ok(()));
            assert!(verify(None).is_err());
            let mut wrong = proof();
            wrong.identity.occurrence += 1;
            assert!(verify(Some(wrong)).is_err());
            let mut wrong = proof();
            wrong.payload_sha256[0] ^= 1;
            assert!(verify(Some(wrong)).is_err());
            let mut wrong = proof();
            wrong.seq += 1;
            assert!(verify(Some(wrong)).is_err());
            // A malformed first attempt cannot poison the only prepared slot.
            let mut other = Vec::new();
            GrantTrigger::write(&mut other, seq.0, 0, order.deadline_monotonic_ns + 1, &exercise.reads);
            let extended = GrantTrigger::decode(&other).unwrap().unwrap();
            assert!(matches!(slot.exercise(&extended), Err("decision_order_expired_or_extended")));
            let mut invalid = exercise.reads.clone();
            invalid[0].cut = 0;
            GrantTrigger::write(&mut other, seq.0, 0, order.deadline_monotonic_ns, &invalid);
            let missing = GrantTrigger::decode(&other).unwrap().unwrap();
            assert!(matches!(slot.exercise(&missing), Err("invalid_market_publication")));
            let bound = slot.exercise(&trigger).unwrap();
            assert!(*bound == exercise);
            let mut changed = exercise.reads.clone();
            changed[0].cut ^= 1;
            GrantTrigger::write(&mut other, seq.0, 0, order.deadline_monotonic_ns, &changed);
            let changed = GrantTrigger::decode(&other).unwrap().unwrap();
            assert!(matches!(slot.exercise(&changed), Err("grant_witness_changed")));
            GrantTrigger::write(&mut other, seq.0, 0, order.deadline_monotonic_ns - 1, &exercise.reads);
            let shortened = GrantTrigger::decode(&other).unwrap().unwrap();
            assert!(matches!(slot.exercise(&shortened), Err("grant_witness_changed")));
            assert!(std::sync::Arc::ptr_eq(&bound, &slot.exercise(&trigger).unwrap()));
            slot.bind_full(&bound).expect("same full exercise");
            let receipt = tape::record::Seq(bound.reads[0].cut - 1);
            let mut evidence = vec![began.seq];
            slot.pin_receipts(&bound.reads, &mut evidence).unwrap();
            assert_eq!(evidence, [began.seq, receipt]);
            slot.pin_receipts(&bound.reads, &mut evidence).unwrap();
            assert_eq!(evidence, [began.seq, receipt]);
            let mut full = exercise.clone();
            full.request.deadline_monotonic_ns -= 1;
            other.clear();
            full.encode(&mut other);
            assert_eq!(
                submitter.send(&other).expect_err("full retry changed the witness").to_string(),
                "submission refused: grant_witness_changed"
            );
        }
        let (original, rights) = {
            let current = publication.grants.lock().unwrap();
            (current.slot(seq.0, 3).unwrap().clone(), current.rights.clone().unwrap())
        };
        let (entered, frozen) = mpsc::channel();
        let (resume, paused) = mpsc::channel();
        let blocked = ledger.ask(tape::record::Seq(0), move |_| {
            entered.send(()).unwrap();
            paused.recv_timeout(Duration::from_secs(10)).expect("trigger blocked behind custody");
        }).unwrap();
        frozen.recv_timeout(Duration::from_secs(5)).expect("custody paused");
        let socket = submitter.prepare().expect("connect the prepared slot");
        let trigger_ns = clock::now().monotonic_ns;
        let take_reply = socket.start(bytes, || clock::now().monotonic_ns < order.deadline_monotonic_ns)
            .and_then(|frame| frame.finish(|| clock::now().monotonic_ns < order.deadline_monotonic_ns))
            .expect("submit prepared trigger");
        on_wire.recv_timeout(Duration::from_secs(5)).expect("take reached venue while custody paused");
        let complete_take = || {
            resume.send(()).unwrap();
            blocked.wait().unwrap();
            release_take.send(()).unwrap();
            let ack = take_reply.finish().expect("admit against the prebound listing and market");
            assert!(!ack.is_empty(), "take ack: {ack:?}");
        };
        let rest = || {
            let ack = submitter.send(&encode_order_req(&rest_req))
                .expect("resting post_only order must admit");
            assert!(!ack.is_empty(), "rest ack: {ack:?}");
        };
        if !matches!(timing, Timing::Frozen) {
            let held = matches!(timing, Timing::Contended).then(|| publication.grants.lock().unwrap());
            complete_take();
            // The client ID alone is present at intent. Read through the
            // committed ACK and bound the wait even if a retry starves WAL.
            let through = writer.committed_next();
            let (folded, reached) = mpsc::channel();
            let read = ledger.ask(through, move |f| {
                folded.send(f.view.cut_u64()).unwrap();
                f.view.has_client_order_id("kalshi", "drill-key", "p1-take-1")
            }).unwrap();
            assert!(reached.recv_timeout(Duration::from_secs(5)).expect("ACK fold starved") >= through.0);
            assert!(read.wait().unwrap());
            let work = &ledger.changes.work;
            let count = |n: &std::sync::atomic::AtomicU64| n.load(std::sync::atomic::Ordering::Relaxed);
            eprintln!("reservation visited={} slots={} invalidated={} recomputed={} unchanged={} transferred={}",
                count(&work.visited), count(&work.slots), count(&work.invalidated),
                count(&work.recomputed), count(&work.unchanged), count(&work.transferred));
            original.check().expect("same reservation survives intent and ACK even under contention");
            drop(held);
            let refreshed = publication.grants.lock().unwrap().slot(seq.0, 3).unwrap().clone();
            assert!(Arc::ptr_eq(&original, &refreshed));
            assert_eq!(count(&work.transferred), 3);
            assert_eq!(count(&work.slots), 0);
            assert_eq!(count(&work.recomputed), 0);
            ledger.committed(move |f| refreshed.compare_cold(f, rights)).unwrap();
            rest();
        } else {
            // No custody progress and no venue response before the second exercise.
            rest();
            complete_take();
        }

        let t0 = Instant::now();
        guard_tx
            .send(GuardBreach {
                client_order_id: "p1-rest-1".to_owned(),
                origin: "kalshi".to_owned(),
                account: "drill-key".to_owned(),
                cut: snap_env.seq.0,
            })
            .expect("send guard breach");
        let (del_target, arrived) = cancel_rx
            .recv_timeout(Duration::from_secs(5))
            .expect("guard cancel DELETE must reach wire");
        let guard_us = arrived.duration_since(t0).as_micros();
        eprintln!("plane1_custody guard-cancel latency: {guard_us} us (target={del_target})");
        assert!(
            del_target
                .split('?')
                .next()
                .and_then(|p| p.rsplit('/').next())
                == Some("exch-p1-rest-1"),
            "unexpected delete target: {del_target}"
        );

        // C. Adversarial 1: unknown unpinned listing -> refused fail-closed.
        let unknown_req = OrderRequest {
            client_order_id: "p1-unknown-1".to_owned(),
            origin: "kalshi".to_owned(),
            account: None,
            act: Act::Enter {
                listing: Agreement::of(Scoped::of(b"kalshi market", b"KXUNKNOWN")),
                intent: OrderIntent::BuyLong,
                quantity: ratio(1, 1),
                limit: ratio(50, 100),
                immediate: false,
                post_only: true,
            },
            deadline_monotonic_ns: deadline(),
            decision: None,
            guards: Vec::new(),
            contingent: None,
            semantic: None,
        };
        let err_unknown = submitter
            .send(&encode_order_req(&unknown_req))
            .expect_err("unknown unpinned listing must be refused");
        assert_eq!(err_unknown.to_string(), "submission refused: custody_listing_unbound");
        let Err(err_unknown) = preparation.catalog.pin("kalshi",
            &Agreement::of(Scoped::of(b"kalshi market", b"KXUNKNOWN")), 0) else { panic!("unknown listing admitted") };
        assert!(
            err_unknown == "catalog_unknown@3:not_in_catalog",
            "unexpected refusal: {err_unknown}"
        );

        // D. Adversarial 2: tampered PinListing from Plane 3 -> rejected fail-closed!
        let tampered_req = OrderRequest {
            client_order_id: "p1-tampered-1".to_owned(),
            origin: "kalshi".to_owned(),
            account: None,
            act: Act::Enter {
                listing: tampered_market,
                intent: OrderIntent::BuyLong,
                quantity: ratio(1, 1),
                limit: ratio(50, 100),
                immediate: false,
                post_only: true,
            },
            deadline_monotonic_ns: deadline(),
            decision: None,
            guards: Vec::new(),
            contingent: None,
            semantic: None,
        };
        let err_tampered = submitter
            .send(&encode_order_req(&tampered_req))
            .expect_err("tampered PinListing must fail closed");
        assert_eq!(err_tampered.to_string(), "submission refused: custody_listing_unbound");
        let Act::Enter { listing, .. } = tampered_req.act else { unreachable!() };
        let Err(err_tampered) = preparation.catalog.pin("kalshi", &listing, writer.next_seq().0)
            else { panic!("unchained pin admitted") };
        assert!(
            err_tampered
                .split("pin_listing_unchained_agreement")
                .count()
                > 1,
            "unexpected tampered refusal: {err_tampered}"
        );

        // E. Adversarial 3: stale/retired SHM cell (`NO_BOOK`) -> taking order refused fail-closed!
        cells_writer.write(
            kxka_slot,
            &CellBook {
                book_sequence: 2,
                receipt: snap_env.seq.0,
                epoch: 0,
                wall_ns: snap_env.stamp.wall_ns,
                monotonic_ns: snap_env.stamp.monotonic_ns,
                // The socket the snapshot's frame came on, as the auditor's replay states it.
                stream_id: 7,
                bid_scales: (0, 0),
                ask_scales: (0, 0),
                flags: NO_BOOK,
                bids: &[],
                asks: &[],
            },
        )
        .expect("the book is written to its cell");
        let stale_take_req = OrderRequest {
            client_order_id: "p1-stale-take-1".to_owned(),
            origin: "kalshi".to_owned(),
            account: None,
            act: Act::Enter {
                listing: kxka.clone(),
                intent: OrderIntent::BuyLong,
                quantity: ratio(1, 1),
                limit: ratio(50, 100),
                immediate: false,
                post_only: false,
            },
            deadline_monotonic_ns: deadline(),
            decision: None,
            guards: Vec::new(),
            contingent: None,
            semantic: None,
        };
        let err_stale = submitter
            .send(&encode_order_req(&stale_take_req))
            .expect_err("taking order on NO_BOOK SHM cell must fail closed");
        assert!(
            err_stale
                .to_string()
                .split("liquidity_authoritative_book_unestablished")
                .count()
                > 1,
            "unexpected stale cell refusal: {err_stale}"
        );

        // Shut down live boundary, Plane 3 catalog, and Plane 2 SHM cells cleanly!
        stop.trigger("plane1_e2e_done");
        drop(server_lifetime);
        let _ = writer.close("plane1_e2e_done");
        boundary.join().expect("boundary join");
        fold_handle.join().expect("custody fold join");
        server.join().expect("server join");
        drop(preparation);
        drop(catalog_srv);
        drop(cells_writer);
        let _ = fs::remove_file(&cells_path);

        // Only the durable transport receipt identifies the final TLS write.
        // The trigger here is a retry after the adversarial controls above.
        let mut tape = TapeReader::open(&dir).expect("read transport");
        let mut intent = None;
        let mut flush = None;
        while let Some(env) = tape.read_next().unwrap() {
            if let Record::OrderIntent { client_order_id, payload, .. } = &env.record {
                if client_order_id == &order.client_order_id {
                    assert!(intent.replace(env.seq.0).is_none());
                    let mut meta: serde_json::Value = serde_json::from_slice(payload).unwrap();
                    assert_eq!(meta["exercise_id"], json!(ready.binding.one_shot(0, 0).unwrap()));
                    let grants = publication.grants.lock().unwrap();
                    let verify = |row: &serde_json::Value| crate::orders::audit::check_intent_identity(&grants, client_order_id, row);
                    assert_eq!(verify(&meta), Ok(()));
                    meta["exercise_id"]["occurrence"] = json!(1);
                    assert_eq!(verify(&meta), Err("decision_exercise_id_changed"));
                    meta.as_object_mut().unwrap().remove("exercise_id");
                    assert_eq!(verify(&meta), Err("invalid_exercise_id"));
                    meta.as_object_mut().unwrap().remove("exercise_schema");
                    assert_eq!(verify(&meta), Err("missing_or_foreign_exercise_schema"));
                }
            }
            if matches!(&env.record, Record::Frame { origin, channel, .. }
                if origin == "capture" && channel == intake::transport::CHANNEL)
            {
                let receipt = intake::transport::decode(&env).unwrap();
                if receipt.client_order_id == order.client_order_id {
                    assert_eq!(Some(receipt.intent_seq), intent);
                    assert_eq!(receipt.run_id, run_id);
                    assert_eq!(receipt.write_outcome, intake::transport::WriteOutcome::Flushed);
                    #[cfg(target_os = "linux")]
                    {
                        let tx = receipt.transmission.as_ref().expect("tracked order connection");
                        assert!(tx.last >= tx.first);
                        assert!(tx.software_wall_ns.is_some(), "missing final TCP byte stamp");
                        assert_eq!(tx.hardware_raw_ns, None, "loopback has no NIC clock");
                    }
                    assert!(trigger_ns <= receipt.write_start_monotonic_ns);
                    assert!(receipt.write_end_monotonic_ns < order.deadline_monotonic_ns);
                    assert!(flush.replace(receipt.write_end_monotonic_ns).is_none());
                }
            }
        }
        let written = flush.expect("missing prepared order TLS write");
        eprintln!("plane1_custody prepared retry to TLS flush ns={}", written - trigger_ns);

        // F. Cold `Auditor::open_custody` with ZERO Plane 3 socket and ZERO SHM file!
        let mut auditor =
            Auditor::open_custody(&dir, None, tape::blob::BlobStore::for_tape_dir(&dir))
                .expect("open custody auditor");
        let mut findings = Vec::new();
        while let Some(f) = auditor.judge_next().expect("judge_next") {
            findings.push(f);
        }
        assert_eq!(findings.len(), 3, "expected 3 intents (take + rest + guard cancel): {findings:?}");
        for f in &findings {
            assert_eq!(
                f.verdict,
                Verdict::Supported,
                "Plane 1 Custody auditor must support {}: {:?}",
                f.client_order_id,
                f.verdict
            );
        }

        // G. Adversarial 4: tamper recorded CellWitness (wrong book_seq, future receipt_seq, wrong
        //    epoch) -> `Auditor::open_custody` MUST return `Verdict::Contradicted`!
        for (label, field, bad_val) in [
            ("wrong-book-seq", "book_seq", json!(999)),
            ("future-receipt", "receipt_seq", json!(999_999)),
            ("stale-epoch", "epoch", json!(7)),
        ] {
            let bad_dir = rewritten(&dir, &format!("p1-tamper-{label}"), |record| {
                if let Record::OrderIntent {
                    client_order_id,
                    payload,
                    ..
                } = record
                {
                    if client_order_id == "p1-take-1" {
                        let mut meta: serde_json::Value =
                            serde_json::from_slice(payload).expect("meta");
                        meta["admitted"]["cell_witness"][field] = bad_val.clone();
                        *payload = meta.to_string().into_bytes();
                    }
                }
            });
            let mut bad_auditor = Auditor::open_custody(
                &bad_dir,
                None,
                tape::blob::BlobStore::for_tape_dir(&bad_dir),
            )
            .expect("open tampered auditor");
            let first = bad_auditor
                .judge_next()
                .expect("judge")
                .expect("first intent");
            assert_eq!(first.client_order_id, "p1-take-1");
            assert!(
                matches!(first.verdict, Verdict::Contradicted(_)),
                "tampered cell_witness ({label}) must be Contradicted, got {:?}",
                first.verdict
            );
            let _ = fs::remove_dir_all(&bad_dir);
        }

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn reactive_restart_pin_resolves_adopted_held_order_from_catalog_automatically() {
        let dir = scratch("plane1-reactive-pin");
        let _ = fs::remove_dir_all(&dir);
        let (cfg, _listener, _server_cfg) = seed(&dir);
        let run_id = clock::now().wall_ns;
        let writer = Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).expect("open"));
        let stop = StopSignal::new();

        let (fold_handle, ledger) = crate::applier::spawn_custody(
            Arc::clone(&writer),
            writer.tap(usize::MAX).expect("tap"),
            None,
            &crate::applier::Shared::detached(),
            Arc::new(crate::latency::LatencyRegistry::new()),
            stop.clone(),
        )
        .expect("spawn custody");

        writer
            .append_durable(Record::Began {
                run_id,
                monotonic_clock: clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0; 32],
            })
            .expect("began");
        let bundle =
            codec::provenance::load_scoped_bundle(&loopback_sources(), |origin| origin == "kalshi")
                .expect("loopback bundle");
        let governor = Arc::new(crate::governor::RateGovernor::new());
        let _ = governor.configure_from_term_events(&bundle.declarations);
        for source in bundle.frames {
            writer
                .append_with_class(
                    Record::Frame {
                        stream_id: 99,
                        origin: source.origin,
                        channel: source.channel,
                        account: String::new(),
                        direction: Direction::In,
                        kind: 200,
                        payload: source.payload,
                    },
                    StorageClass::Permanent,
                )
                .expect("bundle frame");
        }
        writer
            .append_durable(Record::Word {
                said: "Reactive pin drill".to_owned(),
                at: "2026-12-14T23:00:00Z".to_owned(),
                given_in: "reactive-pin-drill".to_owned(),
                acting: vec!["kalshi".to_owned()],
                withdrawn_bound: None,
            })
            .expect("word");
        // Record a resting position on undeclared listing KXADOPT (simulating restart adoption!).
        let pos_payload = json!({
            "market_positions": [{
                "ticker": "KXADOPT",
                "position_fp": "3.00",
                "market_exposure_dollars": "1.5000",
                "realized_pnl_dollars": "0.0000"
            }],
            "cursor": ""
        })
        .to_string()
        .into_bytes();
        writer
            .append_with_class(
                Record::Frame {
                    stream_id: 3,
                    origin: "kalshi".to_owned(),
                    channel: "rest/positions".to_owned(),
                    account: "drill-key".to_owned(),
                    direction: Direction::In,
                    kind: 200,
                    payload: pos_payload,
                },
                StorageClass::Permanent,
            )
            .expect("positions frame");

        let _ = ledger.now(|f| f.view.cut_u64()).expect("synced");
        let kxadopt = Agreement::of(Scoped::of(b"kalshi market", b"KXADOPT"));
        let unpinned = ledger
            .as_custody(|f| f.view.unpinned_account_listings())
            .expect("as_custody");
        assert!(
            unpinned == vec![("kalshi".to_owned(), kxadopt.clone())],
            "adopted position must surface in unpinned_account_listings"
        );

        let p3 = build_plane3_kalshi_view("KXADOPT", "EVADOPT", "SERADOPT");
        let adopt_pin = p3
            .view
            .extract_pin_listing("kalshi", &kxadopt, [0xCDu8; 32], None)
            .expect("the adopt pin's documents are read")
            .expect("extract adopt pin");
        let catalog_path = dir.join("catalog");
        let kxadopt_srv = kxadopt.clone();
        let catalog_srv = LoopbackCatalog::bind(catalog_path.clone(), move |req| match req {
            CatalogRequest::Pin { origin, listing, at_least }
                if origin == "kalshi" && listing == kxadopt_srv =>
            {
                let mut pin = adopt_pin.clone();
                assert!(at_least > pin.catalog_cut, "the catalog must cover the watch");
                pin.catalog_cut = at_least;
                CatalogReply::Pinned(Box::new(pin))
            }
            CatalogRequest::Pin { .. }
            | CatalogRequest::Search { .. }
            | CatalogRequest::Factors { .. }
            | CatalogRequest::FactorsSince { .. } => CatalogReply::Unknown {
                why: "unknown".to_owned(),
                cut: 3,
            },
        })
        .expect("bind catalog");

        let submissions = Submissions::bind(&dir).expect("bind submissions");
        let boundary = {
            let writer = Arc::clone(&writer);
            let ledger = ledger.clone();
            let creds = Arc::clone(&cfg.credentials);
            let trust = Arc::clone(&cfg.trust);
            let host_overrides = cfg.host_overrides.clone();
            let governor = Arc::clone(&governor);
            let stop = stop.clone();
            let planes = PlaneBoundaryConfig {
                grants: Default::default(),
                warmup: Default::default(),
                catalog_socket: Some(catalog_path),
                catalog_ledger: None,
                cells_path: None,
                local_orders: None,
            };
            thread::spawn(move || {
                serve_order_boundary_with_planes(
                    submissions,
                    writer,
                    ledger,
                    creds,
                    trust,
                    host_overrides,
                    None,
                    governor,
                    stop,
                    run_id,
                    None,
                    planes,
                    codec::declared().expect("fixture bindings"),
                );
            })
        };

        // Wait up to 3 s for boundary's reactive pin to commit durable `PinListing` and fold!
        let deadline = Instant::now() + Duration::from_secs(3);
        let mut resolved = false;
        while Instant::now() < deadline {
            let (declared, remaining) = ledger
                .as_custody({
                    let kxadopt = kxadopt.clone();
                    move |f| {
                        (
                            f.view.listing(&kxadopt).is_some(),
                            f.view.unpinned_account_listings(),
                        )
                    }
                })
                .expect("as_custody");
            if declared && remaining.is_empty() {
                resolved = true;
                break;
            }
            thread::sleep(Duration::from_millis(20));
        }
        assert!(
            resolved,
            "reactive startup pin must declare KXADOPT and clear unpinned_account_listings"
        );

        stop.trigger("reactive_pin_done");
        let _ = writer.close("reactive_pin_done");
        boundary.join().expect("boundary join");
        fold_handle.join().expect("fold join");
        drop(catalog_srv);
        let _ = fs::remove_dir_all(&dir);
    }

    /// While the catalog is short of the first watch, later watches must
    /// enter the tape, orders can expire, and both pins can still arrive.
    #[test]
    fn a_lagging_catalog_cannot_postpone_the_next_watch_or_extend_an_order() {
        use super::super::catalog::{CatalogClient, CATALOG_IO_TIMEOUT};
        use super::super::pins::Lane;
        use intake::bus::Publisher;
        use tape::record::Seq;

        let dir = scratch("pin-lag");
        let writer = Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).expect("open"));
        let stop = StopSignal::new();
        let (fold, ledger) = crate::applier::spawn_custody(
            Arc::clone(&writer), writer.tap(usize::MAX).expect("tap"), None, &crate::applier::Shared::detached(),
            Arc::new(crate::latency::LatencyRegistry::new()), stop.clone(),
        ).expect("custody");
        writer.append_durable(Record::Began {
            run_id: clock::now().wall_ns,
            monotonic_clock: clock::MONOTONIC_CLOCK.to_owned(),
            binary_sha256: [0; 32],
        }).expect("began");
        for origin in ["capture", "kalshi"] {
            writer.append_durable(intake::declarations::readers(origin)).expect("readers");
        }
        for kind in ["series", "events", "markets"] {
            writer.append_durable(Record::Frame {
                stream_id: 1, origin: "kalshi".into(), channel: format!("rest/{kind}"),
                account: String::new(), direction: Direction::In, kind: 200,
                payload: evidence::read(&format!("20261205T0700Z/kalshi/catalog_{kind}.json")),
            }).expect("recorded Kalshi catalog");
        }
        // A live durable append commits custody before the archive thread
        // exposes that receipt to an independent catalog reader.
        let archive = Arc::clone(&writer);
        let read = move |dir: &std::path::Path| {
            let visible = archive.published_cut().expect("catalog publication");
            let mut tape = TapeReader::open(dir).expect("catalog tape");
            let mut catalog = Publisher::new(intake::Fold::new().for_plane(codec::Plane::Catalog));
            while let Some(env) = tape.read_next().expect("catalog receipt") {
                catalog.take(&env).expect("fold");
            }
            assert!(catalog.taken() >= visible.0, "catalog missed a published receipt");
            catalog
        };
        let catalog = read(&dir);
        let mut listings = catalog.view().resolved_listings().map(|l| l.agreement);
        let first = listings.next().expect("first listing");
        let second = listings.next().expect("second listing");
        let third = listings.next().expect("third listing");
        let through = writer.next_seq().0;
        let (seen, asked) = mpsc::channel();
        let (release, paused) = mpsc::channel();
        let paused = std::sync::Mutex::new(paused);
        let path = dir.join("catalog");
        let tape = dir.clone();
        let server = LoopbackCatalog::bind(path.clone(), move |request| {
            let CatalogRequest::Pin { origin, listing, at_least } = request else {
                panic!("expected a pin")
            };
            seen.send(at_least).expect("request");
            if at_least == through + 1 || at_least == through + 4 {
                paused.lock().expect("lock").recv_timeout(Duration::from_secs(25)).expect("release");
            }
            let catalog = read(&tape);
            assert!(catalog.taken() >= at_least);
            let mut pin = catalog.view().extract_pin_listing(&origin, &listing, catalog.chain(), None)
                .expect("catalog evidence").expect("listing");
            pin.catalog_cut = catalog.taken();
            CatalogReply::Pinned(Box::new(pin))
        }).expect("catalog service");
        let (_poll, wake) = wire::poll::WakeablePoll::new().expect("poll");
        let mut lane = Lane::open(super::super::pins::LaneSource::Remote(path.clone()), Arc::clone(&writer), ledger.clone(), stop.clone(), wake, 2)
            .expect("start pin lane");
        assert!(lane.request("kalshi", &first, through));
        assert_eq!(asked.recv_timeout(Duration::from_secs(10)).expect("first ask"), through + 1);

        assert!(lane.request("kalshi", &second, through));
        let watched = second.clone();
        let (seen, watches) = mpsc::channel();
        ledger.ask_view(Seq(through + 2), move |view| {
            let _ = seen.send((view.is_pinned(&watched), view.pinned().count()));
        }).expect("watch check");
        let before = watches.recv_timeout(Duration::from_secs(10)).expect("both watches before either answer");
        assert_eq!(before, (true, 0));
        // Hold the first pin past the transport timeout. Reconnecting would
        // repeat its original ask before the second listing can be served.
        assert!(matches!(
            asked.recv_timeout(CATALOG_IO_TIMEOUT + Duration::from_secs(1)),
            Err(mpsc::RecvTimeoutError::Timeout)
        ));
        release.send(()).expect("unpause");
        assert_eq!(asked.recv_timeout(Duration::from_secs(10)).expect("second ask"), through + 2);
        let (seen, pins) = mpsc::channel();
        ledger.ask_view(Seq(through + 4), move |view| {
            let held = [first, second].iter().all(|l| view.held_pin(&view::scoped_key(l.id())).is_some());
            let _ = seen.send(held);
        }).expect("pin check");
        assert!(pins.recv_timeout(Duration::from_secs(10)).expect("both answers"));
        drop(lane);

        // A shutdown must still wake a client with an unanswered request.
        let mut client = CatalogClient::new(path, stop.clone());
        let (returned, result) = mpsc::channel();
        let worker = thread::spawn(move || {
            let _ = returned.send(client.pin("kalshi", &third, through + 4).is_err());
        });
        assert_eq!(asked.recv_timeout(Duration::from_secs(10)).expect("third ask"), through + 4);
        stop.trigger("drill_done");
        assert!(result.recv_timeout(Duration::from_secs(2)).expect("stopped reader"));
        release.send(()).expect("release stopped request");
        worker.join().expect("reader joined");
        drop(server);
        writer.close("drill_done").expect("close");
        fold.join().expect("custody joined");
        fs::remove_dir_all(&dir).expect("scratch");
    }

    #[test]
    fn custody_recovers_one_unanswered_debit_after_sigkill() {
        for committed in [false, true] {
            crash_at_intent(committed);
        }
    }

    fn crash_at_intent(committed: bool) {
        use rustix::process::{getpid, kill_process, Signal};
        use std::os::unix::process::ExitStatusExt;
        let build = [0x5Au8; 32];
        let run_id = clock::now().wall_ns;
        let ops_cfg = crate::applier::Ops {
            forms: build,
            carry_every: NonZeroU64::new(200).expect("nonzero"),
        };

        if let Some(path) = std::env::var_os("SEMARB_TEST_CUSTODY_CRASH_DIR") {
            let dir = PathBuf::from(path);
            let writer =
                Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).expect("open"));
            let stop = StopSignal::new();
            let running = crate::applier::spawn_run(
                &writer, None, Some(&ops_cfg), run_id,
                &Arc::new(crate::latency::LatencyRegistry::new()), &stop,
            ).expect("start both planes");
            let (_fold_handle, ledger) = running.custody;

            writer
                .append_durable(Record::Began {
                    run_id,
                    monotonic_clock: clock::MONOTONIC_CLOCK.to_owned(),
                    binary_sha256: build,
                })
                .expect("began");
            let bundle = codec::provenance::load_scoped_bundle(&loopback_sources(), |origin| {
                origin == "kalshi"
            })
            .expect("bundle");
            for source in bundle.frames {
                writer
                    .append_with_class(
                        Record::Frame {
                            stream_id: 99,
                            origin: source.origin,
                            channel: source.channel,
                            account: String::new(),
                            direction: Direction::In,
                            kind: 200,
                            payload: source.payload,
                        },
                        StorageClass::Permanent,
                    )
                    .expect("bundle frame");
            }
            writer
                .append_durable(Record::Word {
                    said: "Kill-9 custody recovery rehearsal".to_owned(),
                    at: "2026-12-14T23:00:00Z".to_owned(),
                    given_in: "kill9-drill".to_owned(),
                    acting: vec!["kalshi".to_owned()],
                    withdrawn_bound: None,
                })
                .expect("word");
            writer.append_durable(Record::Frame {
                stream_id: 1,
                origin: "kalshi".to_owned(),
                channel: "rest/balance".to_owned(),
                account: "drill".to_owned(),
                direction: Direction::In,
                kind: 200,
                payload: evidence::read("20261205T073848Z/kalshi/portfolio_balance.json"),
            }).expect("recorded account balance");
            for i in 0..2_500u32 {
                let payload = json!({
                    "markets": [{
                        "ticker": format!("KXBURST-{i}"),
                        "event_ticker": format!("EVBURST-{i}"),
                        "status": "active",
                        "yes_bid_dollars": "0.4500",
                        "yes_ask_dollars": "0.5500",
                        "close_time": "2027-01-01T00:00:00Z"
                    }]
                })
                .to_string()
                .into_bytes();
                writer
                    .append_with_class(
                        Record::Frame {
                            stream_id: 5,
                            origin: "kalshi".to_owned(),
                            channel: "rest/markets".to_owned(),
                            account: String::new(),
                            direction: Direction::In,
                            kind: 200,
                            payload,
                        },
                        StorageClass::Rolling,
                    )
                    .expect("burst market frame");
            }
            let tail_seq = writer.next_seq();
            let _ = ledger.at(tail_seq, |f| f.view.cut_u64()).expect("folded tail");
            // Serialized size is measured independently from resident memory.
            let encoded_bytes = ledger
                .as_custody(|f| {
                    let mut buf = Vec::new();
                    f.view.encode(&mut buf);
                    buf.len()
                })
                .expect("encode custody view");
            eprintln!(
                "plane1_custody encoded view after 2,500 catalog frames: {} bytes ({} KiB)",
                encoded_bytes,
                encoded_bytes / 1024
            );
            assert!(
                encoded_bytes < 100 * 1024 * 1024,
                "custody footprint {encoded_bytes} bytes exceeded 100 MiB"
            );

            // The checkpoint must already exist at the instant of failure.
            let wait = Instant::now();
            while ledger.stored().expect("custody store").next < tail_seq.0 {
                assert!(wait.elapsed() < Duration::from_secs(10), "custody store stalled");
                thread::sleep(Duration::from_millis(1));
            }
            let plane_dir = intake::ops::plane_dir(&dir, &build, codec::Plane::Custody);
            let built = intake::ops::advance(
                &plane_dir,
                Some(tape::blob::BlobStore::for_tape_dir(&dir)),
                ops_cfg.carry_every,
                intake::ops::Keep::Newest,
                &mut |_| {},
            )
            .expect("advance live custody ops checkpoint");
            assert!(!built.is_empty(), "expected custody checkpoint to be built");

            // Pin the crash between the durable intent and its first application.
            // Nothing in the ops store can supply this reservation on restart.
            let (signal, frozen) = mpsc::channel();
            let (_resume, wait) = mpsc::channel::<()>();
            let _blocked = ledger.ask(tail_seq, move |_| {
                signal.send(()).expect("frozen");
                let _ = wait.recv();
            }).expect("freeze applier");
            frozen.recv_timeout(Duration::from_secs(5)).expect("applier froze");
            if std::env::var("SEMARB_TEST_COMMIT_INTENT").expect("crash boundary") == "false" {
                kill_process(getpid(), Signal::KILL).expect("terminate before commit");
                unreachable!("the process received SIGKILL");
            }
            writer.append_durable(Record::OrderIntent {
                origin: "kalshi".into(),
                account: "drill".into(),
                client_order_id: "interrupted".into(),
                asset: "USD".into(),
                worst_debit: "1.37".into(),
                worst_loss: "1.37".into(),
                deadline_monotonic_ns: u64::MAX,
                payload: b"{}".to_vec(),
            }).expect("durable order intent");
            kill_process(getpid(), Signal::KILL).expect("terminate the child");
            unreachable!("the process received SIGKILL");
        }

        let dir = scratch("plane1-kill9-ops");
        let child = std::process::Command::new(std::env::current_exe().expect("test runner"))
            .args([
                "--exact",
                "orders::drills::plane1_custody_drills::custody_recovers_one_unanswered_debit_after_sigkill",
                "--nocapture",
            ])
            .env("SEMARB_TEST_CUSTODY_CRASH_DIR", &dir)
            .env("SEMARB_TEST_COMMIT_INTENT", committed.to_string())
            .status()
            .expect("launch custody child");
        assert_eq!(child.signal(), Some(Signal::KILL.as_raw()));

        let fixture = scratch("kill9-endpoint");
        let (cfg, _listener, _server) = seed(&fixture);
        let bundle = codec::provenance::load_scoped_bundle(&loopback_sources(), |origin| origin == "kalshi")
            .expect("loopback bundle");
        let governor = Arc::new(crate::governor::RateGovernor::new());
        let _ = governor.configure_from_term_events(&bundle.declarations);
        // Include tape reopening, checkpoint recovery, tail catch-up and a socket round trip.
        let t_recover = Instant::now();
        let writer = Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).expect("reopen"));
        let stop = StopSignal::new();
        let running = crate::applier::spawn_run(
            &writer, None, Some(&ops_cfg), run_id,
            &Arc::new(crate::latency::LatencyRegistry::new()), &stop,
        ).expect("restart both planes");
        let (fold_handle, ledger) = running.custody;
        // The supervisor selects a role by the beginning of the kernel thread name.
        let plan = crate::pinning::Plan::parse("applier=0;custody=1;*=2").expect("thread roles");
        let catalog = running.catalog.0.thread().name().expect("catalog thread");
        let custody = fold_handle.thread().name().expect("custody thread");
        assert_eq!(plan.cpus_of(catalog), plan.cpus_of("applier"));
        assert_eq!(plan.cpus_of(custody), plan.cpus_of("custody"));
        assert!(Arc::ptr_eq(ledger.guards(), running.catalog.1.guards()));
        let submissions = Submissions::bind(&dir).expect("bind order gate");
        let boundary = {
            let orders = ledger.clone();
            let writer = Arc::clone(&writer);
            let stop = stop.clone();
            let planes = PlaneBoundaryConfig {
                cells_path: Some(crate::applier::cells_path(&dir, None)),
                ..Default::default()
            };
            thread::spawn(move || serve_order_boundary_with_planes(
                submissions, writer, orders, cfg.credentials, cfg.trust, cfg.host_overrides,
                None, governor, stop, run_id, None, planes, codec::declared().expect("bindings"),
            ))
        };
        let reply = Submitter::new(&dir).record(b"{}");
        assert!(matches!(reply, Err(tape::submission::Unrecorded::Refused(ref why))
            if why == "missing_client_order_id"), "gate reply: {reply:?}");
        assert!(ledger.restart().is_some(), "custody restored its own checkpoint");
        let (cut, listings) = ledger.now(move |folded| {
            let view = &folded.view;
            let key: view::ReserveKey = ("kalshi".into(), "drill".into(), "interrupted".into());
            assert_eq!(view.has_client_order_id(&key.0, &key.1, &key.2), committed);
            assert_eq!(view.submission_cut(&key).is_some(), committed);
            assert_eq!(view.open_reserves().len(), usize::from(committed));
            if committed {
                let reserve = &view.open_reserves()[&key];
                let pool = (key.0, key.1, view::scoped_key(reserve.asset.id()));
                assert!(reserve.worst_debit == ratio(137, 100) && reserve.worst_loss == ratio(137, 100));
                assert!(view.reserved_debit(&pool) == reserve.worst_debit);
            }
            (view.cut_u64(), view.listings().len())
        }).expect("custody gate answered after restart");
        let recover_ms = t_recover.elapsed().as_millis();
        eprintln!(
            "plane1_custody kill-9 restart recovery: {recover_ms} ms (committed={committed}, cut={cut}, listings={listings})"
        );
        assert_eq!(listings, 0, "restarted custody must hold 0 unpinned burst listings");
        assert!(
            recover_ms < 10_000,
            "custody restart recovery took {recover_ms} ms (limit < 10,000 ms)"
        );

        let recovered = ledger.now(|state| {
            assert!(!state.view.accounts().is_empty(), "recorded balance missing from custody");
            let mut bytes = Vec::new();
            state.view.encode(&mut bytes);
            state.market.encode(&mut bytes);
            bytes
        }).expect("custody bytes");
        let mut reader = TapeReader::open(&dir).expect("cold tape");
        let mut cold = intake::bus::Publisher::new(
            intake::Fold::custody_with_blob_store(reader.blob_store()).for_plane(codec::Plane::Custody),
        );
        while let Some(receipt) = reader.read_next().expect("cold receipt") {
            cold.take(&receipt).expect("cold custody fold");
        }
        let mut expected = Vec::new();
        cold.folded().view.encode(&mut expected);
        cold.folded().market.encode(&mut expected);
        assert!(recovered == expected, "custody differs from straight replay");
        eprintln!("recovered custody equals straight replay in all {} bytes", expected.len());

        stop.trigger("kill9_drill_done");
        let _ = writer.close("kill9_drill_done");
        boundary.join().expect("boundary");
        fold_handle.join().expect("phase2 join");
        running.catalog.0.join().expect("catalog fold");
        fs::remove_dir_all(fixture).expect("clean endpoint");
        let _ = fs::remove_dir_all(&dir);
    }

    /// End-to-end loopback fault-injection drill for Canonical Sequential / Contingent Multi-Leg
    /// Execution inside `capture::orders` covering all five real scenarios + cold `order_audit`:
    /// - A. Full fill (10/10): child parks on out-of-order arrival, fires qty 10 on parent fill,
    ///   and passes `Auditor::open_custody`.
    /// - B. Zero fill / venue reject (HTTP 400 + terminal 0-fill IOC): child never touches wire
    ///   and writes zero WAL intents.
    /// - C. Partial fill scaling (6/10, grant-backed): child scales wire qty strictly to 6 lots,
    ///   records `"contingent_parent_filled": "6"`, and passes cold `Auditor::open_custody`.
    /// - D. `WireUncertain` on parent: child fails closed (`contingent_parent_uncertain`), 0 wire.
    /// - E. Child book guard breached while parent in flight: child refuses (`book_guard_breached`),
    ///   0 wire, 0 WAL intents.
    /// - F. Adversarial `Auditor` tamper check: forging `"contingent_parent_filled": "10"` on
    ///   the 6/10 partial-fill child returns `Verdict::Contradicted`.
    #[test]
    fn contingent_sequential_execution_drill_covers_all_five_scenarios_and_audits() {
        use super::super::audit::{Auditor, Verdict};
        use exact::name::{Agreement, Scoped};
        use exact::num::{PosQ, Q};
        use rustls::{ServerConnection, StreamOwned};
        use std::io::Write;
        use std::sync::{mpsc, Arc, Mutex};
        use tape::record::{Direction, Record};
        use tape::retention::StorageClass;
        use tape::shm::cells::{CellBook, Cells};
        use tape::store::{TapeConfig, TapeWriter};
        use tape::submission::{Submissions, Submitter};
        use view::custody::{CatalogReply, CatalogRequest, PinListing};
        use view::encoding::Encoded;
        use view::{Act, ContingentParent, DecisionRef, GuardSource, OrderIntent, OrderRequest, QuoteGuard};

        let dir = scratch("contingent-seq-drill");
        let _ = fs::remove_dir_all(&dir);
        let (cfg, listener, server_cfg) = seed(&dir);
        let run_id = clock::now().wall_ns;
        let writer = Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).expect("open"));
        let stop = StopSignal::new();

        let (fold_handle, ledger) = crate::applier::spawn_custody(
            Arc::clone(&writer),
            writer.tap(usize::MAX).expect("tap"),
            None,
            &crate::applier::Shared::detached(),
            Arc::new(crate::latency::LatencyRegistry::new()),
            stop.clone(),
        )
        .expect("spawn custody applier");

        let began = writer
            .append_durable(Record::Began {
                run_id,
                monotonic_clock: clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0; 32],
            })
            .expect("began");
        let bundle =
            codec::provenance::load_scoped_bundle(&loopback_sources(), |origin| origin == "kalshi")
                .expect("loopback bundle");
        let governor = Arc::new(crate::governor::RateGovernor::new());
        let _ = governor.configure_from_term_events(&bundle.declarations);
        for source in bundle.frames {
            writer
                .append_with_class(
                    Record::Frame {
                        stream_id: 99,
                        origin: source.origin,
                        channel: source.channel,
                        account: String::new(),
                        direction: Direction::In,
                        kind: 200,
                        payload: source.payload,
                    },
                    StorageClass::Permanent,
                )
                .expect("bundle frame");
        }
        writer
            .append_durable(Record::Word {
                said: "Contingent sequential execution drill".to_owned(),
                at: "2026-12-17T03:00:00Z".to_owned(),
                given_in: "contingent-seq-drill".to_owned(),
                acting: vec!["kalshi".to_owned()],
                withdrawn_bound: None,
            })
            .expect("word");
        let snap_payload = json!({
            "type": "orderbook_snapshot",
            "sid": 1,
            "seq": 1,
            "msg": {
                "market_ticker": "KXPIN1",
                "yes_dollars_fp": [["0.4800", "200.00"]],
                "no_dollars_fp": [["0.5000", "200.00"]]
            }
        })
        .to_string()
        .into_bytes();
        let snap_env = writer
            .append_with_class(
                Record::Frame {
                    stream_id: 7,
                    origin: "kalshi".to_owned(),
                    channel: "ws/v2".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 1,
                    payload: snap_payload,
                },
                StorageClass::Permanent,
            )
            .expect("book snapshot");
        let _ = ledger.now(|f| f.view.cut_u64()).expect("synced");

        let cells_path = dir.join("plane2.cells");
        let cells_writer = Cells::create(&cells_path, run_id).expect("cells");
        let kxka = Agreement::of(Scoped::of(b"kalshi market", b"KXPIN1"));
        let kxka_slot = cells_writer
            .slot("kalshi", kxka.id().registry(), kxka.id().code())
            .expect("kxka slot");
        assert!(cells_writer.claim(kxka_slot, 1));
        let cell_sequence = cells_writer
            .write(
                kxka_slot,
                &CellBook {
                    book_sequence: 1,
                    receipt: snap_env.seq.0,
                    epoch: 0,
                    wall_ns: snap_env.stamp.wall_ns,
                    monotonic_ns: snap_env.stamp.monotonic_ns,
                    stream_id: 7,
                    bid_scales: (2, 0),
                    ask_scales: (2, 0),
                    flags: 0,
                    bids: &[(48, 200)],
                    asks: &[(50, 200)],
                },
            )
            .expect("write book cell");

        let p3_view = build_plane3_kalshi_view("KXPIN1", "EVPIN1", "SERPIN1");
        let valid_pin: PinListing = p3_view
            .view
            .extract_pin_listing("kalshi", &kxka, [0xABu8; 32], None)
            .expect("pin docs")
            .expect("extract pin");
        let catalog_path = dir.join("catalog");
        let pin_srv = valid_pin.clone();
        let kxka_srv = kxka.clone();
        let catalog_srv = LoopbackCatalog::bind(catalog_path.clone(), move |req| match req {
            CatalogRequest::Pin { origin, listing, at_least }
                if origin == "kalshi" && listing == kxka_srv =>
            {
                let mut pin = pin_srv.clone();
                pin.catalog_cut = at_least;
                CatalogReply::Pinned(Box::new(pin))
            }
            CatalogRequest::Pin { .. } => CatalogReply::Unknown {
                why: "not_in_catalog".to_owned(),
                cut: 3,
            },
            CatalogRequest::Search { .. } => CatalogReply::Found {
                cut: 3,
                listings: Vec::new(),
                complete: Vec::new(),
            },
            CatalogRequest::Factors { claims, .. } => CatalogReply::Lowered {
                cursor: view::custody::SemanticCursor {
                    epoch: [1; 32],
                    next: 3,
                    chain: [2; 32],
                    revision: 0,
                    continuation: [0; 32],
                },
                complete: claims.is_empty(),
                digest: [0; 32],
                form: [0u8; 32],
                census: Vec::new(),
                relation: Vec::new(),
            },
            CatalogRequest::FactorsSince { from, .. } => CatalogReply::Changes {
                from,
                to: view::custody::SemanticCursor { next: 3, ..from },
                digest: [0; 32],
                form: [0u8; 32],
                census: Vec::new(),
                removed: Vec::new(),
                replaced: Vec::new(),
            },
        })
        .expect("bind loopback catalog");

        let cut = snap_env.seq.0;
        let menu = [23; 32];
        let mut publication = crate::decisions::grants::Publication::new(
            None,
            intake::execution::PolicyOwner {
                tape: crate::orders::tape_identity(&writer).unwrap().1,
                epoch: began.seq.0,
                run: run_id,
            },
        );
        let chain = publication.chain(&writer, cut).expect("decision cut");

        // Record every wire POST received by the loopback venue server (`client_order_id -> count`).
        let wire_orders: Arc<Mutex<Vec<(String, String)>>> = Arc::new(Mutex::new(Vec::new()));
        let wire_orders_srv = Arc::clone(&wire_orders);
        let (e_parent_seen_tx, e_parent_seen_rx) = mpsc::channel();
        let (e_parent_release_tx, e_parent_release_rx) = mpsc::channel();
        let e_parent_release = Arc::new(Mutex::new(e_parent_release_rx));
        let (server_lifetime, shutdown) = mpsc::channel::<()>();

        let server = thread::spawn(move || {
            listener.set_nonblocking(true).expect("nb");
            while matches!(shutdown.try_recv(), Err(mpsc::TryRecvError::Empty)) {
                let stream = match listener.accept() {
                    Ok((s, _)) => s,
                    Err(err) if err.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(1));
                        continue;
                    }
                    Err(_) => break,
                };
                let server_cfg = Arc::clone(&server_cfg);
                let wire_orders_srv = Arc::clone(&wire_orders_srv);
                let e_parent_seen_tx = e_parent_seen_tx.clone();
                let e_parent_release = Arc::clone(&e_parent_release);
                thread::spawn(move || {
                    stream.set_nonblocking(false).expect("blocking");
                    let _ = stream.set_read_timeout(Some(Duration::from_secs(10)));
                    let conn = ServerConnection::new(server_cfg).expect("srv conn");
                    let mut tls = StreamOwned::new(conn, stream);
                    while tls.conn.is_handshaking() {
                        if tls.conn.complete_io(&mut tls.sock).is_err() {
                            return;
                        }
                    }
                    while let Some((_method, _target, body)) = read_request(&mut tls) {
                        let req_json: serde_json::Value = match serde_json::from_slice(&body) {
                            Ok(v) => v,
                            Err(_) => json!({}),
                        };
                        let cid = match req_json["client_order_id"].as_str() {
                            Some(s) => s.to_owned(),
                            None => "ord".to_owned(),
                        };
                        let count = match req_json["count"].as_str() {
                            Some(s) => s.to_owned(),
                            None => String::new(),
                        };
                        wire_orders_srv.lock().unwrap().push((cid.clone(), count.clone()));

                        if cid == "seq-d-parent" {
                            // Scenario D: drop TCP/TLS connection abruptly -> WireUncertain!
                            break;
                        }
                        if cid == "seq-b1-parent" {
                            // Scenario B1: VenueRejected (HTTP 400).
                            let payload = r#"{"error":{"code":"invalid_parameters","message":"rejected"}}"#;
                            let resp = format!(
                                "HTTP/1.1 400 Bad Request\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{}",
                                payload.len(),
                                payload
                            );
                            if tls.write_all(resp.as_bytes()).is_err() || tls.flush().is_err() {
                                break;
                            }
                            continue;
                        }
                        if cid == "seq-e-parent" {
                            let _ = e_parent_seen_tx.send(());
                            let _ = e_parent_release.lock().unwrap().recv_timeout(Duration::from_secs(10));
                        }
                        let (fill_count, remaining_count) = match cid.as_str() {
                            "seq-b2-parent" => ("0.00".to_owned(), "0.00".to_owned()),
                            "seq-c-parent" => ("6.00".to_owned(), "0.00".to_owned()),
                            _ => (count.clone(), "0.00".to_owned()),
                        };
                        let payload = json!({
                            "order_id": format!("exch-{cid}"),
                            "client_order_id": cid,
                            "ticker": "KXPIN1",
                            "fill_count": fill_count,
                            "remaining_count": remaining_count,
                            "ts_ms": 1797478000000u64
                        })
                        .to_string();
                        let resp = format!(
                            "HTTP/1.1 201 Created\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{}",
                            payload.len(),
                            payload
                        );
                        if tls.write_all(resp.as_bytes()).is_err() || tls.flush().is_err() {
                            break;
                        }
                    }
                });
            }
        });

        let (_guard_tx, guard_ch) = guard_channel().expect("guard channel");
        let submissions = Submissions::bind(&dir).expect("bind submissions");
        let submitter = Submitter::new(&dir);
        let grants = publication.grants.clone();
        let warmup = Arc::new(super::super::Warmup::default());
        let boundary = {
            let writer = Arc::clone(&writer);
            let ledger = ledger.clone();
            let creds = Arc::clone(&cfg.credentials);
            let trust = Arc::clone(&cfg.trust);
            let host_overrides = cfg.host_overrides.clone();
            let governor = Arc::clone(&governor);
            let stop = stop.clone();
            let planes = PlaneBoundaryConfig {
                grants,
                warmup: warmup.clone(),
                catalog_socket: Some(catalog_path.clone()),
                catalog_ledger: None,
                cells_path: Some(cells_path.clone()),
                local_orders: None,
            };
            thread::spawn(move || {
                serve_order_boundary_with_planes(
                    submissions,
                    writer,
                    ledger,
                    creds,
                    trust,
                    host_overrides,
                    None,
                    governor,
                    stop,
                    run_id,
                    Some(guard_ch),
                    planes,
                    codec::declared().expect("fixture bindings"),
                );
            })
        };

        let deadline = clock::now().monotonic_ns + 60_000_000_000;
        let source = GuardSource::Book { origin: "kalshi".into(), listing: kxka.clone() };
        let read = view::MarketRead {
            source: source.clone(),
            run: run_id,
            slot: kxka_slot,
            cell_sequence,
            cut: snap_env.seq.0 + 1,
            stamp: view::Stamp {
                wall_ns: snap_env.stamp.wall_ns,
                monotonic_ns: snap_env.stamp.monotonic_ns,
            },
            epoch: Some(0),
            stream_id: Some(7),
            stream_label: None,
            valid_ns: None,
            generation: cut,
            version: menu,
            max_age_ns: deadline - snap_env.stamp.monotonic_ns,
        };
        let ioc_req = |id: &str, qty: u64, alt: u64, contingent: Option<ContingentParent>| OrderRequest {
            client_order_id: id.to_owned(),
            origin: "kalshi".to_owned(),
            account: None,
            act: Act::Enter {
                listing: kxka.clone(),
                intent: OrderIntent::BuyLong,
                quantity: Q::from_u64(qty),
                limit: ratio(50, 100),
                immediate: true,
                post_only: false,
            },
            deadline_monotonic_ns: deadline,
            decision: Some(DecisionRef { menu, chain, alternative: alt, cut }),
            guards: Vec::new(),
            contingent,
            semantic: None,
        };

        // Publish one jointly funded grant covering Scenario A (col 0: full 10/10) and
        // Scenario C (col 1: partial 6/10 scaled child).
        let a_parent = ioc_req("seq-a-parent", 10, 0, None);
        let a_child = ioc_req(
            "seq-a-child",
            10,
            0,
            Some(ContingentParent {
                client_order_id: "seq-a-parent".into(),
                origin: "kalshi".into(),
                account: Some("drill-key".into()),
                parent_quantity: Q::from_u64(10),
                child_lot: PosQ::one(),
            }),
        );
        let c_parent = ioc_req("seq-c-parent", 10, 1, None);
        let c_child = ioc_req(
            "seq-c-child",
            10,
            1,
            Some(ContingentParent {
                client_order_id: "seq-c-parent".into(),
                origin: "kalshi".into(),
                account: Some("drill-key".into()),
                parent_quantity: Q::from_u64(10),
                child_lot: PosQ::one(),
            }),
        );
        let granted = [&a_parent, &a_child, &c_parent, &c_child];
        let mut grant_auths = Vec::new();
        let mut templates = Vec::new();
        let mut exercises = Vec::new();
        for req in granted {
            let mut canonical = req.clone();
            canonical.deadline_monotonic_ns = 0;
            let ex = view::Exercise { request: req.clone(), reads: vec![read.clone()] };
            grant_auths.push(json!({
                "cut": cut,
                "menu": menu,
                "chain": chain,
                "alternative": req.decision.as_ref().unwrap().alternative,
                "client_order_id": req.client_order_id,
                "pin": req.pin_target(),
                "request_sha256": tape::blob::sha256_bytes(&encode_order_req(&canonical)),
                "market_sha256": view::MarketRead::commitment(&ex.reads),
                "expires_monotonic_ns": req.deadline_monotonic_ns,
            }));
            let mut tpl = ex.clone();
            view::encoding::GrantTrigger::reset(&mut tpl);
            let mut bytes = Vec::new();
            tpl.encode(&mut bytes);
            templates.push(bytes);
            exercises.push(ex);
        }
        let mut grant = json!({
            "cut": cut,
            "menu": tape::blob::digest_hex(&menu),
            "chain": tape::blob::digest_hex(&chain),
            "acts": [{"column": 0}, {"column": 1}],
            "orders": granted.iter().map(|r| &r.client_order_id).collect::<Vec<_>>(),
            "authorizations": grant_auths,
        });
        grant["issuance"] = json!(intake::execution::Issuance {
            cursor: publication.cursor_for(""),
            content: tape::blob::sha256_bytes(&serde_json::to_vec(&grant).unwrap()),
        });
        let seq = publication
            .record(
                &writer,
                Record::EconomicDecision {
                    cut: tape::record::Seq(cut),
                    schema: tape::record::ECONOMIC_INLINE_SCHEMA,
                    payload: serde_json::to_vec(&grant).expect("grant bytes"),
                },
                &[snap_env.seq],
            )
            .expect("publish grant");
        let mut preparation = super::super::prepare::Context {
            warmup,
            hosts: cfg.host_overrides.clone(),
            sources: super::super::exercise::Sources::new(cells_path.clone(), run_id),
            ledger: ledger.clone(),
            credentials: cfg.credentials.clone(),
            catalog: super::super::PinSource::Remote(super::super::CatalogClient::new(catalog_path.clone(), stop.clone())),
            stop: stop.clone(),
            reactor: None,
        };
        let ready = preparation
            .prepare(
                &writer,
                &publication.grants,
                super::super::prepare::Request::Prepare {
                    seq: seq.0,
                    requests: templates,
                    triggers: None,
                },
            )
            .expect("prepare sequential grant");
        assert!(ready.failed.is_empty(), "all 4 sequential legs must prepare: {:?}", ready.failed);

        let encode_ex = |ex: &view::Exercise| {
            let mut out = Vec::new();
            ex.encode(&mut out);
            out
        };

        // --- Scenario A: Full Fill (10/10), child submitted BEFORE parent (out-of-order!) ---
        let child_a_handle = {
            let dir_c = dir.clone();
            let bytes = encode_ex(&exercises[1]);
            thread::spawn(move || Submitter::new(&dir_c).send(&bytes))
        };
        // Give child a moment to park in `contingent_children`; assert ZERO wire traffic yet.
        thread::sleep(Duration::from_millis(30));
        assert!(
            wire_orders.lock().unwrap().is_empty(),
            "contingent child must never touch wire before parent confirms filled"
        );
        let ack_a_parent = submitter
            .send(&encode_ex(&exercises[0]))
            .expect("parent A must dispatch");
        assert_eq!(ack_a_parent, "http 201");
        let ack_a_child = child_a_handle
            .join()
            .expect("child A thread")
            .expect("child A must fire automatically after parent fills 10/10");
        assert_eq!(ack_a_child, "http 201");

        // --- Scenario C: Partial Fill Scaling (6/10 -> scales child wire body to qty 6!) ---
        let child_c_handle = {
            let dir_c = dir.clone();
            let bytes = encode_ex(&exercises[3]);
            thread::spawn(move || Submitter::new(&dir_c).send(&bytes))
        };
        thread::sleep(Duration::from_millis(30));
        let ack_c_parent = submitter
            .send(&encode_ex(&exercises[2]))
            .expect("parent C must dispatch");
        assert_eq!(ack_c_parent, "http 201");
        let ack_c_child = child_c_handle
            .join()
            .expect("child C thread")
            .expect("partial-fill scaled child C must fire");
        assert_eq!(ack_c_child, "http 201");

        // Helper for direct (non-grant) parent + child pairs in Scenarios B1, B2, D, E.
        let direct_ioc = |id: &str, qty: u64, guards: Vec<QuoteGuard>, contingent: Option<ContingentParent>| {
            OrderRequest {
                client_order_id: id.to_owned(),
                origin: "kalshi".to_owned(),
                account: None,
                act: Act::Enter {
                    listing: kxka.clone(),
                    intent: OrderIntent::BuyLong,
                    quantity: Q::from_u64(qty),
                    limit: ratio(50, 100),
                    immediate: true,
                    post_only: false,
                },
                deadline_monotonic_ns: deadline,
                decision: None,
                guards,
                contingent,
                semantic: None,
            }
        };

        // --- Scenario B1: Parent VenueRejected (HTTP 400) -> child never touches wire ---
        let b1_child_handle = {
            let dir_c = dir.clone();
            let req = direct_ioc(
                "seq-b1-child",
                5,
                Vec::new(),
                Some(ContingentParent {
                    client_order_id: "seq-b1-parent".into(),
                    origin: "kalshi".into(),
                    account: Some("drill-key".into()),
                    parent_quantity: Q::from_u64(5),
                    child_lot: PosQ::one(),
                }),
            );
            thread::spawn(move || Submitter::new(&dir_c).send(&encode_order_req(&req)))
        };
        thread::sleep(Duration::from_millis(30));
        let _ = submitter.send(&encode_order_req(&direct_ioc("seq-b1-parent", 5, Vec::new(), None)));
        let err_b1 = b1_child_handle
            .join()
            .expect("b1 thread")
            .expect_err("child B1 must refuse on parent VenueRejected")
            .to_string();
        assert_eq!(err_b1, "submission refused: contingent_parent_rejected");

        // --- Scenario B2: Parent terminal 0-fill IOC -> child never touches wire ---
        let b2_child_handle = {
            let dir_c = dir.clone();
            let req = direct_ioc(
                "seq-b2-child",
                5,
                Vec::new(),
                Some(ContingentParent {
                    client_order_id: "seq-b2-parent".into(),
                    origin: "kalshi".into(),
                    account: Some("drill-key".into()),
                    parent_quantity: Q::from_u64(5),
                    child_lot: PosQ::one(),
                }),
            );
            thread::spawn(move || Submitter::new(&dir_c).send(&encode_order_req(&req)))
        };
        thread::sleep(Duration::from_millis(30));
        let _ = submitter.send(&encode_order_req(&direct_ioc("seq-b2-parent", 5, Vec::new(), None)));
        let err_b2 = b2_child_handle
            .join()
            .expect("b2 thread")
            .expect_err("child B2 must refuse on parent 0-fill")
            .to_string();
        assert_eq!(err_b2, "submission refused: contingent_parent_unfilled");

        // --- Scenario E: Child book guard breached while parent is in flight -> refused cleanly ---
        let e_child_handle = {
            let dir_c = dir.clone();
            let req = direct_ioc(
                "seq-e-child",
                4,
                vec![QuoteGuard {
                    source,
                    low: Some(ratio(47, 100)),
                    high: Some(ratio(51, 100)),
                }],
                Some(ContingentParent {
                    client_order_id: "seq-e-parent".into(),
                    origin: "kalshi".into(),
                    account: Some("drill-key".into()),
                    parent_quantity: Q::from_u64(4),
                    child_lot: PosQ::one(),
                }),
            );
            thread::spawn(move || Submitter::new(&dir_c).send(&encode_order_req(&req)))
        };
        thread::sleep(Duration::from_millis(30));
        let e_parent_handle = {
            let dir_c = dir.clone();
            let req = direct_ioc("seq-e-parent", 4, Vec::new(), None);
            thread::spawn(move || Submitter::new(&dir_c).send(&encode_order_req(&req)))
        };
        e_parent_seen_rx
            .recv_timeout(Duration::from_secs(5))
            .expect("parent E on wire");
        // Mutate Venue 1's SHM book cell (and record the matching tape frame) while parent E is
        // in flight: best bid drops 0.48 -> 0.30 (< 0.47 guard floor).
        let snap2_payload = json!({
            "type": "orderbook_snapshot",
            "sid": 1,
            "seq": 2,
            "msg": {
                "market_ticker": "KXPIN1",
                "yes_dollars_fp": [["0.3000", "200.00"]],
                "no_dollars_fp": [["0.5000", "200.00"]]
            }
        })
        .to_string()
        .into_bytes();
        let snap2_env = writer
            .append_with_class(
                Record::Frame {
                    stream_id: 7,
                    origin: "kalshi".to_owned(),
                    channel: "ws/v2".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 1,
                    payload: snap2_payload,
                },
                StorageClass::Permanent,
            )
            .expect("second book snapshot");
        cells_writer
            .write(
                kxka_slot,
                &CellBook {
                    book_sequence: 2,
                    receipt: snap2_env.seq.0,
                    epoch: 0,
                    wall_ns: snap2_env.stamp.wall_ns,
                    monotonic_ns: snap2_env.stamp.monotonic_ns,
                    stream_id: 7,
                    bid_scales: (2, 0),
                    ask_scales: (2, 0),
                    flags: 0,
                    bids: &[(30, 200)],
                    asks: &[(50, 200)],
                },
            )
            .expect("mutate book cell");
        e_parent_release_tx.send(()).unwrap();
        let ack_e_parent = e_parent_handle
            .join()
            .expect("parent E thread")
            .expect("parent E must fill");
        assert_eq!(ack_e_parent, "http 201");
        let err_e = e_child_handle
            .join()
            .expect("child E thread")
            .expect_err("child E must refuse when book guard breached during parent flight")
            .to_string();
        assert_eq!(err_e, "submission refused: book_guard_breached");

        // --- Scenario D: Parent WireUncertain (connection dropped) -> child fails closed ---
        let d_child_handle = {
            let dir_c = dir.clone();
            let req = direct_ioc(
                "seq-d-child",
                5,
                Vec::new(),
                Some(ContingentParent {
                    client_order_id: "seq-d-parent".into(),
                    origin: "kalshi".into(),
                    account: Some("drill-key".into()),
                    parent_quantity: Q::from_u64(5),
                    child_lot: PosQ::one(),
                }),
            );
            thread::spawn(move || Submitter::new(&dir_c).send(&encode_order_req(&req)))
        };
        thread::sleep(Duration::from_millis(30));
        let _ = submitter.send(&encode_order_req(&direct_ioc("seq-d-parent", 5, Vec::new(), None)));
        let err_d = d_child_handle
            .join()
            .expect("d thread")
            .expect_err("child D must fail closed on parent WireUncertain")
            .to_string();
        assert_eq!(err_d, "submission refused: contingent_parent_uncertain");

        // Verify exact wire traffic across ALL five scenarios!
        {
            let sent = wire_orders.lock().unwrap();
            assert!(
                sent.iter().any(|(id, c)| id == "seq-a-child" && c == "10.00"),
                "Scenario A child must hit wire with qty 10.00: {sent:?}"
            );
            assert!(
                sent.iter().any(|(id, c)| id == "seq-c-child" && c == "6.00"),
                "Scenario C partial-fill child must hit wire scaled to qty 6.00: {sent:?}"
            );
            for forbidden in ["seq-b1-child", "seq-b2-child", "seq-d-child", "seq-e-child"] {
                assert!(
                    !sent.iter().any(|(id, _)| id == forbidden),
                    "refused/failed child {forbidden} must NEVER hit wire: {sent:?}"
                );
            }
        }

        // Shut down live boundary cleanly before running cold `order_audit`!
        stop.trigger("contingent_drill_done");
        drop(server_lifetime);
        let _ = writer.close("contingent_drill_done");
        boundary.join().expect("boundary join");
        fold_handle.join().expect("custody fold join");
        server.join().expect("server join");
        drop(preparation);
        drop(catalog_srv);
        drop(cells_writer);
        let _ = fs::remove_file(&cells_path);

        // Cold `Auditor::open_custody` over the complete tape (ZERO SHM, ZERO catalog socket)!
        let mut auditor =
            Auditor::open_custody(&dir, None, tape::blob::BlobStore::for_tape_dir(&dir))
                .expect("open custody auditor");
        let mut findings = Vec::new();
        while let Some(f) = auditor.judge_next().expect("judge_next") {
            findings.push(f);
        }
        assert!(
            findings.iter().any(|f| f.client_order_id == "seq-a-child"),
            "missing seq-a-child audit finding"
        );
        assert!(
            findings.iter().any(|f| f.client_order_id == "seq-c-child"),
            "missing seq-c-child audit finding"
        );
        for forbidden in ["seq-b1-child", "seq-b2-child", "seq-d-child", "seq-e-child"] {
            assert!(
                !findings.iter().any(|f| f.client_order_id == forbidden),
                "child {forbidden} must write ZERO WAL intents"
            );
        }
        for f in &findings {
            assert_eq!(
                f.verdict,
                Verdict::Supported,
                "cold Auditor must support {}: {:?}",
                f.client_order_id,
                f.verdict
            );
        }

        // --- Scenario F: Adversarial tamper on partial-fill child's contingent_parent_filled ---
        let tampered_dir = rewritten(&dir, "contingent-tamper-fill", |record| {
            if let Record::OrderIntent {
                client_order_id,
                payload,
                ..
            } = record
            {
                if client_order_id == "seq-c-child" {
                    let mut meta: serde_json::Value =
                        serde_json::from_slice(payload).expect("meta");
                    meta["contingent_parent_filled"] = json!("10");
                    *payload = meta.to_string().into_bytes();
                }
            }
        });
        let mut bad_auditor = Auditor::open_custody(
            &tampered_dir,
            None,
            tape::blob::BlobStore::for_tape_dir(&tampered_dir),
        )
        .expect("open tampered auditor");
        let mut contradicted = false;
        while let Some(f) = bad_auditor.judge_next().expect("judge tampered") {
            if f.client_order_id == "seq-c-child" {
                assert!(
                    matches!(f.verdict, Verdict::Contradicted(_)),
                    "forged contingent_parent_filled exceeding tape fill MUST be Contradicted: {:?}",
                    f.verdict
                );
                contradicted = true;
            }
        }
        assert!(contradicted, "tampered seq-c-child finding must appear");
        let _ = fs::remove_dir_all(&tampered_dir);
        let _ = fs::remove_dir_all(&dir);
    }

    /// End-to-end CONSTITUTION §6.3 EXEC guard-dispatch loopback drill:
    /// 1. `prepare_grant` with `triggers: Some(encoded_deps)` arms `intake::hot_path::market::Live`
    ///    directly inside `capture::orders::reactor` (zero `decide` watcher, zero Unix socket IPC).
    /// 2. With zero Unix-socket `Submitter` open, crossing the guard band on `.changes` SHM fires
    ///    the pre-authorized `GrantTrigger` via `PendingSubmission::local` straight into `OrderInbox`
    ///    and emits the real wire HTTP POST onto the loopback venue server.
    /// 3. Adversarial controls: a malformed trigger dependency fails closed without displacing the
    ///    serving policy, and superseding `seq` immediately disarms a previously armed EXEC policy.
    #[test]
    fn exec_reactor_fires_guarded_order_in_process_without_decide_and_retires_on_supersede() {
        use exact::name::{Agreement, Scoped};
        use exact::num::Q;
        use rustls::{ServerConnection, StreamOwned};
        use std::io::Write;
        use std::sync::{mpsc, Arc, Mutex};
        use tape::record::{Direction, Record};
        use tape::retention::StorageClass;
        use tape::shm::{
            cells::{CellBook, Cells},
            changes::{Change as ShmChange, Level, Made, Top},
        };
        use tape::store::{TapeConfig, TapeWriter};
        use tape::submission::Submissions;
        use view::custody::{CatalogReply, CatalogRequest, PinListing};
        use view::encoding::Encoded;
        use view::{Act, DecisionRef, GuardSource, OrderIntent, OrderRequest, QuoteGuard};

        let dir = scratch("exec-reactor-guard-dispatch");
        let _ = fs::remove_dir_all(&dir);
        let (cfg, listener, server_cfg) = seed(&dir);
        let run_id = clock::now().wall_ns;
        let writer = Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).expect("open"));
        let stop = StopSignal::new();

        let (fold_handle, ledger) = crate::applier::spawn_custody(
            Arc::clone(&writer),
            writer.tap(usize::MAX).expect("tap"),
            None,
            &crate::applier::Shared::detached(),
            Arc::new(crate::latency::LatencyRegistry::new()),
            stop.clone(),
        )
        .expect("spawn custody applier");

        let began = writer
            .append_durable(Record::Began {
                run_id,
                monotonic_clock: clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0; 32],
            })
            .expect("began");
        let bundle =
            codec::provenance::load_scoped_bundle(&loopback_sources(), |origin| origin == "kalshi")
                .expect("loopback bundle");
        let governor = Arc::new(crate::governor::RateGovernor::new());
        let _ = governor.configure_from_term_events(&bundle.declarations);
        for source in bundle.frames {
            writer
                .append_with_class(
                    Record::Frame {
                        stream_id: 99,
                        origin: source.origin,
                        channel: source.channel,
                        account: String::new(),
                        direction: Direction::In,
                        kind: 200,
                        payload: source.payload,
                    },
                    StorageClass::Permanent,
                )
                .expect("bundle frame");
        }
        writer
            .append_durable(Record::Word {
                said: "EXEC §6.3 guard dispatch drill".to_owned(),
                at: "2026-12-17T20:30:00Z".to_owned(),
                given_in: "exec-reactor-drill".to_owned(),
                acting: vec!["kalshi".to_owned()],
                withdrawn_bound: None,
            })
            .expect("word");
        let snap_payload = json!({
            "type": "orderbook_snapshot",
            "sid": 1,
            "seq": 1,
            "msg": {
                "market_ticker": "KXPIN1",
                "yes_dollars_fp": [["0.4800", "200.00"]],
                "no_dollars_fp": [["0.5000", "200.00"]]
            }
        })
        .to_string()
        .into_bytes();
        let snap_env = writer
            .append_with_class(
                Record::Frame {
                    stream_id: 7,
                    origin: "kalshi".to_owned(),
                    channel: "ws/v2".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 1,
                    payload: snap_payload,
                },
                StorageClass::Permanent,
            )
            .expect("book snapshot");
        let _ = ledger.now(|f| f.view.cut_u64()).expect("synced");

        let cells_path = dir.join("plane2.cells");
        let cells_writer = Cells::create(&cells_path, run_id).expect("cells");
        let origin_slot = cells_writer.slot("kalshi", b"", b"").expect("origin slot");
        assert!(cells_writer.claim(origin_slot, 0));
        let kxka = Agreement::of(Scoped::of(b"kalshi market", b"KXPIN1"));
        let kxka_slot = cells_writer
            .slot("kalshi", kxka.id().registry(), kxka.id().code())
            .expect("kxka slot");
        assert!(cells_writer.claim(kxka_slot, 1));
        let cell_sequence = cells_writer
            .write(
                kxka_slot,
                &CellBook {
                    book_sequence: 1,
                    receipt: snap_env.seq.0,
                    epoch: 0,
                    wall_ns: snap_env.stamp.wall_ns,
                    monotonic_ns: snap_env.stamp.monotonic_ns,
                    stream_id: 7,
                    bid_scales: (2, 0),
                    ask_scales: (2, 0),
                    flags: 0,
                    bids: &[(48, 200)],
                    asks: &[(50, 200)],
                },
            )
            .expect("write initial book cell");

        let p3_view = build_plane3_kalshi_view("KXPIN1", "EVPIN1", "SERPIN1");
        let valid_pin: PinListing = p3_view
            .view
            .extract_pin_listing("kalshi", &kxka, [0xABu8; 32], None)
            .expect("pin docs")
            .expect("extract pin");
        let catalog_path = dir.join("catalog");
        let pin_srv = valid_pin.clone();
        let kxka_srv = kxka.clone();
        let catalog_srv = LoopbackCatalog::bind(catalog_path.clone(), move |req| match req {
            CatalogRequest::Pin { origin, listing, at_least }
                if origin == "kalshi" && listing == kxka_srv =>
            {
                let mut pin = pin_srv.clone();
                pin.catalog_cut = at_least;
                CatalogReply::Pinned(Box::new(pin))
            }
            CatalogRequest::Pin { .. } => CatalogReply::Unknown {
                why: "not_in_catalog".to_owned(),
                cut: 3,
            },
            CatalogRequest::Search { .. } => CatalogReply::Found {
                cut: 3,
                listings: Vec::new(),
                complete: Vec::new(),
            },
            CatalogRequest::Factors { claims, .. } => CatalogReply::Lowered {
                cursor: view::custody::SemanticCursor {
                    epoch: [1; 32],
                    next: 3,
                    chain: [2; 32],
                    revision: 0,
                    continuation: [0; 32],
                },
                complete: claims.is_empty(),
                digest: [0; 32],
                form: [0u8; 32],
                census: Vec::new(),
                relation: Vec::new(),
            },
            CatalogRequest::FactorsSince { from, .. } => CatalogReply::Changes {
                from,
                to: view::custody::SemanticCursor { next: 3, ..from },
                digest: [0; 32],
                form: [0u8; 32],
                census: Vec::new(),
                removed: Vec::new(),
                replaced: Vec::new(),
            },
        })
        .expect("bind loopback catalog");

        let cut = snap_env.seq.0;
        let menu = [0x63u8; 32];
        let mut publication = crate::decisions::grants::Publication::new(
            None,
            intake::execution::PolicyOwner {
                tape: crate::orders::tape_identity(&writer).unwrap().1,
                epoch: began.seq.0,
                run: run_id,
            },
        );
        let chain = publication.chain(&writer, cut).expect("decision cut");

        let wire_orders: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(Vec::new()));
        let wire_orders_srv = Arc::clone(&wire_orders);
        let (server_lifetime, shutdown) = mpsc::channel::<()>();
        let server = thread::spawn(move || {
            listener.set_nonblocking(true).expect("nb");
            while matches!(shutdown.try_recv(), Err(mpsc::TryRecvError::Empty)) {
                let stream = match listener.accept() {
                    Ok((s, _)) => s,
                    Err(err) if err.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(1));
                        continue;
                    }
                    Err(_) => break,
                };
                let server_cfg = Arc::clone(&server_cfg);
                let wire_orders_srv = Arc::clone(&wire_orders_srv);
                thread::spawn(move || {
                    stream.set_nonblocking(false).expect("blocking");
                    let _ = stream.set_read_timeout(Some(Duration::from_secs(10)));
                    let conn = ServerConnection::new(server_cfg).expect("srv conn");
                    let mut tls = StreamOwned::new(conn, stream);
                    while tls.conn.is_handshaking() {
                        if tls.conn.complete_io(&mut tls.sock).is_err() {
                            return;
                        }
                    }
                    while let Some((_method, _target, body)) = read_request(&mut tls) {
                        let req_json: serde_json::Value = match serde_json::from_slice(&body) {
                            Ok(v) => v,
                            Err(_) => json!({}),
                        };
                        let cid = match req_json["client_order_id"].as_str() {
                            Some(s) => s.to_owned(),
                            None => "ord".to_owned(),
                        };
                        wire_orders_srv.lock().unwrap().push(cid.clone());
                        let payload = json!({
                            "order_id": format!("exch-{cid}"),
                            "client_order_id": cid,
                            "ticker": "KXPIN1",
                            "fill_count": "5.00",
                            "remaining_count": "0.00",
                            "ts_ms": 1797478000000u64
                        })
                        .to_string();
                        let resp = format!(
                            "HTTP/1.1 201 Created\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{}",
                            payload.len(),
                            payload
                        );
                        if tls.write_all(resp.as_bytes()).is_err() || tls.flush().is_err() {
                            break;
                        }
                    }
                });
            }
        });

        let (exec_reactor, exec_inbox) =
            super::super::reactor::spawn(stop.clone()).expect("spawn exec reactor");
        let submissions = Submissions::bind(&dir).expect("bind submissions");
        let grants = publication.grants.clone();
        let warmup = Arc::new(super::super::Warmup::default());
        let boundary = {
            let writer = Arc::clone(&writer);
            let ledger = ledger.clone();
            let creds = Arc::clone(&cfg.credentials);
            let trust = Arc::clone(&cfg.trust);
            let host_overrides = cfg.host_overrides.clone();
            let governor = Arc::clone(&governor);
            let stop = stop.clone();
            let planes = PlaneBoundaryConfig {
                grants,
                warmup: warmup.clone(),
                catalog_socket: Some(catalog_path.clone()),
                catalog_ledger: None,
                cells_path: Some(cells_path.clone()),
                local_orders: Some(Arc::new(Mutex::new(Some(exec_inbox)))),
            };
            thread::spawn(move || {
                serve_order_boundary_with_planes(
                    submissions,
                    writer,
                    ledger,
                    creds,
                    trust,
                    host_overrides,
                    None,
                    governor,
                    stop,
                    run_id,
                    None,
                    planes,
                    codec::declared().expect("fixture bindings"),
                );
            })
        };

        let mut preparation = super::super::prepare::Context {
            warmup,
            hosts: cfg.host_overrides.clone(),
            sources: super::super::exercise::Sources::new(cells_path.clone(), run_id),
            ledger: ledger.clone(),
            credentials: cfg.credentials.clone(),
            catalog: super::super::PinSource::Remote(super::super::CatalogClient::new(catalog_path.clone(), stop.clone())),
            stop: stop.clone(),
            reactor: Some(Arc::new(exec_reactor)),
        };

        let deadline = clock::now().monotonic_ns + 60_000_000_000;
        let source = GuardSource::Book {
            origin: "kalshi".into(),
            listing: kxka.clone(),
        };
        let make_read = |seq_cell: u64, cut_ex: u64, stamp: tape::clock::Stamp| view::MarketRead {
            source: source.clone(),
            run: run_id,
            slot: kxka_slot,
            cell_sequence: seq_cell,
            cut: cut_ex,
            stamp: view::Stamp {
                wall_ns: stamp.wall_ns,
                monotonic_ns: stamp.monotonic_ns,
            },
            epoch: Some(0),
            stream_id: Some(7),
            stream_label: None,
            valid_ns: None,
            generation: cut,
            version: menu,
            max_age_ns: deadline - stamp.monotonic_ns,
        };
        let init_read = make_read(cell_sequence, snap_env.seq.0 + 1, snap_env.stamp);

        let make_guarded = |id: &str, low_cents: u64| OrderRequest {
            client_order_id: id.to_owned(),
            origin: "kalshi".to_owned(),
            account: None,
            act: Act::Enter {
                listing: kxka.clone(),
                intent: OrderIntent::BuyLong,
                quantity: Q::from_u64(5),
                limit: ratio(50, 100),
                immediate: false,
                post_only: true,
            },
            deadline_monotonic_ns: deadline,
            decision: Some(DecisionRef {
                menu,
                chain,
                alternative: 0,
                cut,
            }),
            guards: vec![QuoteGuard {
                source: source.clone(),
                low: Some(ratio(low_cents, 100)),
                high: None,
            }],
            contingent: None,
            semantic: None,
        };

        let publish_policy = |publication: &mut crate::decisions::grants::Publication,
                              req: &OrderRequest,
                              read: &view::MarketRead| {
            let mut canonical = req.clone();
            canonical.deadline_monotonic_ns = 0;
            let ex = view::Exercise {
                request: req.clone(),
                reads: vec![read.clone()],
            };
            let mut tpl = ex.clone();
            view::encoding::GrantTrigger::reset(&mut tpl);
            let mut tpl_bytes = Vec::new();
            tpl.encode(&mut tpl_bytes);
            let mut dep_bytes = Vec::new();
            read.encode(&mut dep_bytes);
            let mut grant = json!({
                "cut": cut,
                "menu": tape::blob::digest_hex(&menu),
                "chain": tape::blob::digest_hex(&chain),
                "acts": [{"column": 0}],
                "orders": [&req.client_order_id],
                "authorizations": [{
                    "cut": cut,
                    "menu": menu,
                    "chain": chain,
                    "alternative": 0,
                    "client_order_id": req.client_order_id,
                    "pin": req.pin_target(),
                    "request_sha256": tape::blob::sha256_bytes(&encode_order_req(&canonical)),
                    "market_sha256": view::MarketRead::commitment(&ex.reads),
                    "expires_monotonic_ns": req.deadline_monotonic_ns,
                }],
            });
            grant["issuance"] = json!(intake::execution::Issuance {
                cursor: publication.cursor_for(""),
                content: tape::blob::sha256_bytes(&serde_json::to_vec(&grant).unwrap()),
            });
            let seq = publication
                .record(
                    &writer,
                    Record::EconomicDecision {
                        cut: tape::record::Seq(cut),
                        schema: tape::record::ECONOMIC_INLINE_SCHEMA,
                        payload: serde_json::to_vec(&grant).expect("grant bytes"),
                    },
                    &[snap_env.seq],
                )
                .expect("publish decision");
            (seq.0, vec![tpl_bytes], vec![dep_bytes])
        };

        // Scenario 1: arm Policy 1 (best_bid >= 0.55) inside EXEC with zero decide process.
        let req1 = make_guarded("exec-guarded-1", 55);
        let (seq1, tpls1, deps1) = publish_policy(&mut publication, &req1, &init_read);
        let bad = preparation.prepare(
            &writer,
            &publication.grants,
            super::super::prepare::Request::Prepare {
                seq: seq1,
                requests: tpls1.clone(),
                triggers: Some(vec![vec![0xFF, 0x00, 0x42]]),
            },
        );
        assert!(bad.is_err(), "malformed trigger dependency must be refused");

        let ready1 = preparation
            .prepare(
                &writer,
                &publication.grants,
                super::super::prepare::Request::Prepare {
                    seq: seq1,
                    requests: tpls1,
                    triggers: Some(deps1),
                },
            )
            .expect("prepare EXEC-owned guarded policy 1");
        assert_eq!(ready1.ready, vec!["exec-guarded-1"]);

        thread::sleep(Duration::from_millis(60));
        assert!(
            wire_orders.lock().unwrap().is_empty(),
            "order must stay dormant before guard crosses"
        );

        let cross1_payload = json!({
            "type": "orderbook_snapshot",
            "sid": 1,
            "seq": 2,
            "msg": {
                "market_ticker": "KXPIN1",
                "yes_dollars_fp": [["0.5600", "200.00"]],
                "no_dollars_fp": [["0.4200", "200.00"]]
            }
        })
        .to_string()
        .into_bytes();
        let cross1_env = writer
            .append_with_class(
                Record::Frame {
                    stream_id: 7,
                    origin: "kalshi".to_owned(),
                    channel: "ws/v2".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 1,
                    payload: cross1_payload,
                },
                StorageClass::Permanent,
            )
            .expect("append crossing book snapshot");
        let cross1_stamp = cross1_env.stamp;
        let cross1_receipt = cross1_env.seq.0;
        let cross1_seq = cells_writer
            .write(
                kxka_slot,
                &CellBook {
                    book_sequence: 2,
                    receipt: cross1_receipt,
                    epoch: 0,
                    wall_ns: cross1_stamp.wall_ns,
                    monotonic_ns: cross1_stamp.monotonic_ns,
                    stream_id: 7,
                    bid_scales: (2, 0),
                    ask_scales: (2, 0),
                    flags: 0,
                    bids: &[(56, 200)],
                    asks: &[(58, 200)],
                },
            )
            .expect("write crossing book cell");
        cells_writer
            .changes()
            .publish(
                Made {
                    receipt: cross1_receipt,
                    stream_id: 7,
                    wall_ns: cross1_stamp.wall_ns,
                    monotonic_ns: cross1_stamp.monotonic_ns,
                },
                &[ShmChange::Book {
                    slot: kxka_slot,
                    cell_seq: cross1_seq,
                    top: Top {
                        epoch: 0,
                        held: true,
                        bid: Some(Level {
                            price: 56,
                            quantity: 200,
                            price_scale: 2,
                            quantity_scale: 0,
                        }),
                        ask: Some(Level {
                            price: 58,
                            quantity: 200,
                            price_scale: 2,
                            quantity_scale: 0,
                        }),
                    },
                }],
            )
            .expect("publish crossing change");

        let wait_start = Instant::now();
        while wire_orders.lock().unwrap().is_empty() {
            assert!(
                wait_start.elapsed() < Duration::from_secs(5),
                "EXEC in-process reactor failed to emit guarded order on SHM crossing"
            );
            thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(
            *wire_orders.lock().unwrap(),
            vec!["exec-guarded-1".to_owned()]
        );

        // Scenario 2 (Adversarial): arm Policy 2 (best_bid >= 0.62), then immediately supersede
        // with Policy 3 (`triggers: None`) — crossing 0.65 must emit ZERO orders for Policy 2.
        let read2 = make_read(cross1_seq, cross1_receipt + 1, cross1_stamp);
        let req2 = make_guarded("exec-guarded-superseded", 62);
        let (seq2, tpls2, deps2) = publish_policy(&mut publication, &req2, &read2);
        let ready2 = preparation
            .prepare(
                &writer,
                &publication.grants,
                super::super::prepare::Request::Prepare {
                    seq: seq2,
                    requests: tpls2,
                    triggers: Some(deps2),
                },
            )
            .expect("prepare EXEC policy 2");
        assert_eq!(ready2.ready, vec!["exec-guarded-superseded"]);

        // Supersede seq2 with seq3 (a higher-threshold guarded policy at 0.90).
        let req3 = make_guarded("exec-guarded-3", 90);
        let (seq3, tpls3, deps3) = publish_policy(&mut publication, &req3, &read2);
        let ready3 = preparation
            .prepare(
                &writer,
                &publication.grants,
                super::super::prepare::Request::Prepare {
                    seq: seq3,
                    requests: tpls3,
                    triggers: Some(deps3),
                },
            )
            .expect("supersede EXEC policy 2");
        assert_eq!(ready3.ready, vec!["exec-guarded-3"]);

        let cross2_stamp = clock::now();
        let cross2_receipt = cross1_receipt + 1;
        let cross2_seq = cells_writer
            .write(
                kxka_slot,
                &CellBook {
                    book_sequence: 3,
                    receipt: cross2_receipt,
                    epoch: 0,
                    wall_ns: cross2_stamp.wall_ns,
                    monotonic_ns: cross2_stamp.monotonic_ns,
                    stream_id: 7,
                    bid_scales: (2, 0),
                    ask_scales: (2, 0),
                    flags: 0,
                    bids: &[(65, 200)],
                    asks: &[(67, 200)],
                },
            )
            .expect("write superseded crossing cell");
        cells_writer
            .changes()
            .publish(
                Made {
                    receipt: cross2_receipt,
                    stream_id: 7,
                    wall_ns: cross2_stamp.wall_ns,
                    monotonic_ns: cross2_stamp.monotonic_ns,
                },
                &[ShmChange::Book {
                    slot: kxka_slot,
                    cell_seq: cross2_seq,
                    top: Top {
                        epoch: 0,
                        held: true,
                        bid: Some(Level {
                            price: 65,
                            quantity: 200,
                            price_scale: 2,
                            quantity_scale: 0,
                        }),
                        ask: Some(Level {
                            price: 67,
                            quantity: 200,
                            price_scale: 2,
                            quantity_scale: 0,
                        }),
                    },
                }],
            )
            .expect("publish superseded crossing change");

        thread::sleep(Duration::from_millis(80));
        assert_eq!(
            *wire_orders.lock().unwrap(),
            vec!["exec-guarded-1".to_owned()],
            "superseded EXEC policy must remain disarmed on later crossing"
        );

        stop.trigger("drill_complete");
        drop(server_lifetime);
        let _ = writer.close("drill_complete");
        boundary.join().expect("join boundary");
        fold_handle.join().expect("join fold");
        server.join().expect("join loopback server");
        drop(preparation);
        drop(catalog_srv);
        drop(cells_writer);
        let _ = fs::remove_file(&cells_path);

        // Cold custody audit must independently support the in-process EXEC-triggered order.
        let mut auditor = super::super::audit::Auditor::open_custody(
            &dir,
            None,
            tape::blob::BlobStore::for_tape_dir(&dir),
        )
        .expect("open custody auditor");
        let mut findings = Vec::new();
        while let Some(f) = auditor.judge_next().expect("judge_next") {
            findings.push(f);
        }
        assert!(
            findings.iter().any(|f| f.client_order_id == "exec-guarded-1"
                && f.verdict == super::super::audit::Verdict::Supported),
            "cold custody audit must support exec-guarded-1: {findings:?}"
        );
        assert!(
            !findings.iter().any(|f| f.client_order_id == "exec-guarded-superseded"),
            "superseded policy must write zero WAL intents"
        );
        let _ = fs::remove_dir_all(&dir);
    }
}

#[cfg(test)]
mod order_fast_path_drills {
    use super::*;
    use crate::orders::{
        admit_prepared_with_overlay_and_cell, admit_with_overlay_and_cell, audit,
        prepare_request_bytes, wire_request, write_guard_cancel_wal_bytes,
        write_prepared_wal_bytes, Local,
    };
    use codec::order_wire::CancelTemplate;
    use exact::name::{Agreement, Scoped};
    use exact::num::{PosMag, Sign, Q};
    use tape::clock;
    use tape::record::Direction;
    use tape::retention::StorageClass;
    use view::{Act, OrderIntent, OrderRequest};

    fn ratio(numer: u64, denom: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("nonzero"))
    }

    #[test]
    fn direct_byte_order_and_cancel_fast_path_matches_value_path_and_measures_latency() {
        let dir = scratch("order-fast-path");
        let _ = fs::remove_dir_all(&dir);
        let (cfg, _listener, _server_cfg) = seed(&dir);
        let run_id = clock::now().wall_ns;
        let writer = Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).expect("open"));
        writer
            .append_durable(Record::Began {
                run_id,
                monotonic_clock: clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0; 32],
            })
            .expect("began");
        let bundle =
            codec::provenance::load_scoped_bundle(&loopback_sources(), |origin| origin == "kalshi")
                .expect("loopback bundle");
        for source in bundle.frames {
            writer
                .append_with_class(
                    Record::Frame {
                        stream_id: 99,
                        origin: source.origin,
                        channel: source.channel,
                        account: String::new(),
                        direction: Direction::In,
                        kind: 200,
                        payload: source.payload,
                    },
                    StorageClass::Permanent,
                )
                .expect("bundle frame");
        }
        writer
            .append_durable(Record::Word {
                said: "Review 4 fast-path parity & latency drill".to_owned(),
                at: "2026-12-15T00:50:00Z".to_owned(),
                given_in: "order-fast-path-drill".to_owned(),
                acting: vec!["kalshi".to_owned()],
                withdrawn_bound: None,
            })
            .expect("word");
        writer
            .append_with_class(
                Record::Frame {
                    stream_id: 1,
                    origin: "kalshi".to_owned(),
                    channel: "rest/series".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload: json!({
                        "series": {
                            "ticker": "SERFAST1",
                            "fee_type": "quadratic",
                            "fee_multiplier": 1
                        }
                    })
                    .to_string()
                    .into_bytes(),
                },
                StorageClass::Permanent,
            )
            .expect("series frame");
        writer
            .append_with_class(
                Record::Frame {
                    stream_id: 1,
                    origin: "kalshi".to_owned(),
                    channel: "rest/events".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload: json!({
                        "events": [{
                            "event_ticker": "EVFAST1",
                            "series_ticker": "SERFAST1",
                            "markets": [{
                                "ticker": "KXFAST1",
                                "event_ticker": "EVFAST1",
                                "notional_value_dollars": "1.0000",
                                "fractional_trading_enabled": true,
                                "price_ranges": [{
                                    "start": "0.0000",
                                    "end": "1.0000",
                                    "step": "0.0100"
                                }]
                            }]
                        }]
                    })
                    .to_string()
                    .into_bytes(),
                },
                StorageClass::Permanent,
            )
            .expect("events frame");
        let _ = writer.close("seed-fast-path");

        let mut fold = intake::Fold::with_blob_store(tape::blob::BlobStore::for_tape_dir(&dir));
        let mut reader = tape::store::TapeReader::open(&dir).expect("reader");
        while let Some(env) = reader.read_next().expect("read") {
            let _ = fold.take(&env);
        }
        let folded = fold.folded().clone();
        let kx = Agreement::of(Scoped::of(b"kalshi market", b"KXFAST1"));
        let now = clock::now();
        let acct = cfg.credentials.account_id("kalshi").to_owned();
        let host = cfg
            .host_overrides
            .get("kalshi")
            .cloned()
            .expect("kalshi host override");
        let local = Local {
            wall_ns: now.wall_ns,
            monotonic_ns: now.monotonic_ns,
            host: Some(host.as_str().into()),
            credential_account: acct.into(),
            credentialed: true,
            sessions: Default::default(),
        };
        let req = OrderRequest {
            client_order_id: "fast-enter-1".to_owned(),
            origin: "kalshi".to_owned(),
            account: None,
            act: Act::Enter {
                listing: kx,
                intent: OrderIntent::BuyLong,
                quantity: Q::from_u64(2),
                limit: ratio(45, 100),
                immediate: false,
                post_only: true,
            },
            deadline_monotonic_ns: now.monotonic_ns + 5_000_000_000,
            decision: None,
            guards: Vec::new(),
            contingent: None,
            semantic: None,
        };

        // 1. Exact parity between direct-byte fast path and legacy `serde_json::Value` path.
        let legacy_val = wire_request(&folded, &req, &local).expect("legacy wire_request");
        let legacy_admitted =
            admit_with_overlay_and_cell(&folded, &[], &legacy_val, &local, None)
                .expect("legacy admit");
        let prep = prepare_request_bytes(&folded, &req, &local).expect("direct-byte prepare");
        let mut attempt = prep.clone();
        attempt.deadline_monotonic_ns -= 1;
        assert!(std::sync::Arc::ptr_eq(&attempt.prepared, &prep.prepared));
        assert_eq!(prep.deadline_monotonic_ns, req.deadline_monotonic_ns);
        let fast_admitted =
            admit_prepared_with_overlay_and_cell(&folded, &[], &prep, &local, None)
                .expect("direct-byte admit");

        // The very same debit must constrain its sibling on either side
        // of custody's WAL cut. Leave less than two such debits available.
        let mut replica = folded.clone();
        let account = &fast_admitted.account;
        let unit = exact::name::Asset::of(Scoped::of(b"asset", prep.asset.as_bytes()));
        let cut = replica.view.cut_u64();
        let prior = replica.view.funding_revision("kalshi", account).unwrap();
        let balance = Q::from_u64(100);
        let debit = fast_admitted.effective_debit.clone();
        let mut sibling = crate::orders::PendingIntent {
            seq: cut, origin: "kalshi".into(), account: account.clone(),
            client_order_id: "independent".into(), asset: unit.clone(),
            worst_debit: balance.clone(), listing_code: None, position: None, liquidity: None,
            released: false, acted: false,
        };
        let check = |v: &view::Folded, other: &crate::orders::PendingIntent| {
            admit_prepared_with_overlay_and_cell(v, std::slice::from_ref(other), &prep, &local, None)
                .map(|admitted| v.view.funding_revision("kalshi", &admitted.account).unwrap())
        };
        assert!(matches!(check(&replica, &sibling), Err(err) if err.reason == "insufficient_buying_power"));
        sibling.worst_debit = balance.sub(&debit);
        assert!(check(&replica, &sibling).unwrap().current());
        let stamp = view::Stamp { wall_ns: now.wall_ns, monotonic_ns: now.monotonic_ns };
        let submit = |client: &str, amount: Q| view::Event::OrderSubmitted {
            origin: "kalshi".into(), account: account.clone(), client_order_id: client.into(),
            asset: unit.clone(), worst_debit: amount.clone(), worst_loss: amount,
            order_intent: None, listing: None, body_sha256: None, body_bytes: 0,
            governing_term_sources: Vec::new(),
        };
        replica.apply(cut + 1, stamp, &submit("independent", sibling.worst_debit.clone()));
        assert!(!prior.current());
        let renewed = check(&replica, &sibling).expect("charge the folded intent once");
        assert!(renewed.current());
        replica.apply(cut + 2, stamp, &submit("last-unit", debit));
        assert!(!renewed.current(), "a second commitment must close the refreshed fence");
        assert!(matches!(check(&replica, &sibling), Err(err) if err.reason == "insufficient_buying_power"));

        assert_eq!(fast_admitted.method, legacy_admitted.method);
        assert_eq!(fast_admitted.target, legacy_admitted.target);
        assert_eq!(fast_admitted.asset, legacy_admitted.asset);
        assert_eq!(fast_admitted.worst_debit, legacy_admitted.worst_debit);
        assert_eq!(fast_admitted.worst_loss, legacy_admitted.worst_loss);
        assert!(fast_admitted.effective_debit == legacy_admitted.effective_debit);
        let parsed_fast_body: serde_json::Value =
            serde_json::from_slice(&prep.body_bytes).expect("valid JSON wire body");
        assert_eq!(parsed_fast_body, legacy_val["body"]);

        // Direct-byte WAL payload parses into the exact `audit::Reading` struct with zero drift.
        let wal_bytes = write_prepared_wal_bytes(
            &prep,
            false,
            fast_admitted.liquidity.as_ref(),
            fast_admitted.cut,
            local.wall_ns,
            local.monotonic_ns,
            &host,
            None,
            None,
        )
        .expect("wal bytes");
        let wal_val: serde_json::Value =
            serde_json::from_slice(&wal_bytes).expect("valid WAL JSON");
        assert_eq!(wal_val["method"], legacy_admitted.method);
        assert_eq!(wal_val["target"], legacy_admitted.target);
        assert_eq!(wal_val["body"], legacy_val["body"]);
        assert_eq!(
            wal_val["liquidity"],
            fast_admitted
                .liquidity
                .as_ref()
                .expect("liquidity")
                .encoded()
                .expect("encode reservation")
        );
        let reading: audit::Reading =
            serde_json::from_value(wal_val["admitted"].clone()).expect("audit::Reading parses");
        assert_eq!(reading.cut, fast_admitted.cut);

        // 2. Latency measurement: 200 iterations of direct-byte enter vs legacy path + guard cancel.
        let mut legacy_enter_ns = Vec::with_capacity(200);
        for _ in 0..200 {
            let t0 = Instant::now();
            let v = wire_request(&folded, &req, &local).expect("legacy prep");
            let _adm =
                admit_with_overlay_and_cell(&folded, &[], &v, &local, None).expect("legacy admit");
            let body_bytes = v["body"].to_string().into_bytes();
            std::hint::black_box(&body_bytes);
            legacy_enter_ns.push(t0.elapsed().as_nanos());
        }
        legacy_enter_ns.sort_unstable();

        let mut fast_enter_ns = Vec::with_capacity(200);
        for _ in 0..200 {
            let t0 = Instant::now();
            let p = prepare_request_bytes(&folded, &req, &local).expect("prep");
            let adm = admit_prepared_with_overlay_and_cell(&folded, &[], &p, &local, None)
                .expect("admit");
            let wal = write_prepared_wal_bytes(
                &p,
                false,
                adm.liquidity.as_ref(),
                adm.cut,
                local.wall_ns,
                local.monotonic_ns,
                &host,
                None,
                None,
            )
            .expect("wal");
            std::hint::black_box(&wal);
            fast_enter_ns.push(t0.elapsed().as_nanos());
        }
        fast_enter_ns.sort_unstable();

        let tpl = CancelTemplate::compile(&fast_admitted.endpoint).expect("compile cancel tpl");
        let mut target_buf = String::with_capacity(128);
        let mut body_buf = Vec::with_capacity(128);
        let mut cancel_ns = Vec::with_capacity(200);
        for _ in 0..200 {
            let t0 = Instant::now();
            let m = tpl
                .render_into("ord-12345", Some("KXFAST1"), &mut target_buf, &mut body_buf)
                .expect("render");
            let wal = write_guard_cancel_wal_bytes(
                m,
                &target_buf,
                &body_buf,
                "fast-enter-1",
                "ord-12345",
                fast_admitted.cut + 1,
                local.wall_ns,
                local.monotonic_ns,
                &host,
                None,
            );
            std::hint::black_box(&wal);
            cancel_ns.push(t0.elapsed().as_nanos());
        }
        cancel_ns.sort_unstable();
        eprintln!(
            "order_fast_path (N=200): legacy_enter p50={} us p99={} us | fast_enter+wal p50={} us p99={} us max={} us | cancel_tpl+wal p50={} ns p99={} ns max={} ns",
            legacy_enter_ns[100] / 1_000,
            legacy_enter_ns[198] / 1_000,
            fast_enter_ns[100] / 1_000,
            fast_enter_ns[198] / 1_000,
            fast_enter_ns[199] / 1_000,
            cancel_ns[100],
            cancel_ns[198],
            cancel_ns[199],
        );

        let _ = fs::remove_dir_all(&dir);
    }

    /// Positive and adversarial control for `CONSTITUTION.md §1.2, §IV.1, §XI.2`:
    /// live capture extracts listing pins directly from its own in-process Plane 1 catalog fold
    /// (`PinSource::Local`) with ZERO external `semarb-catalog` Unix socket/process, produces
    /// pins whose `(catalog_cut, catalog_chain)` verify bit-identically under `intake::bus::join`,
    /// adopts listings through `pins::Lane` with no catalog socket on disk, and fails closed
    /// immediately on undeclared listings or wrong-plane extraction.
    #[test]
    fn local_catalog_pin_source_links_catalog_chain_and_works_without_external_catalog_socket() {
        use super::super::pins::{preload, Lane, LaneSource, PinSource};
        use intake::bus::join::{Follower, Replica};
        use intake::bus::Followed;
        use tape::record::Seq;

        let dir = scratch("local-pin-source");
        let ring = dir.join("pub.ring");
        let bus = crate::applier::Bus {
            ring: ring.clone(),
            bytes: 16 * 1024 * 1024,
        };
        let writer = Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).expect("open"));
        let stop = StopSignal::new();
        let run_id = clock::now().wall_ns;
        let latency = Arc::new(crate::latency::LatencyRegistry::new());
        let crate::applier::Running {
            catalog: (catalog_thread, catalog_ledger),
            custody: (custody_thread, custody_ledger),
        } = crate::applier::spawn_run(
            &writer,
            Some(&bus),
            None,
            run_id,
            &latency,
            &stop,
        )
        .expect("spawn_run");

        writer
            .append_durable(Record::Began {
                run_id,
                monotonic_clock: clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0; 32],
            })
            .expect("began");
        for origin in ["capture", "kalshi"] {
            writer
                .append_durable(intake::declarations::readers(origin))
                .expect("readers");
        }
        for kind in ["series", "events", "markets"] {
            writer
                .append_durable(Record::Frame {
                    stream_id: 1,
                    origin: "kalshi".into(),
                    channel: format!("rest/{kind}"),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload: evidence::read(&format!("20261205T0700Z/kalshi/catalog_{kind}.json")),
                })
                .expect("recorded Kalshi catalog");
        }
        let after_catalog = writer.next_seq();
        let listings: Vec<Agreement> = catalog_ledger
            .view_at(after_catalog, |v| {
                v.resolved_listings().take(3).map(|l| l.agreement).collect()
            })
            .expect("catalog view");
        assert_eq!(listings.len(), 3, "expected 3 real Kalshi listings from recorded fixture");
        // Confirm NO external `catalog` Unix socket exists anywhere on disk.
        assert!(!dir.join("catalog").exists());

        // 1. Adversarial wrong-plane control: custody ledger must refuse `extract_pin`.
        let wrong_plane = custody_ledger.extract_pin("kalshi", &listings[0], after_catalog);
        assert!(
            matches!(wrong_plane, Err(ref why) if why == "extract_pin requires catalog ledger"),
            "custody ledger must fail closed on extract_pin"
        );

        // 2. Positive + adversarial batched `preload` via `PinSource::Local(catalog_ledger)`:
        //    two declared real Kalshi listings succeed and pin into custody; one undeclared
        //    listing fails closed immediately with its per-order reason without blocking them.
        let undeclared = Agreement::of(Scoped::of(b"kalshi market", b"KX-DOES-NOT-EXIST"));
        let mut missing = std::collections::BTreeSet::new();
        missing.insert(("kalshi".to_owned(), view::scoped_key(listings[0].id())));
        missing.insert(("kalshi".to_owned(), view::scoped_key(listings[1].id())));
        missing.insert(("kalshi".to_owned(), view::scoped_key(undeclared.id())));
        let mut source = PinSource::Local(catalog_ledger.clone());
        let failures = preload(missing, &mut source, &writer, &custody_ledger, &stop)
            .expect("local preload");
        assert_eq!(failures.len(), 1, "only the undeclared listing may fail: {failures:?}");
        let undeclared_err = failures
            .get(&("kalshi".to_owned(), view::scoped_key(undeclared.id())))
            .expect("undeclared failure recorded");
        assert!(
            matches!(
                undeclared_err.split_once(':'),
                Some((_, "the catalog holds no declaration of this listing at its cut"))
            ),
            "unexpected undeclared reason: {undeclared_err}"
        );

        let k0 = view::scoped_key(listings[0].id());
        let k1 = view::scoped_key(listings[1].id());
        let held_both = custody_ledger
            .view_now(move |v| {
                v.held_pin(&k0).is_some_and(|p| p.origin == "kalshi")
                    && v.held_pin(&k1).is_some_and(|p| p.origin == "kalshi")
            })
            .expect("custody held check");
        assert!(held_both, "both declared listings must be held in custody via PinSource::Local");

        // 3. Background `pins::Lane` with `LaneSource::Local` adopts the third listing with zero
        //    external catalog socket on disk.
        let (_poll, wake) = wire::poll::WakeablePoll::new().expect("poll");
        let mut lane = Lane::open(
            LaneSource::Local(catalog_ledger.clone()),
            Arc::clone(&writer),
            custody_ledger.clone(),
            stop.clone(),
            wake,
            4,
        )
        .expect("start local pin lane");
        let through3 = writer.next_seq().0;
        assert!(lane.request("kalshi", &listings[2], through3));
        let k2 = view::scoped_key(listings[2].id());
        let deadline = Instant::now() + Duration::from_secs(10);
        loop {
            lane.collect().expect("collect lane");
            let key = k2.clone();
            if custody_ledger
                .view_now(move |v| v.held_pin(&key).is_some_and(|p| p.origin == "kalshi"))
                .expect("custody lane check")
            {
                break;
            }
            assert!(Instant::now() < deadline, "local pin lane failed to adopt listing 3");
            thread::sleep(Duration::from_millis(5));
        }
        drop(lane);

        // 4. Exact joined-ring verification: `intake::bus::join::Follower` verifies every
        //    `Op::PinListing`'s `(catalog_cut, catalog_chain)` against the live `catalog` ring!
        let target = writer.next_seq().0;
        catalog_ledger.view_at(Seq(target), |_| ()).expect("catalog caught up");
        custody_ledger.view_at(Seq(target), |_| ()).expect("custody caught up");
        let mut joined = Follower::attach(&ring, Replica::new(writer.blob_store())).expect("open joined follower");
        let join_deadline = Instant::now() + Duration::from_secs(10);
        while joined.covered() < target {
            match joined.poll_through(target).expect("joined follower verifies exact catalog_chain") {
                Followed::Step(_) => {}
                Followed::Level => {
                    assert!(Instant::now() < join_deadline, "joined follower stalled before {target}");
                    thread::sleep(Duration::from_millis(5));
                }
                Followed::Gap { .. } => panic!("unexpected ring gap in local pin drill"),
            }
        }
        for listing in &listings {
            let k = view::scoped_key(listing.id());
            assert!(
                joined.view().held_pin(&k).is_some_and(|p| p.origin == "kalshi"),
                "joined follower must hold chain-verified pin for listing"
            );
        }

        stop.trigger("drill_done");
        writer.close("drill_done").expect("close");
        catalog_thread.join().expect("catalog joined");
        custody_thread.join().expect("custody joined");
        let _ = fs::remove_dir_all(&dir);
    }
}
