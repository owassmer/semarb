//! Exercise the desk binary with archived exchange replies carried in the current tape grammar.

use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use codec::marker::Marker;
use codec::transport::{http1, BodyEnd};
use desk::settlement::{IssueFault, Prospective, Target};
use desk::{Desk, Reached};
use exact::{
    description::Code,
    num::{PosQ, Q},
    terms::FixedUnder,
    text::Text,
    view::View,
};
use intake::fold::Fold;
use latent::{Latent, Refused};
use serde_json::Value;
use tape::receipt::{self, Clock, Receipt, Settings};
use tape::record::{Digest, Frame, Run, Stamp, Why};

fn retained() -> &'static Path {
    Path::new(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../rows/evidence/captures"
    ))
}

fn new_tape(path: &Path) -> (receipt::Tape, Clock) {
    let reading = AtomicU64::new(0);
    let clock: Clock = Arc::new(move || {
        let tick = reading.fetch_add(1, Ordering::Relaxed);
        Stamp {
            wall_ns: 1_796_457_600_000_000_000 + tick * 1_000,
            monotonic_ns: tick * 1_000,
        }
    });
    let settings = Settings {
        level: 1,
        segment_bytes: 16 << 20,
        mark_every: Duration::from_secs(3600),
        hold_bytes: 32 << 20,
        feeds: 0,
    };
    let run = Run {
        process: u64::from(std::process::id()),
        monotonic_clock: "archive test clock".to_owned(),
        host: "archive test".to_owned(),
        boot: "archive test boot".to_owned(),
        binary: Digest::of(b"retained account envelopes"),
    };
    let (tape, _) = receipt::open(path, &settings, run, clock.clone()).unwrap();
    (tape, clock)
}

fn frame(kind: u8, bytes: impl Into<Vec<u8>>) -> Frame {
    Frame {
        kind,
        bytes: bytes.into(),
    }
}

fn replay_reply(
    receipt: &Receipt,
    clock: &Clock,
    archive: &Path,
    reply: &Value,
    origin: &str,
    host: &str,
    signed: bool,
) {
    let path = reply["path"].as_str().unwrap();
    let status = reply["http_status"].as_u64().unwrap();
    let bytes = fs::read(archive.join(reply["file"].as_str().unwrap())).unwrap();
    let length = u64::try_from(bytes.len()).unwrap();
    assert_eq!(reply["bytes"].as_u64(), Some(length));
    let stream = receipt
        .open(
            origin,
            &format!("{host}{path}"),
            http1::TRANSPORT,
            &format!("{host}:443"),
            clock(),
        )
        .unwrap();
    let query: Vec<String> = reply["params"]
        .as_object()
        .unwrap()
        .iter()
        .map(|(key, value)| {
            let encoded = match value {
                Value::String(text) => codec::percent_encode(text),
                Value::Number(number) => number.to_string(),
                Value::Null | Value::Bool(_) | Value::Array(_) | Value::Object(_) => {
                    panic!("an archive request parameter is text or a number: {key}")
                }
            };
            format!("{}={encoded}", codec::percent_encode(key))
        })
        .collect();
    let target = if query.is_empty() {
        path.to_owned()
    } else {
        format!("{path}?{}", query.join("&"))
    };
    // The manifests retain response bodies and request metadata but no signing key. Give the
    // offline envelope a test identity to exercise the production authentication boundary.
    let marker = if signed {
        let marker = Marker {
            scheme: "Archive-Test".to_owned(),
            version: origin.to_owned(),
            reusable: false,
            wire_len: 64,
            spki_sha256: Some(Digest::of(origin.as_bytes()).0),
        }
        .text();
        format!("X-Test-Signature: {marker}\r\n")
    } else {
        String::new()
    };
    let method = reply["method"].as_str().unwrap();
    stream
        .sent(
            frame(
                http1::REQUEST_PART,
                format!("{method} {target} HTTP/1.1\r\nHost: {host}\r\n{marker}\r\n"),
            ),
            clock(),
        )
        .unwrap();
    stream
        .sent(frame(http1::REQUEST_END, b""), clock())
        .unwrap();
    stream.received(frame(http1::RESPONSE_HEAD_PART, format!(
        "HTTP/1.1 {status} Recorded\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n",
        bytes.len()
    )), clock()).unwrap();
    stream
        .received(frame(http1::RESPONSE_HEAD_END, b""), clock())
        .unwrap();
    let end = BodyEnd::StatedLength(length).encode();
    stream
        .received(frame(http1::BODY_PART, bytes), clock())
        .unwrap();
    stream
        .received(frame(http1::BODY_END, end), clock())
        .unwrap();
    stream.end(Why::Origin, clock()).unwrap();
}

fn entries(archive: &Path) -> Vec<Value> {
    let manifest: Value =
        serde_json::from_slice(&fs::read(archive.join("manifest.json")).unwrap()).unwrap();
    manifest["entries"].as_array().unwrap().clone()
}

#[test]
fn the_later_mark_supplies_the_retained_exact_settlement_to_the_issued_read() {
    // The issuance and listing declaration are controlled. The later settlement page is the
    // retained venue reply, carried through the production window and its authority joins.
    let scratch = std::env::temp_dir().join(format!("semarb-issued-{}", std::process::id()));
    fs::create_dir(&scratch).unwrap();
    let directory = scratch.join("tape");
    let (tape, clock) = new_tape(&directory);
    let receipt = tape.receipt();
    let market: Value = serde_json::from_str(include_str!(
        "../../../rows/evidence/fixtures/kalshi/catalog/rest_market_binary_strike.json"
    ))
    .unwrap();
    let ticker = "KXETH15M-26DEC031515-15";
    let mut declared = market["payload"].clone();
    declared["markets"][0]["ticker"] = serde_json::json!(ticker);
    let body = serde_json::to_vec(&declared).unwrap();
    fs::write(scratch.join("market.json"), &body).unwrap();
    let reply = serde_json::json!({"path": "/trade-api/v2/markets", "file": "market.json",
        "http_status": 200, "method": "GET", "bytes": body.len(), "params": {"status": "open"}});
    replay_reply(
        &receipt,
        &clock,
        &scratch,
        &reply,
        "kalshi",
        "external-api.kalshi.com",
        false,
    );
    let issuance_mark = receipt.sync().unwrap();

    let catalog = include_bytes!("../../../rows/compiled/full.json");
    let fold = Fold::of_catalog(catalog, View::under).unwrap();
    let mut study = Prospective::new(Desk::new(&directory, fold, Latent::new(7)));
    let Reached::Mark { cut, .. } = study.next_mark().unwrap().reached else {
        panic!("the declaration is marked");
    };
    assert_eq!(cut.next, issuance_mark);
    let listing = study
        .desk()
        .view()
        .listings()
        .into_iter()
        .next()
        .expect("a listing")
        .agreement;
    assert_eq!(listing.id().code(), ticker.as_bytes());
    let text = |s: &str| Text::from_bytes(s.as_bytes());
    let target = || Target {
        listing: Code {
            registry: Text::from_bytes(listing.id().registry()),
            code: Text::from_bytes(listing.id().code()),
        },
        under: FixedUnder {
            source: text("kalshi market"),
            locator: text("settlement"),
        },
        asset: Code {
            registry: text("asset"),
            code: text("USD"),
        },
    };
    study.payout(target(), PosQ::one()).unwrap();
    assert!(study.fit(0.001).unwrap().is_none());

    let archive = retained().join("20261205T0700Z");
    let settlement = entries(&archive)
        .into_iter()
        .find(|entry| entry["path"] == "/trade-api/v2/portfolio/settlements")
        .unwrap();
    replay_reply(
        &receipt,
        &clock,
        &archive,
        &settlement,
        "kalshi",
        "external-api.kalshi.com",
        true,
    );
    let outcome_mark = receipt.sync().unwrap();
    let revised = study.next_mark().unwrap();
    assert_eq!(revised.changed, vec![0]);
    let resolved = study.issued()[0]
        .resolution
        .as_ref()
        .expect("the final recorded amount");
    assert!(resolved.amount == Q::one());
    let observed = resolved.observed;
    assert_eq!(observed.next, outcome_mark);
    assert!(matches!(
        study.payout(target(), PosQ::one()),
        Err(IssueFault::Fixed)
    ));
    let fit = study
        .fit(0.001)
        .unwrap()
        .expect("the issued read learns from the amount");
    assert_eq!(fit.through, observed);
    assert_eq!(fit.fit.lessons, 1);
    assert!(fit.fit.mean_log_loss.is_finite());
    assert_ne!(fit.fit.model.digest(), study.desk().latent().digest());
    let fold = Fold::of_catalog(catalog, View::under).unwrap();
    let mut earlier = Desk::new(&directory, fold, fit.fit.model);
    earlier.next_mark().unwrap();
    assert!(matches!(
        earlier.latent().payout(
            earlier.state(),
            earlier.view(),
            &study.issued()[0].forecast.reading.question
        ),
        Err(Refused::WeightsAhead { .. })
    ));
    tape.close().unwrap();
    fs::remove_dir_all(scratch).unwrap();
}

#[test]
fn the_normal_desk_reads_keeper_assertions_from_retained_order_histories() {
    let directory = std::env::temp_dir().join(format!("semarb-retained-{}", std::process::id()));
    let (tape, clock) = new_tape(&directory);
    let receipt = tape.receipt();
    let kalshi = retained().join("20261205T0700Z");
    for entry in entries(&kalshi) {
        if matches!(
            entry["path"].as_str(),
            Some(
                "/trade-api/v2/portfolio/orders"
                    | "/trade-api/v2/portfolio/fills"
                    | "/trade-api/v2/portfolio/settlements"
                    | "/trade-api/v2/portfolio/balance"
            )
        ) {
            replay_reply(
                &receipt,
                &clock,
                &kalshi,
                &entry,
                "kalshi",
                "external-api.kalshi.com",
                true,
            );
        }
    }
    let pmus = retained().join("20261205T073848Z");
    for entry in entries(&pmus) {
        if matches!(
            entry["path"].as_str(),
            Some("/v1/account/balances" | "/v1/portfolio/activities")
        ) {
            replay_reply(
                &receipt,
                &clock,
                &pmus,
                &entry,
                "polymarket-us",
                "api.polymarket.us",
                true,
            );
        }
    }
    tape.close().unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_desk"))
        .arg("count")
        .arg(&directory)
        .output()
        .unwrap();
    fs::remove_dir_all(&directory).unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report = String::from_utf8(output.stdout).unwrap();
    for (origin, channel, constitutive) in [
        (
            "kalshi",
            "external-api.kalshi.com/trade-api/v2/portfolio/fills:",
            "624",
        ),
        (
            "kalshi",
            "external-api.kalshi.com/trade-api/v2/portfolio/settlements:",
            "267",
        ),
        (
            "polymarket-us",
            "api.polymarket.us/v1/portfolio/activities:",
            "3934", // 2,676 cash postings and 1,258 fill charges.
        ),
    ] {
        assert!(
            report.lines().any(|line| {
                let mut fields = line.split_ascii_whitespace();
                fields.by_ref().take(3).eq(["Received", origin, channel])
                    && fields.by_ref().any(|field| field == "assertions")
                    && fields.take(2).eq([constitutive, "constitutive"])
            }),
            "{report}"
        );
    }
    println!("{report}");
}

#[test]
fn readiness_waits_for_a_marked_reply_that_establishes_a_fact() {
    let scratch = std::env::temp_dir().join(format!("semarb-ready-{}", std::process::id()));
    fs::create_dir(&scratch).unwrap();
    let directory = scratch.join("tape");
    let ready = scratch.join("ready");
    let (tape, clock) = new_tape(&directory);
    let receipt = tape.receipt();
    let pmus = retained().join("20261205T073848Z");
    let balance = entries(&pmus)
        .into_iter()
        .find(|entry| entry["path"].as_str() == Some("/v1/account/balances"))
        .unwrap();
    let mut desk = Command::new(env!("CARGO_BIN_EXE_desk"))
        .arg("record")
        .arg(&directory)
        .arg("--ready")
        .arg(&ready)
        .stdout(Stdio::null())
        .spawn()
        .unwrap();
    replay_reply(
        &receipt,
        &clock,
        &pmus,
        &balance,
        "polymarket-us",
        "api.polymarket.us",
        false,
    );
    receipt.sync().unwrap();
    replay_reply(
        &receipt,
        &clock,
        &pmus,
        &balance,
        "polymarket-us",
        "api.polymarket.us",
        true,
    );
    let last = receipt.next_seq().0;
    assert!(!ready.exists(), "the authenticated response awaits a mark");
    receipt.sync().unwrap();
    let until = Instant::now() + Duration::from_secs(10);
    while !ready.exists() && desk.try_wait().unwrap().is_none() && Instant::now() < until {
        thread::sleep(Duration::from_millis(10));
    }
    let observed = fs::read_to_string(ready);
    tape.close().unwrap();
    let until = Instant::now() + Duration::from_secs(10);
    let status = loop {
        if let Some(status) = desk.try_wait().unwrap() {
            break status;
        }
        if Instant::now() >= until {
            desk.kill().unwrap();
            break desk.wait().unwrap();
        }
        thread::sleep(Duration::from_millis(10));
    };
    fs::remove_dir_all(scratch).unwrap();
    assert_eq!(observed.unwrap().trim().parse::<u64>().unwrap(), last - 2);
    assert!(status.success(), "the desk exits after the tape is sealed");
}
