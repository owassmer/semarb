//! The desk follows its tape as the tape is written, and what it reaches is what reading the tape
//! whole reaches.

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::time::Duration;

use codec::rows_description::LoadedCatalog;
use codec::transport::{http1, BodyEnd, Endpoints};
use desk::Desk;
use exact::evidence::Descriptions;
use exact::tree::Node;
use exact::text::Text;
use exact::view::{writers, Desk as Channels, View};
use intake::count::Count;
use intake::door::{INSTRUCTS_ON, SENDS_ON};
use intake::fold::Fold;
use intake::statement;
use latent::Latent;
use tape::directory::End;
use tape::receipt::{self, Clock, Held, Receipt, Settings, HELD};
use tape::record::{Digest, Frame, Run, Stamp, Why};

/// A directory of this test's own, empty.
fn scratch(name: &str) -> PathBuf {
    let directory = std::env::temp_dir().join(format!("semarb-desk-{}-{name}", std::process::id()));
    if directory.try_exists().unwrap() {
        fs::remove_dir_all(&directory).unwrap();
    }
    directory
}

/// A clock that moves on by a microsecond each time it is read, on both of its readings.
fn clock() -> Clock {
    let ticks = Arc::new(AtomicU64::new(0));
    Arc::new(move || {
        let tick = ticks.fetch_add(1, Ordering::SeqCst);
        Stamp {
            wall_ns: 1_800_000_000_000_000_000 + tick * 1_000,
            monotonic_ns: 5_000_000 + tick * 1_000,
        }
    })
}

fn run() -> Run {
    Run {
        process: u64::from(std::process::id()),
        monotonic_clock: "a test's clock".to_owned(),
        host: "host".to_owned(),
        boot: "boot".to_owned(),
        binary: Digest::of(b"a test"),
    }
}

/// A writer that marks only when it is asked to sync, so what a reader is given is what the test
/// synced.
fn settings() -> Settings {
    Settings {
        level: 3,
        segment_bytes: 64 << 10,
        mark_every: Duration::from_secs(3_600),
        hold_bytes: 64 << 20,
        feeds: 0,
    }
}

const PMUS: &str = "polymarket-us";
const BALANCES: &str = "pmus/v1/account/balances";

/// The compiled catalog with what the desk sends on PMUS's balances described as what the origin
/// sends there is, spoken by the desk.
fn catalog() -> Vec<u8> {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../rows/compiled/pure.json");
    let mut catalog: serde_json::Value = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
    let channels = catalog["channels"].as_array_mut().unwrap();
    let received = channels
        .iter()
        .find(|channel| {
            channel["flow"]["kind"] == "received"
                && channel["flow"]["origin"] == PMUS
                && channel["flow"]["channel"] == BALANCES
        })
        .unwrap()
        .clone();
    let mut sent = received;
    sent["flow"]["kind"] = serde_json::Value::from("sent");
    sent["party"]["code"] = serde_json::Value::from("desk");
    channels.push(sent);
    serde_json::to_vec(&catalog).unwrap()
}

/// The view of the empty prefix of a desk whose channels are the door's, under a catalog's
/// descriptions, with no writer stated.
fn view(descriptions: Descriptions) -> View {
    let channels = Channels {
        instructs_on: Text::from_bytes(INSTRUCTS_ON.as_bytes()),
        sends_on: Text::from_bytes(SENDS_ON.as_bytes()),
    };
    View::of_desk(descriptions, writers(Vec::new()).unwrap(), channels).unwrap()
}

fn frame(kind: u8, bytes: &[u8]) -> Frame {
    Frame {
        kind,
        bytes: bytes.to_vec(),
    }
}

/// One exchange of the balances, from its stream's opening to its end, with a statement on each
/// of the desk's channels and a hold beside it.
fn an_exchange(receipt: &Receipt, clock: &Clock, round: u64) {
    let stream = receipt
        .open(
            PMUS,
            BALANCES,
            http1::TRANSPORT,
            "https://api.polymarket.us",
            clock(),
        )
        .unwrap();
    let addresses = Endpoints {
        local: "10.0.0.2:50000".to_owned(),
        peer: "104.18.0.1:443".to_owned(),
    };
    stream
        .received(frame(http1::ADDRESSES, &addresses.encode()), clock())
        .unwrap();
    let request = b"GET /v1/account/balances HTTP/1.1\r\nHost: api.polymarket.us\r\n\r\n";
    stream
        .sent(frame(http1::REQUEST_PART, request), clock())
        .unwrap();
    stream
        .sent(frame(http1::REQUEST_END, b""), clock())
        .unwrap();
    let body = format!("{{\"balances\":[{{\"currentBalance\":{round}}}]}}");
    let head = format!("HTTP/1.1 200 OK\r\nContent-Length: {}\r\n\r\n", body.len());
    stream
        .received(frame(http1::RESPONSE_HEAD_PART, head.as_bytes()), clock())
        .unwrap();
    stream
        .received(frame(http1::RESPONSE_HEAD_END, b""), clock())
        .unwrap();
    stream
        .received(frame(http1::BODY_PART, body.as_bytes()), clock())
        .unwrap();
    let length = u64::try_from(body.len()).unwrap();
    let end = BodyEnd::StatedLength(length).encode();
    stream
        .received(frame(http1::BODY_END, &end), clock())
        .unwrap();
    stream.end(Why::Origin, clock()).unwrap();
    let instruction = statement::bytes_of(&Node::Text {
        bytes: Text::from_bytes(format!("round {round}").as_bytes()),
    });
    receipt.state(INSTRUCTS_ON, instruction, clock()).unwrap();
    receipt.state(SENDS_ON, vec![6], clock()).unwrap();
    let held = Held {
        from: Stamp {
            wall_ns: 1,
            monotonic_ns: round,
        },
        to: Stamp {
            wall_ns: 2,
            monotonic_ns: round + 10,
        },
    };
    receipt.state(HELD, held.bytes(), clock()).unwrap();
}

/// Following a tape as it is written reaches what reading it whole reaches: the same count, with
/// every record filed once and the same way, and the learned state stepped once for every frame
/// the view applied, through the view's last record. A desk that reads the tape again from its
/// first record is the same desk to the bit. A record the desk dropped, or took twice, shows in
/// the count. (No row of the compiled catalog has outputs yet, so no frame moves a subject here,
/// and the universe each desk reaches is the zero it began at.)
#[test]
fn following_a_tape_as_it_is_written_reaches_what_reading_it_whole_reaches() {
    let directory = scratch("follow");
    let catalog = catalog();
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let fold = Fold::of_catalog(&catalog, view).unwrap();
    let mut desk = Desk::new(&directory, fold, Latent::new(7));
    // Nothing is marked yet, so the desk is given nothing.
    assert!(matches!(desk.catch_up().unwrap(), End::Open(_)));
    assert_eq!(desk.count().records, 0);
    for round in 0..4 {
        an_exchange(&receipt, &clock, round);
        // Synced: the desk takes everything handed over so far. On odd rounds the next
        // exchange is begun and not synced before the desk asks, and the desk takes only what a
        // mark covers.
        let synced = receipt.sync().unwrap();
        if round % 2 == 1 {
            an_exchange(&receipt, &clock, round + 100);
        }
        assert!(matches!(desk.catch_up().unwrap(), End::Open(Some(cut)) if cut.next == synced));
        assert_eq!(desk.count().records, synced.0);
    }
    let closed = tape.close().unwrap();
    assert_eq!(desk.catch_up().unwrap(), End::Closed(closed));

    let whole = Count::of(
        &directory,
        LoadedCatalog::from_json_bytes(&catalog).unwrap(),
        view(
            LoadedCatalog::from_json_bytes(&catalog)
                .unwrap()
                .into_descriptions(),
        ),
    )
    .unwrap();
    assert_eq!(*desk.count(), whole);
    assert_eq!(whole.records, closed.next.0);
    let applied: u64 = whole.flows.values().map(|of| of.frames).sum();
    assert_eq!(desk.stepped(), applied);
    assert!(desk.state().cut() == Some(desk.view().next()));

    let mut again = Desk::new(
        &directory,
        Fold::of_catalog(&catalog, view).unwrap(),
        Latent::new(7),
    );
    assert_eq!(again.catch_up().unwrap(), End::Closed(closed));
    assert_eq!(again.count(), desk.count());
    assert_eq!(again.stepped(), desk.stepped());
    assert!(again.state().cut() == desk.state().cut());
    assert_eq!(again.state().universe(), desk.state().universe());
    assert!(desk.state().universe().iter().all(|place| *place == 0));
    fs::remove_dir_all(&directory).unwrap();
}
