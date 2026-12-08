//! The desk follows its tape as the tape is written, and what it reaches is what reading the tape
//! whole reaches.

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::time::Duration;

use codec::rows_description::LoadedCatalog;
use codec::transport::{http1, BodyEnd, Endpoints};
use desk::Desk;
use exact::evidence::Descriptions;
use exact::instruct::{instruction_from, Standing};
use exact::num::Mag;
use exact::text::Text;
use exact::tree::Node;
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

/// This test's writer, on a boot of its host.
fn run_on(boot: &str) -> Run {
    Run {
        boot: boot.to_owned(),
        ..run()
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
const BALANCES: &str = "api.polymarket.us/v1/account/balances";

/// The catalog the desk reads, as committed: the publishers' schemas with the departures their
/// own captured messages prove. It describes what the desk sends on PMUS's balances as the
/// operation in PMUS's portfolio document states the request.
fn catalog() -> Vec<u8> {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../rows/compiled/full.json");
    fs::read(path).unwrap()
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

/// The desk's instruction to fetch at a cost of at most 0 USD, resting on the law of work that
/// costs nothing, to be committed by reading `last` of the test's clock on a boot of its host. A
/// name is the kernel's to make, so the desk states an instruction in the kernel's form, as the
/// tree it is; the kernel reads this one back with that deadline.
fn a_fetch(boot: &str, last: u64) -> Node {
    let number = |digits: &str| Node::Number {
        bytes: Text::from_bytes(digits.as_bytes()),
    };
    let text = |written: &str| Node::Text {
        bytes: Text::from_bytes(written.as_bytes()),
    };
    let array = |items: Vec<Node>| Node::Array { items };
    let tree = array(vec![
        array(vec![number("0")]),
        array(vec![
            number("4"),
            number("0"),
            array(vec![text("iso4217"), text("USD")]),
            array(vec![number("0"), number("1")]),
        ]),
        array(vec![number("0")]),
        array(vec![
            array(vec![text("host"), text(boot), text("a test's clock")]),
            number(&last.to_string()),
        ]),
    ]);
    assert!(instruction_from(&tree).is_some_and(|read| read.deadline.last == Mag::from_u64(last)));
    tree
}

/// A desk that reads a tape from its first record to where the tape stands now.
fn replayed(directory: &Path, catalog: &[u8]) -> Desk {
    let fold = Fold::of_catalog(catalog, view).unwrap();
    let mut desk = Desk::new(directory, fold, Latent::new(7));
    desk.catch_up().unwrap();
    desk
}

/// Two desks stand at one cut with one answer: the same cut of the view, the same count, and the
/// same learned state, which stands at the view's cut.
fn one_desk(live: &Desk, replay: &Desk) {
    assert!(live.view().next() == replay.view().next());
    assert_eq!(live.count(), replay.count());
    assert_eq!(live.stepped(), replay.stepped());
    assert!(live.state().cut() == Some(live.view().next()));
    assert!(replay.state().cut() == live.state().cut());
    assert_eq!(replay.state().universe(), live.state().universe());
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

/// The desk as a program counts a tape as the desk reads it: the same records, every one filed
/// once, and the learned state stepped as often, under the catalog the desk reads.
#[test]
fn the_program_counts_a_tape_as_the_desk_reads_it() {
    let directory = scratch("program");
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    for round in 0..2 {
        an_exchange(&receipt, &clock, round);
    }
    tape.close().unwrap();
    let read = replayed(&directory, &catalog());
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_desk"))
        .arg("count")
        .arg(&directory)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let printed = String::from_utf8(output.stdout).unwrap();
    let lines: Vec<&str> = printed.lines().collect();
    let count = read.count();
    let records = format!(
        "records: {}, filed once each: {}, marks: {}",
        count.records,
        count.filed(),
        count.marks
    );
    assert_eq!(lines.get(1).copied(), Some(records.as_str()), "{printed}");
    let last = format!(
        "taken already: {}, acts expired: {}, learned state stepped: {}",
        count.not_after,
        count.expired,
        read.stepped()
    );
    assert_eq!(lines.last().copied(), Some(last.as_str()), "{printed}");
    fs::remove_dir_all(&directory).unwrap();
}

/// The desk as a program follows a tape whose writer fills a segment and then waits before it
/// writes on: it stays with the tape for as long as the writer is live, and when the writer writes
/// on and stops, its last report is of the whole tape, closed where the writer closed it, counted
/// as the desk reading the tape whole counts it. (Kilo found the program stopping at a full
/// segment's end, which the reader called a closed tape.)
#[test]
fn the_program_follows_a_writer_that_waits_between_two_segments() {
    let directory = scratch("follow-full-segment");
    let clock = clock();
    // Every mark closes the segment it ends, and the writer's next record begins the next one.
    let full = Settings {
        segment_bytes: 1,
        ..settings()
    };
    let (tape, _) = receipt::open(&directory, &full, run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    an_exchange(&receipt, &clock, 0);
    receipt.sync().unwrap();
    let mut following = std::process::Command::new(env!("CARGO_BIN_EXE_desk"))
        .arg("follow")
        .arg(&directory)
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::inherit())
        .spawn()
        .unwrap();
    let stdout = following.stdout.take().unwrap();
    let (lines_out, lines_in) = std::sync::mpsc::channel();
    let reading = std::thread::spawn(move || {
        for line in std::io::BufRead::lines(std::io::BufReader::new(stdout)) {
            if lines_out.send(line.unwrap()).is_err() {
                return;
            }
        }
    });
    // The program has read to the full segment's end once it has printed its first report, whose
    // last line says what it took.
    let mut printed = Vec::new();
    loop {
        let line = lines_in
            .recv_timeout(Duration::from_secs(300))
            .expect("the program reports the tape it follows");
        let reported = line.split_once(": ").map(|(head, _)| head) == Some("taken already");
        printed.push(line);
        if reported {
            break;
        }
    }
    // The writer waits between two segments for five of the program's waits.
    std::thread::sleep(Duration::from_millis(1_000));
    assert!(
        following.try_wait().unwrap().is_none(),
        "the program stopped following while the tape's writer was live: {printed:#?}"
    );
    an_exchange(&receipt, &clock, 1);
    let closed = tape.close().unwrap();
    let status = following.wait().unwrap();
    reading.join().unwrap();
    printed.extend(lines_in.try_iter());
    assert!(status.success(), "{printed:#?}");
    let read = replayed(&directory, &catalog());
    let count = read.count();
    let lines: Vec<&str> = printed.iter().map(String::as_str).collect();
    let printed = printed.join("\n");
    let tape_closed = format!("tape: {} ({:?})", directory.display(), End::Closed(closed));
    let last_report = lines
        .iter()
        .rposition(|line| *line == tape_closed)
        .expect("the program's last report is of the tape, closed");
    let records = format!(
        "records: {}, filed once each: {}, marks: {}",
        count.records,
        count.filed(),
        count.marks
    );
    assert_eq!(
        lines.get(last_report + 1).copied(),
        Some(records.as_str()),
        "{printed}"
    );
    let last = format!(
        "taken already: {}, acts expired: {}, learned state stepped: {}",
        count.not_after,
        count.expired,
        read.stepped()
    );
    assert_eq!(lines.last().copied(), Some(last.as_str()), "{printed}");
    fs::remove_dir_all(&directory).unwrap();
}

/// Where only time moves the view, live and replay reach one cut with one answer. On the tape the
/// desk follows, one act's deadline is proved over by the tape's statement of a hold, a record
/// that is no frame, and another's by the beginning of a run on a later boot of the host. At each
/// of those cuts the desk that followed the tape as it was written and a desk reading it from its
/// first record stand at the same cut, with each act gone at the very record that proved its
/// deadline over, and the learned state at the view's cut.
#[test]
fn live_and_replay_reach_one_cut_where_only_time_moves_the_view() {
    let directory = scratch("clock-only");
    let catalog = catalog();
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let fold = Fold::of_catalog(&catalog, view).unwrap();
    let mut desk = Desk::new(&directory, fold, Latent::new(7));

    // A fetch due long after, and one due half a microsecond after its own record. The clock
    // moves a microsecond each time it is read, so the hold stated next proves the second over.
    let later = statement::bytes_of(&a_fetch("boot", 1_000_000_000_000));
    let later_id = statement::identity(&later);
    receipt.state(INSTRUCTS_ON, later, clock()).unwrap();
    let at = clock();
    let soon = statement::bytes_of(&a_fetch("boot", at.monotonic_ns + 500));
    let soon_id = statement::identity(&soon);
    receipt.state(INSTRUCTS_ON, soon, at).unwrap();
    let held = Held {
        from: Stamp {
            wall_ns: 1,
            monotonic_ns: 1,
        },
        to: Stamp {
            wall_ns: 2,
            monotonic_ns: 2,
        },
    };
    receipt.state(HELD, held.bytes(), clock()).unwrap();
    let synced = receipt.sync().unwrap();
    assert!(matches!(desk.catch_up().unwrap(), End::Open(Some(cut)) if cut.next == synced));
    assert!(*desk.view().next() == Mag::from_u64(synced.0));
    assert!(desk.view().act(&soon_id).is_none());
    let standing = |desk: &Desk| desk.view().act(&later_id).map(|act| act.standing());
    assert!(standing(&desk) == Some(Standing::Admitted));
    assert_eq!(desk.count().expired, 1);
    let replay = replayed(&directory, &catalog);
    one_desk(&desk, &replay);
    assert!(replay.view().act(&soon_id).is_none());
    assert!(standing(&replay) == Some(Standing::Admitted));

    // The run stops, and a run on a later boot of the host begins: its beginning ends the
    // earlier boot's clock, and the act still waiting on it expires there.
    tape.close().unwrap();
    let (tape, _) = receipt::open(
        &directory,
        &settings(),
        run_on("a later boot"),
        clock.clone(),
    )
    .unwrap();
    let synced = tape.receipt().sync().unwrap();
    assert!(matches!(desk.catch_up().unwrap(), End::Open(Some(cut)) if cut.next == synced));
    assert!(desk.view().act(&later_id).is_none());
    assert_eq!(desk.count().expired, 2);
    assert_eq!(desk.count().custody.began, 2);
    let replay = replayed(&directory, &catalog);
    one_desk(&desk, &replay);
    assert!(replay.view().act(&later_id).is_none());

    let closed = tape.close().unwrap();
    assert_eq!(desk.catch_up().unwrap(), End::Closed(closed));
    one_desk(&desk, &replayed(&directory, &catalog));
    fs::remove_dir_all(&directory).unwrap();
}
