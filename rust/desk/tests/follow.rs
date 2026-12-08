//! The desk follows its tape as the tape is written, and what it reaches is what reading the tape
//! whole reaches.

use std::fs;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{self, Receiver};
use std::sync::Arc;
use std::thread;
use std::time::Duration;

use codec::rows_description::LoadedCatalog;
use codec::transport::{http1, BodyEnd, Endpoints};
use desk::Desk;
use exact::evidence::{BootClock, Descriptions};
use exact::instruct::{
    instruction_from, instruction_to, Claim, Deadline, Instruction, Intent, Standing,
};
use exact::num::Mag;
use exact::opt::Opt;
use exact::terms::Terms;
use exact::text::Text;
use exact::tree::{Member, Node};
use exact::view::{writers, Desk as Channels, View};
use intake::count::Count;
use intake::door::{INSTRUCTS_ON, SENDS_ON};
use intake::fold::Fold;
use intake::statement;
use latent::Latent;
use tape::directory::{End, Next, Reader};
use tape::receipt::{self, Clock, Held, Receipt, Settings, HELD};
use tape::record::{Cut, Digest, Frame, Run, Stamp, Why};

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

/// The row of what the desk sends on PMUS's balances: the request of its portfolio document's
/// `AccountService_GetAccountBalances`.
const BALANCES_REQUEST: &str = "pmus_portfolio_openapi.AccountService_GetAccountBalances.request";

/// The public identifier of the key the test's reads go under.
const KEY: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

/// The catalog the desk reads, as committed: the publishers' schemas with the departures their
/// own captured messages prove. It describes what the desk sends on PMUS's balances as the
/// operation in PMUS's portfolio document states the request, and states that read as the
/// compiler will state every operation (`with_the_balances_read`).
fn catalog() -> Vec<u8> {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../rows/compiled/full.json");
    with_the_balances_read(&fs::read(path).unwrap())
}

/// A catalog with PMUS's balances read stated as the compiler will state it, until it emits
/// them: the request row holds `record` as the place framing writes, which no act holds, and says
/// what its frames ask, the balances step of PMUS's request and reply, for the account the
/// signing key acts for; and the terms say that step only informs, and put PMUS's request protocol
/// under a schedule with no pay term on the step, so it costs nothing by closure. Each passage
/// cited is the operation's own document, standing in for the passages the compiler will cite.
fn with_the_balances_read(bytes: &[u8]) -> Vec<u8> {
    let mut catalog: serde_json::Value = serde_json::from_slice(bytes).unwrap();
    let protocol = serde_json::json!({"registry": "protocol", "code": "polymarket-us request"});
    let step = serde_json::json!({
        "registry": "polymarket-us request",
        "code": "AccountService_GetAccountBalances"
    });
    let passage = {
        let rows = catalog["rows"].as_array_mut().unwrap();
        let row = rows
            .iter_mut()
            .find(|row| row["rowId"]["code"] == BALANCES_REQUEST)
            .expect("the catalog describes what the desk sends on PMUS's balances");
        let members = row["group"]["shape"]["members"].as_array_mut().unwrap();
        let record = members
            .iter_mut()
            .find(|member| member["key"] == "record")
            .expect("a sent request holds the record of its first part");
        *record = serde_json::json!({
            "kind": "carries",
            "key": "record",
            "coordinate": {"kind": "record"}
        });
        row["request"] = serde_json::json!({
            "protocol": protocol,
            "step": step,
            "account": {"kind": "credential", "registry": "polymarket-us credential"},
            "listing": null,
            "interest": null,
            "side": null,
            "fields": []
        });
        let cited = &row["passages"][0];
        serde_json::json!({
            "source": cited["version"]["source"],
            "version": cited["version"]["digest"],
            "span": cited["span"]
        })
    };
    catalog["terms"] = serde_json::json!({
        "protocols": [{
            "protocol": protocol,
            "states": [{"code": "answered", "terminal": true}],
            "steps": [{
                "step": step,
                "from": null,
                "to": "answered",
                "effect": {"kind": "informs"},
                "passages": [passage]
            }],
            "passages": [passage]
        }],
        "schedules": [{"protocols": [protocol], "passages": [passage]}],
        "pay": []
    });
    serde_json::to_vec(&catalog).unwrap()
}

/// The view of the empty prefix of a desk whose channels are the door's, under a catalog's
/// descriptions and terms, with no writer stated.
fn view(descriptions: Descriptions, terms: Terms) -> View {
    let channels = Channels {
        instructs_on: Text::from_bytes(INSTRUCTS_ON.as_bytes()),
        sends_on: Text::from_bytes(SENDS_ON.as_bytes()),
    };
    View::of_desk(descriptions, writers(Vec::new()).unwrap(), terms, channels).unwrap()
}

/// The desk's instruction to read PMUS's balances under the test's key, resting on the law that a
/// step which only informs, and which the origin's terms charge nothing for, may be taken; to be
/// committed by reading `last` of the test's clock on a boot of its host. The desk states it as
/// the kernel writes an instruction, and the kernel reads it back as it was.
fn a_fetch(boot: &str, last: u64) -> Node {
    let text = |written: &str| Text::from_bytes(written.as_bytes());
    let token = |written: &str| Node::Text {
        bytes: text(written),
    };
    let member = |key: &str, value: Node| Member {
        key: text(key),
        value,
    };
    let frame = Node::Object {
        members: vec![
            member("method", token("GET")),
            member(
                "path",
                Node::Array {
                    items: vec![token("v1"), token("account"), token("balances")],
                },
            ),
            member(
                "query",
                Node::Object {
                    members: Vec::new(),
                },
            ),
        ],
    };
    let instruction = Instruction {
        follows: Opt::None,
        act: Intent {
            origin: text(PMUS),
            channel: text(BALANCES),
            credential: Opt::Some { value: text(KEY) },
            frame,
        },
        claim: Claim::Informs,
        deadline: Deadline {
            clock: BootClock {
                host: text("host"),
                boot: text(boot),
                clock: text("a test's clock"),
            },
            last: Mag::from_u64(last),
        },
    };
    let tree = instruction_to(&instruction);
    assert!(instruction_from(&tree).is_some_and(|read| read == instruction));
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

    let (descriptions, terms) = LoadedCatalog::from_json_bytes(&catalog)
        .unwrap()
        .into_descriptions_and_terms();
    let whole = Count::of(
        &directory,
        LoadedCatalog::from_json_bytes(&catalog).unwrap(),
        view(descriptions, terms),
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

/// The program's next report: its lines, from the tape's to the one that says what it took.
fn next_report(lines: &Receiver<String>) -> Vec<String> {
    let mut report = Vec::new();
    loop {
        let line = lines
            .recv_timeout(Duration::from_secs(300))
            .expect("the program reports the tape it follows");
        let last = line.split_once(": ").map(|(head, _)| head) == Some("taken already");
        report.push(line);
        if last {
            return report;
        }
    }
}

/// The program's first report of the tape standing so, passing over the reports before it.
fn report_where(lines: &Receiver<String>, directory: &Path, end: End) -> Vec<String> {
    let opening = format!("tape: {} ({end:?})", directory.display());
    loop {
        let report = next_report(lines);
        if report.first() == Some(&opening) {
            return report;
        }
    }
}

/// Where a reader of the tape is told the tape stands now.
fn stands(directory: &Path) -> End {
    let mut reader = Reader::open(directory);
    loop {
        match reader.next_item().unwrap() {
            Next::End(end) => return end,
            Next::Record(_) | Next::Marked { .. } => {}
        }
    }
}

/// The program is still following after five of its waits.
fn still_following(following: &mut Child, after: &str) {
    thread::sleep(Duration::from_millis(1_000));
    assert!(
        following.try_wait().unwrap().is_none(),
        "the program stopped following {after}"
    );
}

/// The desk as a program follows a tape however its writers come and go, and never stops on its
/// own: it follows a directory no writer has taken yet, a writer that fills a segment and waits
/// before it writes on, that writer's stop, and the next writer, which takes the tape up after it,
/// reporting each time the tape has grown or where it stands has changed. Its report of the tape
/// where the second writer stopped is the tape as the desk reading it whole counts it. (Kilo found
/// the program stopping at a full segment's end, and at a tape whose writer had taken it and not
/// yet written its beginning: where the tape stood was taken for the end of the tape.)
#[test]
fn the_program_follows_a_tape_however_its_writers_come_and_go() {
    let directory = scratch("follow-writers");
    fs::create_dir_all(&directory).unwrap();
    let clock = clock();
    let mut following = Command::new(env!("CARGO_BIN_EXE_desk"))
        .arg("follow")
        .arg(&directory)
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .unwrap();
    let stdout = following.stdout.take().unwrap();
    let (lines_out, lines) = mpsc::channel();
    let reading = thread::spawn(move || {
        for line in BufReader::new(stdout).lines() {
            if lines_out.send(line.unwrap()).is_err() {
                return;
            }
        }
    });
    // No writer has taken the directory: nothing is on the tape, and nothing says it is finished.
    report_where(&lines, &directory, End::Closed(Cut::empty()));
    still_following(&mut following, "at a directory no writer has taken");
    // A writer takes it, fills a segment (every mark closes the segment it ends) and waits.
    let full = Settings {
        segment_bytes: 1,
        ..settings()
    };
    let (tape, _) = receipt::open(&directory, &full, run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    an_exchange(&receipt, &clock, 0);
    receipt.sync().unwrap();
    let sealed = stands(&directory);
    assert!(matches!(sealed, End::Open(Some(_))), "{sealed:?}");
    report_where(&lines, &directory, sealed);
    still_following(&mut following, "at a full segment's end, its writer live");
    // The writer writes on and stops.
    an_exchange(&receipt, &clock, 1);
    let first = tape.close().unwrap();
    report_where(&lines, &directory, End::Closed(first));
    still_following(&mut following, "at its writer's stop");
    // The next writer takes the tape up, writes and stops.
    let (tape, _) = receipt::open(&directory, &full, run(), clock.clone()).unwrap();
    an_exchange(&tape.receipt(), &clock, 2);
    let second = tape.close().unwrap();
    let report = report_where(&lines, &directory, End::Closed(second));
    following.kill().unwrap();
    following.wait().unwrap();
    reading.join().unwrap();
    let read = replayed(&directory, &catalog());
    let count = read.count();
    let records = format!(
        "records: {}, filed once each: {}, marks: {}",
        count.records,
        count.filed(),
        count.marks
    );
    assert_eq!(report.get(1), Some(&records), "{report:#?}");
    let took = format!(
        "taken already: {}, acts expired: {}, learned state stepped: {}",
        count.not_after,
        count.expired,
        read.stepped()
    );
    assert_eq!(report.last(), Some(&took), "{report:#?}");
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
