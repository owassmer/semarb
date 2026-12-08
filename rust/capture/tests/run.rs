//! A run of the custodian: the tape before it read through the reader, its own records taken from
//! its feed the moment they are handed over, the desk's statements taken as submissions, and a
//! watch that ends the run where its fold stops taking records that wait.

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc;
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use capture::Custodian;
use exact::evidence::BootClock;
use exact::instruct::{
    instruction_from, instruction_to, Claim, Deadline, Instruction, Intent, Standing,
};
use exact::num::Mag;
use exact::opt::Opt;
use exact::text::Text;
use exact::tree::{Member, Node};
use exact::view::{Gave, Judged, View};
use intake::door::INSTRUCTS_ON;
use intake::fold::{Fold, Took};
use intake::statement;
use tape::directory::{Delivery, Reader};
use tape::receipt::{self, Clock, Held, Settings, HELD};
use tape::record::{Digest, Run, Stamp};
use tape::submission::Submitter;

/// A directory of this test's own, empty.
fn scratch(name: &str) -> PathBuf {
    let directory =
        std::env::temp_dir().join(format!("semarb-capture-{}-{name}", std::process::id()));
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

/// A run of this test, on the clock it names.
fn run() -> Run {
    Run {
        process: u64::from(std::process::id()),
        monotonic_clock: "a test's clock".to_owned(),
        host: "host".to_owned(),
        boot: "boot".to_owned(),
        binary: Digest::of(b"a test"),
    }
}

fn settings() -> Settings {
    Settings {
        level: 3,
        segment_bytes: 256 << 10,
        mark_every: Duration::from_millis(20),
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

/// The catalog the desk and the custodian read, as committed, with PMUS's balances read stated as
/// the compiler will state every operation (`with_the_balances_read`).
fn catalog() -> Vec<u8> {
    let committed = fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../rows/compiled/full.json"
    ))
    .unwrap();
    with_the_balances_read(&committed)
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

/// The desk's instruction to read PMUS's balances under the test's key, resting on the law that a
/// step which only informs, and which the origin's terms charge nothing for, may be taken; to be
/// committed by reading `last` of this test's clock, as the bytes the desk states. The kernel
/// reads it back as it was.
fn a_fetch(last: u64) -> Vec<u8> {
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
                boot: text("boot"),
                clock: text("a test's clock"),
            },
            last: Mag::from_u64(last),
        },
    };
    let tree = instruction_to(&instruction);
    assert!(instruction_from(&tree).is_some_and(|read| read == instruction));
    statement::bytes_of(&tree)
}

/// A hold of the tape's own, between two readings of a clock.
fn a_hold(clock: &Clock) -> Vec<u8> {
    Held {
        from: clock(),
        to: clock(),
    }
    .bytes()
}

/// Whether a view holds an act of the desk's, by its instruction's bytes, as admitted.
fn admitted(view: &View, instruction: &[u8]) -> bool {
    matches!(
        view.act(&statement::identity(instruction))
            .map(|act| act.standing()),
        Some(Standing::Admitted)
    )
}

/// Whether a record came to an instruction of the desk's, admitted.
fn an_admission(took: &Took) -> bool {
    matches!(
        took,
        Took::Gave {
            gave: Gave::Instructed {
                judged: Judged::Admitted,
                ..
            },
            ..
        }
    )
}

/// Every record a reader of the tape is given now, folded from the first.
fn read_whole(directory: &Path, catalog: &[u8]) -> Fold {
    let mut fold = Fold::of_catalog(catalog, capture::view).unwrap();
    let mut reader = Reader::open(directory);
    loop {
        match reader.next_delivered().unwrap() {
            Delivery::Record(delivered) => {
                fold.take(&delivered).unwrap();
            }
            Delivery::Marked { .. } => {}
            Delivery::End(_) => return fold,
        }
    }
}

/// A run of the custodian takes up a tape a run before it wrote: it reads that run's records
/// through the reader, so it stands at its own beginning with the earlier run's instruction
/// admitted; it takes its own records from its feed as they are handed over; and a reader of the
/// whole tape, once the run has stopped, stands where the run stood with the same acts admitted.
#[test]
fn a_run_reads_the_tape_before_it_through_the_reader_and_its_own_records_from_its_feed() {
    let directory = scratch("prefix");
    let catalog = catalog();
    let clock = clock();
    // A run before the custodian's: an instruction of the desk's and a hold.
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let first = a_fetch(1_000_000_000);
    tape.receipt()
        .state(INSTRUCTS_ON, first.clone(), clock())
        .unwrap();
    tape.receipt().state(HELD, a_hold(&clock), clock()).unwrap();
    tape.close().unwrap();

    let mut custodian =
        Custodian::open(&directory, &settings(), run(), clock.clone(), &catalog).unwrap();
    let beginning = custodian.receipt().run().0 .0;
    assert!(*custodian.view().next() == Mag::from_u64(beginning));
    assert!(admitted(custodian.view(), &first));
    // Its own records, from its feed: its beginning, and the desk's next instruction, admitted.
    let second = a_fetch(2_000_000_000);
    custodian
        .receipt()
        .state(INSTRUCTS_ON, second.clone(), clock())
        .unwrap();
    let mut taken = Vec::new();
    while let Some(next) = custodian.take_waiting() {
        taken.push(next.unwrap());
    }
    assert_eq!(taken.len(), 2);
    assert!(an_admission(&taken[1].1));
    assert!(*custodian.view().next() == Mag::from_u64(beginning + 2));
    let closed = custodian.close().unwrap();

    // A reader of the whole tape: one record on, the run's stop, with the same acts admitted.
    let whole = read_whole(&directory, &catalog);
    assert_eq!(closed.next.0, beginning + 3);
    assert!(*whole.view().next() == Mag::from_u64(closed.next.0));
    assert!(admitted(whole.view(), &first));
    assert!(admitted(whole.view(), &second));
    fs::remove_dir_all(&directory).unwrap();
}

/// A statement the desk submits on its channel is the run's own record, and the run's fold takes
/// it from the feed the moment it is handed over: the instruction is admitted while no mark
/// covers it, so no reader of the tape has been given anything yet.
#[test]
fn a_statement_the_desk_submits_reaches_the_run_s_fold_before_any_mark_covers_it() {
    let directory = scratch("submitted");
    let slow = Settings {
        mark_every: Duration::from_secs(3_600),
        ..settings()
    };
    let mut custodian = Custodian::open(&directory, &slow, run(), clock(), &catalog()).unwrap();
    let instruction = a_fetch(1_000_000_000);
    let mut desk = Submitter::connect(&directory).unwrap();
    let place = desk.submit(INSTRUCTS_ON, &instruction).unwrap();
    let took = loop {
        let (delivered, took) = custodian.take_next().unwrap().unwrap();
        if delivered.record.seq == place {
            break took;
        }
    };
    assert!(an_admission(&took));
    assert!(admitted(custodian.view(), &instruction));
    assert!(matches!(
        Reader::open(&directory).next_delivered().unwrap(),
        Delivery::End(_)
    ));
    custodian.close().unwrap();
    fs::remove_dir_all(&directory).unwrap();
}

/// A watch on the run's fold is quiet while the fold takes what the run hands over, and ends the
/// run once a record has waited the bound with the fold taking nothing.
#[test]
fn a_watch_ends_a_run_whose_fold_stops_taking_records_that_wait() {
    let directory = scratch("watch");
    let clock = clock();
    let mut custodian =
        Custodian::open(&directory, &settings(), run(), clock.clone(), &catalog()).unwrap();
    while let Some(next) = custodian.take_waiting() {
        next.unwrap();
    }
    let (ended, ends) = mpsc::channel();
    let bound = Duration::from_millis(200);
    let watchdog = custodian.watch(bound, move || ended.send(Instant::now()).unwrap());
    let receipt = custodian.receipt();
    // A fold that keeps up: for a second, records are handed over and taken.
    for _ in 0..20 {
        receipt.state(HELD, a_hold(&clock), clock()).unwrap();
        while let Some(next) = custodian.take_waiting() {
            next.unwrap();
        }
        thread::sleep(Duration::from_millis(50));
    }
    assert!(
        ends.try_recv().is_err(),
        "the watch ended a run whose fold kept up"
    );
    // A fold that stops taking: a record waits, and the run is ended once the bound has passed.
    let stalled = Instant::now();
    receipt.state(HELD, a_hold(&clock), clock()).unwrap();
    let ended_at = ends
        .recv_timeout(Duration::from_secs(10))
        .expect("the watch ends a run whose fold stalls");
    assert!(ended_at.duration_since(stalled) >= bound);
    drop(watchdog);
    while let Some(next) = custodian.take_waiting() {
        next.unwrap();
    }
    custodian.close().unwrap();
    fs::remove_dir_all(&directory).unwrap();
}
