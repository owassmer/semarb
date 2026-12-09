//! What the custodian's live run carries of the desk's recording set, read from the run's own
//! records as the desk reads them: owed until an instruction of it is admitted; carried while it
//! awaits its tie and its use; an exchange carried for the rest of the run once its write went
//! whole; a subscription carried while the stream it went on is open, and owed again once that
//! stream ends, after a wait that doubles with each lapse in a row.

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

use codec::transport::{http1, ws};
use desk::carried::{Carried, Wanted};
use exact::evidence::{BootClock, Descriptions};
use exact::instruct::{
    custody_to, instruction_to, Attempt, Claim, Custody, Deadline, Instruction, Intent, Returned,
    Why as Withheld, Withhold,
};
use exact::num::Mag;
use exact::opt::Opt;
use exact::terms::Terms;
use exact::text::Text;
use exact::view::{Desk as Channels, View, Writers};
use intake::door::{INSTRUCTS_ON, SENDS_ON};
use intake::fold::Fold;
use intake::recording::{self, Act, Opens};
use intake::{sink, statement};
use tape::directory::{Delivery, Reader};
use tape::receipt::{self, Clock, Receipt, Settings};
use tape::record::{Digest, Run, Stamp, StreamId, Why};

/// A directory of this test's own, empty.
fn scratch(name: &str) -> PathBuf {
    let directory =
        std::env::temp_dir().join(format!("semarb-carried-{}-{name}", std::process::id()));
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

fn settings() -> Settings {
    Settings {
        level: 3,
        segment_bytes: 64 << 10,
        mark_every: Duration::from_secs(3_600),
        hold_bytes: 64 << 20,
        feeds: 0,
    }
}

fn catalog() -> Vec<u8> {
    fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../rows/compiled/full.json"
    ))
    .unwrap()
}

fn view(descriptions: Descriptions, writers: Writers, terms: Terms) -> View {
    let channels = Channels {
        instructs_on: Text::from_bytes(INSTRUCTS_ON.as_bytes()),
        sends_on: Text::from_bytes(SENDS_ON.as_bytes()),
    };
    View::of_desk(descriptions, writers, terms, channels).unwrap()
}

const KALSHI: &str = "kalshi";

/// The public identifier of the key the test's acts go under.
const KEY: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

fn wanted(act: &Act) -> Wanted {
    Wanted {
        origin: KALSHI.to_owned(),
        credential: Some(KEY.to_owned()),
        act: act.clone(),
    }
}

/// The desk's instruction of an act of the set under the test's key, to be committed by reading
/// `last` of the test's clock. Distinct deadlines make distinct instructions of one act.
fn instruction(act: &Act, last: u64) -> Vec<u8> {
    let text = |written: &str| Text::from_bytes(written.as_bytes());
    let instruction = Instruction {
        follows: Opt::None,
        act: Intent {
            origin: text(KALSHI),
            channel: text(&act.channel),
            credential: Opt::Some { value: text(KEY) },
            frame: act.frame.clone(),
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
    statement::bytes_of(&instruction_to(&instruction))
}

/// A reading of the test's clock far ahead.
const LAST: u64 = 1_000_000_000_000;

/// The custodian's statement that it used an act's right by entering its write on a stream, which
/// returned whole.
fn attempted(receipt: &Receipt, clock: &Clock, instruction: &[u8], stream: StreamId) {
    let before = clock().monotonic_ns;
    let after = clock().monotonic_ns;
    let attempt = Custody::Attempt {
        attempt: Attempt {
            instruction: statement::identity(instruction),
            stream: Mag::from_u64(stream.0 .0),
            before: Mag::from_u64(before),
            returned: Returned::Whole {
                after: Mag::from_u64(after),
            },
        },
    };
    receipt
        .state(
            SENDS_ON,
            statement::bytes_of(&custody_to(&attempt)),
            clock(),
        )
        .unwrap();
}

/// The custodian's statement that it used an act's right without a write.
fn withheld(receipt: &Receipt, clock: &Clock, instruction: &[u8]) {
    let withhold = Custody::Withhold {
        withhold: Withhold {
            instruction: statement::identity(instruction),
            why: Withheld::Unready {
                reason: Text::from_bytes(b"the connection was not made"),
            },
        },
    };
    receipt
        .state(
            SENDS_ON,
            statement::bytes_of(&custody_to(&withhold)),
            clock(),
        )
        .unwrap();
}

/// The desk's reading of the tape: every record written since it last read, through its fold, into
/// what the run carries, at the instant `now`.
struct Reading {
    reader: Reader,
    fold: Fold,
}

impl Reading {
    fn of(directory: &Path, catalog: &[u8]) -> Reading {
        Reading {
            reader: Reader::open(directory),
            fold: Fold::of_catalog(catalog, view).unwrap(),
        }
    }

    fn read_on(&mut self, receipt: &Receipt, carried: &mut Carried, now: Instant) {
        receipt.sync().unwrap();
        loop {
            match self.reader.next_delivered().unwrap() {
                Delivery::Record(delivered) => {
                    let took = self.fold.take(&delivered).unwrap();
                    carried.took(&delivered.record.what, &took, self.fold.view(), now);
                }
                Delivery::Marked { .. } => {}
                Delivery::End(_) => return,
            }
        }
    }
}

/// Of Kalshi's recording set under its key, a subscription (a channel of its socket) and an
/// exchange (a read of its HTTP API) are each owed until the desk instructs them, and carried from
/// then: while each awaits its tie and its use, then the exchange for good once its write went
/// whole, and the subscription while its socket's stream is open. The stream ends, and the
/// subscription is owed again, at once since it was open for no time worth counting as carried:
/// after a second, its first lapse. Instructed again and withheld, it lapses again and waits two
/// seconds. The exchange is never owed again.
#[test]
fn a_run_carries_an_exchange_once_asked_and_a_subscription_while_its_stream_is_open() {
    let directory = scratch("carried");
    let catalog = catalog();
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let set = recording::of(&catalog, KALSHI, true).unwrap();
    let subscription = set
        .acts
        .iter()
        .find(|act| act.opens == Opens::Subscription)
        .expect("Kalshi's set under its key holds a subscription")
        .clone();
    // An exchange over HTTP: one on a channel the catalog serves by HTTP/1.1. (A command on the
    // socket that lists its subscriptions is an exchange too, on the socket's stream.)
    let json: serde_json::Value = serde_json::from_slice(&catalog).unwrap();
    let over_http: Vec<String> = json["channels"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|channel| {
            channel["flow"]["kind"] == "sent"
                && channel["servers"][0]["transport"] == http1::TRANSPORT
        })
        .map(|channel| channel["flow"]["channel"].as_str().unwrap().to_owned())
        .collect();
    let exchange = set
        .acts
        .iter()
        .find(|act| act.opens == Opens::Exchange && over_http.contains(&act.channel))
        .expect("Kalshi's set under its key holds an exchange over HTTP")
        .clone();
    let mut carried = Carried::default();
    carried.want(vec![wanted(&subscription), wanted(&exchange)]);
    let start = Instant::now();
    assert_eq!(
        carried.owed(start).len(),
        2,
        "nothing instructed is carried"
    );

    let mut reading = Reading::of(&directory, &catalog);
    receipt
        .state(SENDS_ON, sink::holding(KALSHI, Some(KEY)), clock())
        .unwrap();
    let subscribe = instruction(&subscription, LAST);
    let read = instruction(&exchange, LAST);
    for (bytes, act) in [(&subscribe, &subscription), (&read, &exchange)] {
        receipt.state(INSTRUCTS_ON, bytes.clone(), clock()).unwrap();
        carried.instructed(statement::identity(bytes), &wanted(act));
    }
    assert!(
        carried.owed(start).is_empty(),
        "an act instructed is carried"
    );
    reading.read_on(&receipt, &mut carried, start);
    assert!(carried.owed(start).is_empty(), "an act admitted is carried");

    for bytes in [&subscribe, &read] {
        receipt
            .state(
                SENDS_ON,
                sink::tie(statement::identity(bytes), Opt::None),
                clock(),
            )
            .unwrap();
    }
    let socket = receipt
        .open(
            KALSHI,
            &subscription.channel,
            ws::TRANSPORT,
            "a socket",
            clock(),
        )
        .unwrap();
    let connection = receipt
        .open(
            KALSHI,
            &exchange.channel,
            http1::TRANSPORT,
            "a connection",
            clock(),
        )
        .unwrap();
    attempted(&receipt, &clock, &subscribe, socket.name());
    attempted(&receipt, &clock, &read, connection.name());
    reading.read_on(&receipt, &mut carried, start);
    assert!(carried.owed(start).is_empty(), "both writes went whole");

    // The socket's stream ends: the subscription is owed again after its first lapse's wait.
    socket.end(Why::Origin, clock()).unwrap();
    reading.read_on(&receipt, &mut carried, start);
    assert!(
        carried.owed(start).is_empty(),
        "a lapse waits before it is owed"
    );
    let owed = carried.owed(start + Duration::from_secs(1));
    assert_eq!(owed.len(), 1);
    assert!(owed[0].act == subscription, "only the subscription is owed");

    // Instructed again and withheld, it lapses a second time in a row: twice the wait.
    let again = start + Duration::from_secs(1);
    let resubscribe = instruction(&subscription, LAST + 1);
    receipt
        .state(INSTRUCTS_ON, resubscribe.clone(), clock())
        .unwrap();
    carried.instructed(statement::identity(&resubscribe), &wanted(&subscription));
    receipt
        .state(
            SENDS_ON,
            sink::tie(statement::identity(&resubscribe), Opt::None),
            clock(),
        )
        .unwrap();
    withheld(&receipt, &clock, &resubscribe);
    reading.read_on(&receipt, &mut carried, again);
    assert!(carried.owed(again + Duration::from_secs(1)).is_empty());
    let owed = carried.owed(again + Duration::from_secs(2));
    assert_eq!(owed.len(), 1);
    assert!(owed[0].act == subscription);

    connection.end(Why::Desk, clock()).unwrap();
    tape.close().unwrap();
    fs::remove_dir_all(&directory).unwrap();
}
