//! Receipt: many threads handing records over, consumers fed, a sync, a hold, and a writer
//! killed in the middle of its work.

use std::fs;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use tape::directory::{End, Next, Reader};
use tape::receipt::{self, Clock, Settings, Shut, HELD};
use tape::record::{Digest, Frame, Identity, Record, Run, RunId, Seq, Stamp, What, Why};

/// A directory of this test's own, empty.
fn scratch(name: &str) -> PathBuf {
    let directory =
        std::env::temp_dir().join(format!("semarb-receipt-{}-{name}", std::process::id()));
    if directory.exists() {
        fs::remove_dir_all(&directory).unwrap();
    }
    directory
}

fn clock() -> Clock {
    let began = Instant::now();
    Arc::new(move || Stamp {
        wall_ns: u64::try_from(
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos(),
        )
        .unwrap(),
        monotonic_ns: u64::try_from(began.elapsed().as_nanos()).unwrap(),
    })
}

fn run() -> Run {
    Run {
        process: u64::from(std::process::id()),
        monotonic_clock: "nanoseconds since the test began".to_owned(),
        identity: Identity::AtReceipt {
            host: "host".to_owned(),
            boot: "boot".to_owned(),
            binary: Digest::of(b"a test"),
        },
    }
}

fn text(words: String) -> Frame {
    Frame {
        kind: 1,
        bytes: words.into_bytes(),
    }
}

fn settings(feeds: usize) -> Settings {
    Settings {
        level: 3,
        segment_bytes: 256 << 10,
        mark_every: Duration::from_millis(20),
        hold_bytes: 64 << 20,
        feeds,
    }
}

/// Everything a reader of the directory is given, and where the tape stops.
fn read(directory: &Path) -> (Vec<Record>, End) {
    let mut reader = Reader::open(directory);
    let mut records = Vec::new();
    loop {
        match reader.next_item().unwrap() {
            Next::Record(record) => records.push(record),
            Next::Marked { .. } => {}
            Next::End(end) => return (records, end),
        }
    }
}

#[test]
fn every_consumer_is_fed_the_tape_and_each_thread_s_order_is_kept() {
    let directory = scratch("fed");
    let clock = clock();
    let (tape, feeds) = receipt::open(&directory, &settings(2), run(), clock.clone()).unwrap();
    let consumers: Vec<_> = feeds
        .into_iter()
        .map(|feed| thread::spawn(move || feed.map(|record| (*record).clone()).collect::<Vec<_>>()))
        .collect();
    let producers: Vec<_> = (0..6u64)
        .map(|thread_number| {
            let receipt = tape.receipt();
            let clock = clock.clone();
            thread::spawn(move || {
                let origin = format!("origin-{thread_number}");
                let stream = receipt
                    .open(
                        &origin,
                        "ws",
                        "a test's transport",
                        "wss://example",
                        clock(),
                    )
                    .unwrap();
                for n in 0..2_000u64 {
                    let frame = text(format!("{thread_number}:{n}"));
                    if n % 97 == 0 {
                        stream.sent(frame, clock()).unwrap();
                    } else {
                        stream.received(frame, clock()).unwrap();
                    }
                }
                stream.end(Why::Desk, clock()).unwrap();
            })
        })
        .collect();
    for producer in producers {
        producer.join().unwrap();
    }
    let closed = tape.close().unwrap();
    let fed: Vec<Vec<Record>> = consumers
        .into_iter()
        .map(|consumer| consumer.join().unwrap())
        .collect();

    let (records, end) = read(&directory);
    assert_eq!(end, End::Closed(closed));
    // The writer's beginning, for each of six threads an opening, 2,000 frames and an end, and
    // the writer's word that it stopped.
    assert_eq!(records.len(), 1 + 6 * 2_002 + 1);
    assert!(matches!(records[0].what, What::Began(_)));
    let me = RunId(Seq(0));
    assert_eq!(
        records.last().map(|record| &record.what),
        Some(&What::Stopped { run: me, by: me })
    );
    for (place, record) in records.iter().enumerate() {
        assert_eq!(record.seq, Seq(u64::try_from(place).unwrap()));
    }
    assert_eq!(fed[0], records);
    assert_eq!(fed[1], records);
    // Each thread's frames are on the tape in the order the thread handed them over.
    let mut last = [None::<u64>; 6];
    for record in &records {
        let (What::Received { frame, .. } | What::Sent { frame, .. }) = &record.what else {
            continue;
        };
        let text = std::str::from_utf8(&frame.bytes).unwrap();
        let (thread_number, n) = text.split_once(':').unwrap();
        let slot = &mut last[thread_number.parse::<usize>().unwrap()];
        let n: u64 = n.parse().unwrap();
        assert!(
            slot.is_none_or(|before| before + 1 == n),
            "{text} after {slot:?}"
        );
        *slot = Some(n);
    }
    assert_eq!(last, [Some(1_999); 6]);
    fs::remove_dir_all(&directory).unwrap();
}

#[test]
fn a_sync_returns_when_what_was_handed_over_is_on_the_tape() {
    let directory = scratch("sync");
    let clock = clock();
    // Left to itself this writer would mark an hour from now.
    let slow = Settings {
        mark_every: Duration::from_secs(3_600),
        ..settings(0)
    };
    let (tape, _) = receipt::open(&directory, &slow, run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    for n in 0..50u64 {
        receipt
            .state("clock", n.to_le_bytes().to_vec(), clock())
            .unwrap();
    }
    thread::sleep(Duration::from_millis(50));
    // Nothing is marked, so a reader is given nothing.
    assert_eq!(read(&directory).0.len(), 0);
    let synced = receipt.sync().unwrap();
    assert_eq!(synced, Seq(51));
    let (records, end) = read(&directory);
    assert_eq!(records.len(), 51);
    assert!(matches!(end, End::Open(Some(cut)) if cut.next == Seq(51)));
    // Closing appends the writer's word that it stopped.
    let closed = tape.close().unwrap();
    assert_eq!(closed.next, Seq(52));
    // A closed tape takes nothing more, and says so.
    assert!(matches!(
        receipt.state("clock", Vec::new(), clock()),
        Err(Shut { .. })
    ));
    assert!(receipt.sync().is_err());
    fs::remove_dir_all(&directory).unwrap();
}

#[test]
fn a_hand_over_that_waits_says_for_how_long() {
    let directory = scratch("hold");
    let clock = clock();
    // Room for a few frames beyond what a consumer has taken.
    let tight = Settings {
        hold_bytes: 20_000,
        ..settings(1)
    };
    let (tape, mut feeds) = receipt::open(&directory, &tight, run(), clock.clone()).unwrap();
    let feed = feeds.pop().unwrap();
    // A consumer that takes nothing for a quarter of a second.
    let consumer = thread::spawn(move || {
        thread::sleep(Duration::from_millis(250));
        feed.count()
    });
    let receipt = tape.receipt();
    let began = Instant::now();
    for _ in 0..40 {
        receipt.state("load", vec![7; 4_000], clock()).unwrap();
    }
    assert!(
        began.elapsed() >= Duration::from_millis(200),
        "40 frames of 4 kB went past a bound of 20 kB in {:?}",
        began.elapsed()
    );
    tape.close().unwrap();
    let (records, _) = read(&directory);
    assert_eq!(consumer.join().unwrap(), records.len());
    let holds: Vec<&Record> = records
        .iter()
        .filter(|record| matches!(&record.what, What::Stated { channel, .. } if channel == HELD))
        .collect();
    assert!(!holds.is_empty());
    // Every frame handed over is there, with the holds among them, between the writer's
    // beginning and its stop.
    assert_eq!(records.len(), 1 + 40 + holds.len() + 1);
    let mut waited = 0;
    for hold in holds {
        let What::Stated { bytes, .. } = &hold.what else {
            unreachable!("filtered above");
        };
        let instant = |n: usize| u64::from_le_bytes(bytes[n * 8..n * 8 + 8].try_into().unwrap());
        assert_eq!(bytes.len(), 32);
        assert!(instant(2) >= instant(0) && instant(3) >= instant(1));
        // The hold is stamped when it ended.
        assert_eq!(
            (hold.at.wall_ns, hold.at.monotonic_ns),
            (instant(2), instant(3))
        );
        waited += instant(3) - instant(1);
    }
    assert!(
        waited >= 200_000_000,
        "the holds state {waited} ns of waiting"
    );
    fs::remove_dir_all(&directory).unwrap();
}

/// The child of the test below: a writer that states numbers and says what is synced, until it
/// is killed. It does nothing unless that test started it.
#[test]
fn killed_writer_child() {
    let Some(directory) = std::env::var_os("SEMARB_TAPE_KILLED_WRITER") else {
        return;
    };
    let clock = clock();
    let fast = Settings {
        mark_every: Duration::from_millis(3),
        ..settings(0)
    };
    let (tape, _) = receipt::open(Path::new(&directory), &fast, run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let mut n = 0u64;
    loop {
        receipt
            .state("count", vec![n.to_le_bytes()[0]; 300], clock())
            .unwrap();
        if n % 7 == 0 {
            println!("synced {}", receipt.sync().unwrap().0);
        }
        n += 1;
    }
}

#[test]
fn a_killed_writer_has_on_its_tape_everything_it_said_was_synced() {
    let directory = scratch("killed");
    let mut total = 0;
    for round in 0..12u64 {
        let mut child = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "killed_writer_child",
                "--nocapture",
                "--test-threads=1",
            ])
            .env("SEMARB_TAPE_KILLED_WRITER", &directory)
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .unwrap();
        // Read what it says for a while, then kill it wherever it is.
        let mut lines = BufReader::new(child.stdout.take().unwrap()).lines();
        let mut said = None;
        let wanted = 5 + round * 13;
        let mut heard = 0;
        while heard < wanted {
            let Some(Ok(line)) = lines.next() else {
                break;
            };
            if let Some(count) = line.strip_prefix("synced ") {
                said = Some(count.parse::<u64>().unwrap());
                heard += 1;
            }
        }
        child.kill().unwrap();
        child.wait().unwrap();
        let said = said.expect("the child synced before it was killed");
        // Everything it said was with the drive is on the tape, as one chain with every writer
        // before it.
        let (records, end) = read(&directory);
        let given = u64::try_from(records.len()).unwrap();
        assert!(
            given >= said,
            "round {round}: it said {said} and the tape gives {given}"
        );
        assert!(given > total, "round {round}: the tape grew");
        assert!(matches!(end, End::Open(_)), "round {round}: {end:?}");
        total = given;
    }
    // Twelve writers began, each continuing the one killed before it, and each but the first
    // said, as its second record, that the one before it had stopped.
    let (records, _) = read(&directory);
    let began: Vec<RunId> = records
        .iter()
        .filter(|record| matches!(record.what, What::Began(_)))
        .map(|record| RunId(record.seq))
        .collect();
    assert_eq!(began.len(), 12);
    for pair in began.windows(2) {
        let after = usize::try_from(pair[1].0 .0).unwrap() + 1;
        assert_eq!(
            records[after].what,
            What::Stopped {
                run: pair[0],
                by: pair[1]
            }
        );
    }
    let stopped = records
        .iter()
        .filter(|record| matches!(record.what, What::Stopped { .. }))
        .count();
    assert_eq!(stopped, 11);
    fs::remove_dir_all(&directory).unwrap();
}
