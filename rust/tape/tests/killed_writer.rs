//! A writer killed in the middle of its work has on its tape everything it said was synced, and
//! the writer after it goes on from there and says the one before it has stopped.
//!
//! This program starts itself again as a writer that states numbers and says what is synced,
//! reads what it says for a while, and kills it wherever it then is: twelve writers, one after
//! another, over one tape. It exits 0 if the claim held of each.

use std::fs;
use std::io::{BufRead, BufReader};
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::Arc;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use tape::directory::{End, Next, Reader};
use tape::receipt::{self, Clock, Settings};
use tape::record::{Digest, Identity, Record, Run, RunId, Stamp, What};

/// What this program is called as a test, for a filter that names it.
const NAME: &str = "a_killed_writer_has_on_its_tape_everything_it_said_was_synced";
/// The word that starts it as the writer to be killed.
const WRITER: &str = "--write-until-killed";

fn main() {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    if let [role, directory] = arguments.as_slice() {
        if role == WRITER {
            write_until_killed(Path::new(directory));
        }
    }
    // A test harness is given the names to run. This is one test, and runs when no name is
    // given or one given is part of its own.
    let filters: Vec<&String> = arguments
        .iter()
        .filter(|argument| !argument.starts_with("--"))
        .collect();
    if !filters.is_empty() && !filters.iter().any(|filter| NAME.contains(filter.as_str())) {
        return;
    }
    kill_twelve_writers();
    println!("{NAME}: held");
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

fn write_until_killed(directory: &Path) -> ! {
    let clock = clock();
    let settings = Settings {
        level: 3,
        segment_bytes: 256 << 10,
        mark_every: Duration::from_millis(3),
        hold_bytes: 64 << 20,
        feeds: 0,
    };
    let run = Run {
        process: u64::from(std::process::id()),
        monotonic_clock: "std::time::Instant, nanoseconds since the writer began".to_owned(),
        identity: Identity::AtReceipt {
            host: "host".to_owned(),
            boot: "boot".to_owned(),
            binary: Digest::of(b"a test"),
        },
    };
    let (tape, _) = receipt::open(directory, &settings, run, clock.clone()).unwrap();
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

fn kill_twelve_writers() {
    let directory =
        std::env::temp_dir().join(format!("semarb-killed-writer-{}", std::process::id()));
    if directory.try_exists().unwrap() {
        fs::remove_dir_all(&directory).unwrap();
    }
    let mut total = 0;
    for round in 0..12u64 {
        let mut child = Command::new(std::env::current_exe().unwrap())
            .arg(WRITER)
            .arg(&directory)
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
        let said = said.expect("the writer synced before it was killed");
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
