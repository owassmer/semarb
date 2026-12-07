//! An import killed in the middle of its work is gone on with by the next, and every line of
//! every file is then on the tape once.
//!
//! This program writes three segments of JSON lines, then starts itself again as an import of
//! them and kills it once the tape has grown, wherever it then is, again and again until an
//! import ends by itself. After each kill the tape reads, and every file wholly on it holds to
//! its digest. It exits 0 if the claim held.

use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use serde_json::json;
use tape::directory::{Next, Reader};
use tape::import::{self, Imported, Importing, IMPORTED, IMPORTING};
use tape::jsonl;
use tape::record::{Digest, Identity, Record, Run, RunId, Stamp, What};

/// What this program is called as a test, for a filter that names it.
const NAME: &str = "an_import_that_is_killed_is_gone_on_with_and_every_file_holds";
/// The word that starts it as the import to be killed.
const IMPORT: &str = "--import-until-killed";

fn main() {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    if let [role, source, tape] = arguments.as_slice() {
        if role == IMPORT {
            import(Path::new(source), Path::new(tape)).unwrap();
            return;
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
    kill_imports();
    println!("{NAME}: held");
}

fn import(source: &Path, tape: &Path) -> Result<import::Report, import::Error> {
    let began = Instant::now();
    let now = move || Stamp {
        wall_ns: u64::try_from(
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos(),
        )
        .unwrap(),
        monotonic_ns: u64::try_from(began.elapsed().as_nanos()).unwrap(),
    };
    let importer = Run {
        process: u64::from(std::process::id()),
        monotonic_clock: "std::time::Instant, nanoseconds since the import began".to_owned(),
        identity: Identity::AtReceipt {
            host: "host".to_owned(),
            boot: "boot".to_owned(),
            binary: Digest::of(b"a test"),
        },
    };
    import::import(source, tape, importer, 3, 1 << 20, &now)
}

fn records(tape: &Path) -> Vec<Record> {
    let mut reader = Reader::open(tape);
    let mut records = Vec::new();
    loop {
        match reader.next_item().unwrap() {
            Next::Record(record) => records.push(record),
            Next::Marked { .. } => {}
            Next::End(_) => return records,
        }
    }
}

fn tape_bytes(tape: &Path) -> u64 {
    fs::read_dir(tape)
        .unwrap()
        .map(|entry| entry.unwrap().metadata().unwrap().len())
        .sum()
}

fn kill_imports() {
    let scratch = std::env::temp_dir().join(format!("semarb-killed-import-{}", std::process::id()));
    if scratch.try_exists().unwrap() {
        fs::remove_dir_all(&scratch).unwrap();
    }
    let (source, tape) = (scratch.join("records"), scratch.join("tape"));
    fs::create_dir_all(&source).unwrap();
    fs::create_dir_all(&tape).unwrap();

    // Three files of two processes, of lines that do not compress to nothing, so that marks
    // fall inside each.
    const AHEAD: u64 = 1_800_000_000_000_000_000;
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut noise = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        format!(
            "{state:016x}{:016x}{:016x}",
            state.rotate_left(17),
            state.rotate_left(41)
        )
    };
    let mut lines = 0u64;
    for (name, process, from) in [
        ("records-1.jsonl.zst", 100u64, 0u64),
        ("records-2.jsonl.zst", 200, 5),
        ("records-3.jsonl.zst", 100, 2_000_000),
    ] {
        let mut encoder = zstd::stream::write::Encoder::new(Vec::new(), 3).unwrap();
        let header = json!({
            "record_tape": 1,
            "fields": jsonl::FIELDS,
            "host_pid": process,
            "wall_clock": jsonl::WALL_CLOCK,
            "monotonic_clock": jsonl::MONOTONIC_CLOCK,
        });
        writeln!(encoder, "{header}").unwrap();
        for n in 0..12_000u64 {
            let at = from + n * 10;
            let text: String = (0..6).map(|_| noise()).collect();
            let line = json!([AHEAD + at, at, "kalshi", format!("ws/{}", n % 3), text]);
            writeln!(encoder, "{line}").unwrap();
            lines += 1;
        }
        fs::write(source.join(name), encoder.finish().unwrap()).unwrap();
    }

    // Start the import and kill it once the tape has grown, until one ends by itself.
    let mut kills = 0;
    loop {
        assert!(kills < 200, "no import ends");
        let before = tape_bytes(&tape);
        let mut child = Command::new(std::env::current_exe().unwrap())
            .arg(IMPORT)
            .arg(&source)
            .arg(&tape)
            .stdout(Stdio::null())
            .stderr(Stdio::inherit())
            .spawn()
            .unwrap();
        let began = Instant::now();
        let ended = loop {
            if let Some(status) = child.try_wait().unwrap() {
                assert!(status.success(), "an import failed: {status}");
                break true;
            }
            if tape_bytes(&tape) > before + 600_000 {
                break false;
            }
            assert!(
                began.elapsed() < Duration::from_secs(120),
                "an import hangs"
            );
            thread::sleep(Duration::from_millis(1));
        };
        if ended {
            break;
        }
        child.kill().unwrap();
        child.wait().unwrap();
        kills += 1;
        // Killed wherever it was, the tape reads, and each file wholly on it holds.
        for file in import::verify(&tape).unwrap() {
            assert!(file.holds(), "after {kills} kills: {file:?}");
        }
    }
    assert!(kills >= 2, "the import was killed {kills} times");
    let report = import(&source, &tape).unwrap();
    assert!(report.imported.is_empty() && report.left.is_empty());
    assert_eq!(report.held.len(), 3);

    // Every line is on the tape once: each file holds to its digest, and the lines are as many
    // as were written.
    let checked = import::verify(&tape).unwrap();
    assert_eq!(checked.len(), 3);
    let mut rebuilt = 0;
    for file in &checked {
        assert!(file.holds(), "{file:?}");
        rebuilt += file.stated.counts().0;
    }
    assert_eq!(rebuilt, lines);
    let all = records(&tape);
    let received = all
        .iter()
        .filter(|record| matches!(record.what, What::Received { .. }))
        .count();
    assert_eq!(u64::try_from(received).unwrap(), lines);
    // A killed importer was found stopped by the one after it, each file was stated as
    // following once, and some file's lines were appended by more than one importer.
    let found = all
        .iter()
        .filter(|record| matches!(&record.what, What::Stopped { run, by } if run != by))
        .count();
    assert!(found >= 1 && found <= kills, "{found} of {kills}");
    let mut began: BTreeMap<String, RunId> = BTreeMap::new();
    let mut across = 0;
    for record in &all {
        if let What::Stated {
            run,
            channel,
            bytes,
        } = &record.what
        {
            if channel == IMPORTING {
                let stated = Importing::of(bytes).unwrap();
                assert!(began.insert(stated.name, *run).is_none());
            } else if channel == IMPORTED {
                let stated = Imported::of(bytes).unwrap();
                if began.get(&stated.name) != Some(run) {
                    across += 1;
                }
            }
        }
    }
    assert_eq!(began.len(), 3);
    assert!(across >= 1, "no file was gone on with by a later import");
    fs::remove_dir_all(&scratch).unwrap();
}
