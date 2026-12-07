//! The desk's `tape` commands.
//!
//! `desk tape check PATH` reads every segment of JSON lines at PATH (one segment, or a
//! directory of them, in name order) through to where its bytes stop. For each it prints the
//! process that wrote it, its number of records and of availability markers, whether it is
//! closed or open, and the digest of its records. It exits 1 if a segment could not be read as
//! that format, and 2 if PATH could not be listed.
//!
//! `desk tape handover SEGMENT` measures what receipt costs the thread that hands a frame
//! over. It takes the first frames of a segment of JSON lines and offers them at twenty times
//! the pace they were recorded at, three ways: handed over to a tape with its writer thread;
//! and, as controls, appended and compressed in the offering thread itself at zstd level 3 and
//! at level 19. For each it prints how long an offer took and how late each offer began, which
//! is what a slow offer does to the receipt after it. Then it times `sync`.

use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use tape::directory::{self, Appender};
use tape::jsonl::{self, End, Next, Opened, RecordsDigest};
use tape::receipt::{self, Clock, Settings, HELD};
use tape::record::{Frame, Identity, Opened as Connection, Run, RunId, Stamp, What, Why};

pub fn check(path: &Path) -> ExitCode {
    let segments = match segments(path) {
        Ok(segments) => segments,
        Err(error) => {
            eprintln!("{}: {error}", path.display());
            return ExitCode::from(2);
        }
    };
    let mut faults = 0u64;
    for (name, segment) in &segments {
        match check_one(segment) {
            Ok(found) => println!("{name}  {found}"),
            Err(error) => {
                faults += 1;
                println!("{name}  fault: {error}");
            }
        }
    }
    println!("{} segments, {faults} with a fault", segments.len());
    if faults == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

/// The segments at a path, each with the name it is printed under: the file itself, or the
/// files of a directory named as the recorder names its segments, in name order.
fn segments(path: &Path) -> io::Result<Vec<(String, PathBuf)>> {
    if !fs::metadata(path)?.is_dir() {
        let name = match path.file_name().and_then(|name| name.to_str()) {
            Some(name) => name.to_owned(),
            None => path.display().to_string(),
        };
        return Ok(vec![(name, path.to_path_buf())]);
    }
    let mut found = Vec::new();
    for entry in fs::read_dir(path)? {
        let entry = entry?;
        if let Some(name) = entry.file_name().to_str() {
            if name.ends_with(".jsonl.zst") {
                found.push((name.to_owned(), entry.path()));
            }
        }
    }
    found.sort();
    Ok(found)
}

/// What one segment holds, as one line.
fn check_one(path: &Path) -> Result<String, jsonl::Error> {
    let mut segment = match jsonl::open(path)? {
        Opened::Empty => return Ok("no line yet  open".to_owned()),
        Opened::Segment(segment) => segment,
    };
    let mut digest = RecordsDigest::default();
    let mut records = 0u64;
    let mut markers = 0u64;
    let end = loop {
        match segment.next_line()? {
            Next::Record(record) => {
                digest.record(&record);
                records += 1;
            }
            Next::Available(_) => markers += 1,
            Next::End(end) => break end,
        }
    };
    let end = match end {
        End::Closed => "closed",
        End::Open => "open",
    };
    Ok(format!(
        "pid {}  records {records}  markers {markers}  {end}  sha256 {}",
        segment.header().host_pid,
        digest.hex()
    ))
}

// --- handover -------------------------------------------------------------------------------------

/// How many times faster than recorded the frames are offered.
const PACE: u64 = 20;
/// The frames taken from the segment: at most this many, of at most this many bytes.
const FRAMES: usize = 200_000;
const BYTES: usize = 150 << 20;

/// A recorded frame: its two receipt instants and its bytes.
struct Offer {
    at: Stamp,
    frame: Frame,
}

fn load(path: &Path) -> Result<Vec<Offer>, jsonl::Error> {
    let Opened::Segment(mut segment) = jsonl::open(path)? else {
        return Ok(Vec::new());
    };
    let mut offers = Vec::new();
    let mut bytes = 0;
    while offers.len() < FRAMES && bytes < BYTES {
        match segment.next_line()? {
            Next::Record(record) => {
                bytes += record.frame.bytes().len();
                offers.push(Offer {
                    at: Stamp {
                        wall_ns: record.received_wall_ns,
                        monotonic_ns: record.received_monotonic_ns,
                    },
                    frame: record.frame,
                });
            }
            Next::Available(_) => {}
            Next::End(_) => break,
        }
    }
    Ok(offers)
}

fn nanoseconds(duration: Duration) -> u64 {
    u64::try_from(duration.as_nanos()).expect("a run shorter than five centuries")
}

fn clock() -> Clock {
    let began = Instant::now();
    Arc::new(move || Stamp {
        wall_ns: nanoseconds(
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .expect("the wall clock is after 1970"),
        ),
        monotonic_ns: nanoseconds(began.elapsed()),
    })
}

/// The times of a run's offers.
struct Times {
    /// How long each offer took.
    took: Vec<u64>,
    /// How long after its due instant each offer began.
    late: Vec<u64>,
    seconds: f64,
}

/// Offer every frame at its pace, and time each offer.
fn offer_all(offers: Vec<Offer>, mut offer: impl FnMut(Offer)) -> Times {
    let first = offers.first().map_or(0, |offer| offer.at.monotonic_ns);
    let mut took = Vec::with_capacity(offers.len());
    let mut late = Vec::with_capacity(offers.len());
    let began = Instant::now();
    for next in offers {
        let due = began + Duration::from_nanos(next.at.monotonic_ns.saturating_sub(first) / PACE);
        while Instant::now() < due {
            std::hint::spin_loop();
        }
        let start = Instant::now();
        late.push(nanoseconds(start.duration_since(due)));
        offer(next);
        took.push(nanoseconds(start.elapsed()));
    }
    Times {
        took,
        late,
        seconds: began.elapsed().as_secs_f64(),
    }
}

/// The median, the 99th and 99.9th percentiles and the greatest, in microseconds.
fn spread(mut values: Vec<u64>) -> String {
    values.sort_unstable();
    let Some(greatest) = values.last().copied() else {
        return "nothing to time".to_owned();
    };
    let at = |per_mille: usize| values[(values.len() * per_mille / 1000).min(values.len() - 1)];
    let micro = |ns: u64| format!("{}.{:03}", ns / 1000, ns % 1000);
    format!(
        "median {} us, 99% {} us, 99.9% {} us, greatest {} us",
        micro(at(500)),
        micro(at(990)),
        micro(at(999)),
        micro(greatest)
    )
}

fn scratch(name: &str) -> io::Result<PathBuf> {
    let directory =
        std::env::temp_dir().join(format!("semarb-handover-{}-{name}", std::process::id()));
    if directory.exists() {
        fs::remove_dir_all(&directory)?;
    }
    Ok(directory)
}

fn bytes_under(directory: &Path) -> io::Result<u64> {
    let mut total = 0;
    for entry in fs::read_dir(directory)? {
        total += entry?.metadata()?.len();
    }
    Ok(total)
}

fn run() -> Run {
    Run {
        process: u64::from(std::process::id()),
        monotonic_clock: "nanoseconds since this process began its run".to_owned(),
        identity: Identity::JsonLines,
    }
}

fn report(name: &str, times: Times, on_disk: u64, note: &str) {
    println!(
        "{name}: {} frames in {:.1} s, {on_disk} bytes on disk{note}",
        times.took.len(),
        times.seconds
    );
    println!("  an offer took   {}", spread(times.took));
    println!("  an offer began  {} late", spread(times.late));
}

/// Hand every frame over to a tape with its writer thread.
fn through_receipt(offers: Vec<Offer>) -> Result<(), Box<dyn std::error::Error>> {
    let directory = scratch("receipt")?;
    let settings = Settings {
        level: 3,
        segment_bytes: 64 << 20,
        mark_every: Duration::from_secs(1),
        hold_bytes: 256 << 20,
        feeds: 1,
    };
    let clock = clock();
    let (tape, mut feeds) = receipt::open(&directory, &settings, run(), clock.clone())?;
    let feed = feeds.pop().expect("one feed was asked for");
    let consumer = thread::spawn(move || feed.count());
    let receipt = tape.receipt();
    let connection = receipt.open("recorded", "recorded", "", clock())?;
    let mut stopped = None;
    let times = offer_all(offers, |offer| {
        if let Err(error) = connection.received(offer.frame, offer.at) {
            stopped = Some(error);
        }
    });
    connection.end(Why::Desk, clock())?;
    tape.close()?;
    if let Some(error) = stopped {
        return Err(error.into());
    }
    let fed = consumer.join().map_err(|_| "the consumer panicked")?;
    let mut holds = 0;
    let mut reader = directory::Reader::open(&directory)?;
    loop {
        match reader.next_item()? {
            directory::Next::Record(record) => {
                if matches!(&record.what, What::Stated { channel, .. } if channel == HELD) {
                    holds += 1;
                }
            }
            directory::Next::Marked { .. } => {}
            directory::Next::End(_) => break,
        }
    }
    let note = format!(", {holds} holds, a consumer fed {fed} records");
    report(
        "handed over to a writer thread, level 3",
        times,
        bytes_under(&directory)?,
        &note,
    );
    fs::remove_dir_all(&directory)?;
    Ok(())
}

/// Append and compress every frame in the offering thread itself, marking each second.
fn inline(offers: Vec<Offer>, level: i32) -> Result<(), Box<dyn std::error::Error>> {
    let directory = scratch(&format!("inline-{level}"))?;
    let clock = clock();
    let mut appender = Appender::open(&directory, level, 64 << 20)?;
    let began = RunId(appender.append(clock(), &What::Began(run()))?);
    let opened = What::Opened(Connection {
        run: began,
        origin: "recorded".to_owned(),
        channel: "recorded".to_owned(),
        endpoint: String::new(),
    });
    let connection = tape::record::ConnectionId(appender.append(clock(), &opened)?);
    let mut fault = None;
    let mut marked = Instant::now();
    let times = offer_all(offers, |offer| {
        let received = What::Received {
            connection,
            frame: offer.frame,
        };
        let mut step = || -> Result<(), directory::Error> {
            appender.append(offer.at, &received)?;
            if marked.elapsed() >= Duration::from_secs(1) {
                appender.mark(clock())?;
                marked = Instant::now();
            }
            Ok(())
        };
        if let Err(error) = step() {
            fault = Some(error);
        }
    });
    appender.close(clock())?;
    if let Some(error) = fault {
        return Err(error.into());
    }
    let name = format!("appended in the offering thread, level {level}");
    report(&name, times, bytes_under(&directory)?, "");
    fs::remove_dir_all(&directory)?;
    Ok(())
}

/// Time `sync` after one small statement, three hundred times.
fn sync_times() -> Result<(), Box<dyn std::error::Error>> {
    let directory = scratch("sync")?;
    let settings = Settings {
        level: 3,
        segment_bytes: 64 << 20,
        mark_every: Duration::from_secs(1),
        hold_bytes: 256 << 20,
        feeds: 0,
    };
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings, run(), clock.clone())?;
    let receipt = tape.receipt();
    let mut took = Vec::new();
    for _ in 0..300 {
        receipt.state("instruction", vec![7; 400], clock())?;
        let start = Instant::now();
        receipt.sync()?;
        took.push(nanoseconds(start.elapsed()));
        thread::sleep(Duration::from_millis(2));
    }
    tape.close()?;
    println!("a sync after one statement, 300 times: {}", spread(took));
    fs::remove_dir_all(&directory)?;
    Ok(())
}

pub fn handover(path: &Path) -> ExitCode {
    let measure = || -> Result<(), Box<dyn std::error::Error>> {
        let offers = load(path)?;
        let bytes: usize = offers.iter().map(|offer| offer.frame.bytes().len()).sum();
        let span = match (offers.first(), offers.last()) {
            (Some(first), Some(last)) => last.at.monotonic_ns.saturating_sub(first.at.monotonic_ns),
            _ => 0,
        };
        println!(
            "{}: {} frames, {bytes} bytes, recorded over {:.1} s, offered at {PACE} times that pace",
            path.display(),
            offers.len(),
            Duration::from_nanos(span).as_secs_f64()
        );
        through_receipt(offers)?;
        inline(load(path)?, 3)?;
        inline(load(path)?, 19)?;
        sync_times()
    };
    match measure() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::from(1)
        }
    }
}
