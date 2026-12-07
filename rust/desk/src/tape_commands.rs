//! The desk's `tape` commands.
//!
//! `desk tape check PATH` reads every segment of JSON lines at PATH (one segment, or the
//! segments of a directory, in the order of the instants in their names) through to where its
//! bytes stop. For each it prints the process that wrote it, its number of records and of
//! availability markers, whether it is closed or open, the digest of everything read of it,
//! and the channels its header states a keep rule for. It exits 1 if a segment could not be
//! read as that format, and 2 if PATH could not be listed.
//!
//! `desk tape handover SEGMENT` measures what receipt costs the thread that hands a frame
//! over. It takes the first frames of a segment of JSON lines and offers them at twenty times
//! the pace they were recorded at, three ways: handed over to a tape with its writer thread;
//! and, as controls, appended and compressed in the offering thread itself at zstd level 3 and
//! at level 19. For each it prints how long an offer took and how late each offer began, which
//! is what a slow offer does to the receipt after it. Then it times `sync`.
//!
//! `desk tape import SOURCE TAPE` imports the segments of JSON lines in the directory SOURCE
//! that the tape in the directory TAPE does not hold yet. Whoever runs it says of SOURCE that
//! its segments are one host's. It prints what it imported, what the tape already held and
//! what it left, then rebuilds every line of every imported file from the tape, holds each
//! file to its digest, and prints the bytes each form takes.
//!
//! `desk tape segments TAPE` prints, for each segment of a tape's directory, its first
//! record's number, its records by kind, its marks, the cut of its last mark, and whether it is
//! closed or open. It reads each file by itself: that the files are one chain is what a reader
//! of the directory checks, as `desk tape import` does when it rebuilds.

use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use tape::directory::{self, Appender};
use tape::import::{BINARY, TEXT};
use tape::jsonl::{self, End, Next, Opened, SegmentDigest};
use tape::receipt::{self, Clock, Settings, HELD};
use tape::record::{Carried, Frame, Opened as Stream, Run, RunId, Stamp, StreamId, What, Why};
use tape::segment::{self, First};

type Failed = Box<dyn std::error::Error>;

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
/// files of a directory that are named as the recorder names a segment, in the order of the
/// instants in their names.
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
            if let Some(begun) = jsonl::begun(name) {
                found.push((begun, name.to_owned(), entry.path()));
            }
        }
    }
    found.sort();
    Ok(found
        .into_iter()
        .map(|(_, name, path)| (name, path))
        .collect())
}

/// What one segment holds, as one line.
fn check_one(path: &Path) -> Result<String, jsonl::Error> {
    let mut segment = match jsonl::open(path)? {
        Opened::Empty => return Ok("no line yet  open".to_owned()),
        Opened::Segment(segment) => segment,
    };
    let mut digest = SegmentDigest::of(segment.header());
    let mut records = 0u64;
    let mut markers = 0u64;
    let end = loop {
        match segment.next_line()? {
            Next::Record(record) => {
                digest.record(&record);
                records += 1;
            }
            Next::Available(available) => {
                digest.available(&available);
                markers += 1;
            }
            Next::End(end) => break end,
        }
    };
    let end = match end {
        End::Closed => "closed",
        End::Open => "open",
    };
    let keeps: Vec<&str> = segment.header().keeps.keys().map(String::as_str).collect();
    let keeps = if keeps.is_empty() {
        "-".to_owned()
    } else {
        keeps.join(",")
    };
    Ok(format!(
        "pid {}  records {records}  markers {markers}  {end}  sha256 {}  keeps {keeps}",
        segment.header().host_pid,
        digest.so_far()
    ))
}

// --- handover -------------------------------------------------------------------------------------

/// How many times faster than recorded the frames are offered.
const PACE: u64 = 20;
/// The frames taken from the segment: at most this many, of at most this many bytes.
const FRAMES: usize = 200_000;
const BYTES: usize = 150 << 20;

/// A recorded frame: its two receipt instants, how long after the first frame it was received,
/// and its bytes.
struct Offer {
    at: Stamp,
    after_first: Duration,
    frame: Frame,
}

/// The first frames of a segment, and the time they were recorded over. A segment with no
/// frame, or whose monotonic clock goes backwards, gives nothing to pace.
fn load(path: &Path) -> Result<(Vec<Offer>, Duration), Failed> {
    let Opened::Segment(mut segment) = jsonl::open(path)? else {
        return Err("the segment has no line yet".into());
    };
    let mut offers: Vec<Offer> = Vec::new();
    let mut first = None;
    let mut span = Duration::ZERO;
    let mut bytes = 0;
    while offers.len() < FRAMES && bytes < BYTES {
        match segment.next_line()? {
            Next::Record(record) => {
                let first = *first.get_or_insert(record.received_monotonic_ns);
                let Some(after) = record.received_monotonic_ns.checked_sub(first) else {
                    return Err("the segment's monotonic clock goes backwards".into());
                };
                span = Duration::from_nanos(after);
                bytes += record.frame.bytes().len();
                offers.push(Offer {
                    at: Stamp {
                        wall_ns: record.received_wall_ns,
                        monotonic_ns: record.received_monotonic_ns,
                    },
                    after_first: span,
                    frame: match record.frame {
                        jsonl::Frame::Text(text) => Frame {
                            kind: TEXT,
                            bytes: text.into_bytes(),
                        },
                        jsonl::Frame::Binary(bytes) => Frame {
                            kind: BINARY,
                            bytes,
                        },
                    },
                });
            }
            Next::Available(_) => {}
            Next::End(_) => break,
        }
    }
    if offers.is_empty() {
        return Err("the segment holds no frame".into());
    }
    Ok((offers, span))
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
    let mut took = Vec::with_capacity(offers.len());
    let mut late = Vec::with_capacity(offers.len());
    let pace = u32::try_from(PACE).expect("a pace of twenty");
    let began = Instant::now();
    for next in offers {
        let due = began + next.after_first / pace;
        while Instant::now() < due {
            std::hint::spin_loop();
        }
        // The wait above ends at or after the due instant.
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

/// The median, the 99th and 99.9th percentiles and the greatest, in microseconds, of a run of
/// at least one time.
fn spread(mut values: Vec<u64>) -> String {
    values.sort_unstable();
    let last = values.len() - 1;
    let at = |per_mille: usize| values[(values.len() * per_mille / 1000).min(last)];
    let micro = |ns: u64| format!("{}.{:03}", ns / 1000, ns % 1000);
    format!(
        "median {} us, 99% {} us, 99.9% {} us, greatest {} us",
        micro(at(500)),
        micro(at(990)),
        micro(at(999)),
        micro(values[last])
    )
}

fn scratch(name: &str) -> io::Result<PathBuf> {
    let directory =
        std::env::temp_dir().join(format!("semarb-handover-{}-{name}", std::process::id()));
    if directory.try_exists()? {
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

/// This process as a writer, stamping on the clock [`clock`] gives.
fn run() -> io::Result<Run> {
    let mut run = crate::this_run::run()?;
    run.monotonic_clock = "std::time::Instant, nanoseconds since this run began".to_owned();
    Ok(run)
}

/// The transport of the stream the recorded frames are offered on.
const REPLAYED: &str = "frames replayed from a segment of record_tape 1";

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
fn through_receipt(offers: Vec<Offer>) -> Result<(), Failed> {
    let directory = scratch("receipt")?;
    let settings = Settings {
        level: 3,
        segment_bytes: 64 << 20,
        mark_every: Duration::from_secs(1),
        hold_bytes: 256 << 20,
        feeds: 1,
    };
    let clock = clock();
    let (tape, mut feeds) = receipt::open(&directory, &settings, run()?, clock.clone())?;
    let Some(feed) = feeds.pop() else {
        return Err("no feed was given".into());
    };
    let consumer = thread::spawn(move || feed.count());
    let receipt = tape.receipt();
    let stream = receipt.open("recorded", "recorded", REPLAYED, "", clock())?;
    let mut stopped = None;
    let times = offer_all(offers, |offer| {
        if let Err(error) = stream.received(offer.frame, offer.at) {
            stopped = Some(error);
        }
    });
    stream.end(Why::Desk, clock())?;
    tape.close()?;
    if let Some(error) = stopped {
        return Err(error.into());
    }
    let fed = consumer.join().map_err(|_| "the consumer panicked")?;
    let mut holds = 0;
    let mut reader = directory::Reader::open(&directory);
    loop {
        match reader.next_item()? {
            directory::Next::Record(record) => match record.what {
                What::Stated { channel, .. } => {
                    if channel == HELD {
                        holds += 1;
                    }
                }
                What::Began(_)
                | What::Stopped { .. }
                | What::Opened(_)
                | What::Received { .. }
                | What::Sent { .. }
                | What::Ended { .. } => {}
            },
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
fn inline(offers: Vec<Offer>, level: i32) -> Result<(), Failed> {
    let directory = scratch(&format!("inline-{level}"))?;
    let clock = clock();
    let mut appender = Appender::open(&directory, level, 64 << 20)?;
    let began = RunId(appender.append(clock(), &What::Began(run()?))?);
    let opened = What::Opened(Stream {
        run: began,
        origin: "recorded".to_owned(),
        channel: "recorded".to_owned(),
        carried: Carried::Connection {
            transport: REPLAYED.to_owned(),
            endpoint: String::new(),
        },
    });
    let stream = StreamId(appender.append(clock(), &opened)?);
    let mut fault = None;
    let mut marked = Instant::now();
    let times = offer_all(offers, |offer| {
        let received = What::Received {
            stream,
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
fn sync_times() -> Result<(), Failed> {
    let directory = scratch("sync")?;
    let settings = Settings {
        level: 3,
        segment_bytes: 64 << 20,
        mark_every: Duration::from_secs(1),
        hold_bytes: 256 << 20,
        feeds: 0,
    };
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings, run()?, clock.clone())?;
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
    let measure = || -> Result<(), Failed> {
        let (offers, span) = load(path)?;
        let bytes: usize = offers.iter().map(|offer| offer.frame.bytes.len()).sum();
        println!(
            "{}: {} frames, {bytes} bytes, recorded over {:.1} s, offered at {PACE} times that pace",
            path.display(),
            offers.len(),
            span.as_secs_f64()
        );
        through_receipt(offers)?;
        inline(load(path)?.0, 3)?;
        inline(load(path)?.0, 19)?;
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

// --- import ---------------------------------------------------------------------------------------

pub fn import(source: &Path, tape: &Path) -> ExitCode {
    let run = || -> Result<bool, Failed> {
        let began = Instant::now();
        let report = tape::import::import(
            source,
            tape,
            crate::this_run::run()?,
            3,
            64 << 20,
            &crate::this_run::now,
        )?;
        for file in &report.imported {
            println!("imported  {}  sha256 {}", file.name, file.digest);
        }
        for name in &report.held {
            println!("held      {name}");
        }
        for (name, why) in &report.left {
            println!("left      {name}  {why}");
        }
        println!(
            "{} files imported, {} already held, {} left, {} records appended in {:.1} s; the tape stops at record {} ({})",
            report.imported.len(),
            report.held.len(),
            report.left.len(),
            report.appended,
            began.elapsed().as_secs_f64(),
            report.closed.next.0,
            report.closed.digest
        );
        let began = Instant::now();
        let checked = tape::import::verify(tape)?;
        let mut held = 0;
        let mut source_bytes = 0;
        let mut records = 0;
        let mut markers = 0;
        for file in &checked {
            if file.holds() {
                held += 1;
            } else {
                println!(
                    "DIFFERS   {}: stated {:?} and {}; rebuilt {:?}",
                    file.stated.name,
                    file.stated.counts(),
                    file.stated.digest,
                    file.rebuilt
                );
            }
            let (file_records, file_markers) = file.stated.counts();
            records += file_records;
            markers += file_markers;
            source_bytes += fs::metadata(source.join(&file.stated.name))?.len();
        }
        let tape_bytes = bytes_under(tape)?;
        println!(
            "{} of {} imported files rebuilt from the tape to their digests in {:.1} s",
            held,
            checked.len(),
            began.elapsed().as_secs_f64()
        );
        println!(
            "{records} records and {markers} markers: {source_bytes} bytes as JSON lines, {tape_bytes} bytes on the tape"
        );
        Ok(held == checked.len())
    };
    match run() {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(error) => {
            eprintln!("{error}");
            ExitCode::from(1)
        }
    }
}

// --- segments -------------------------------------------------------------------------------------

/// What one segment of a tape holds, as one line.
fn segment_line(path: &Path) -> Result<String, Failed> {
    let unmarked = match segment::read(fs::File::open(path)?)? {
        segment::Opening::Unwritten => return Ok("no header yet".to_owned()),
        segment::Opening::Segment(unmarked) => unmarked,
    };
    let (header, mut reader) = match unmarked.first_mark()? {
        First::NotYet(_) => return Ok("no mark yet  open".to_owned()),
        First::Marked(header, reader) => (header, reader),
    };
    // Began, stopped, opened, received, sent, ended, stated.
    let mut kinds = [0u64; 7];
    let mut marks = 0u64;
    let end = loop {
        match reader.next_item()? {
            segment::Next::Record(record) => {
                kinds[match record.what {
                    What::Began(_) => 0,
                    What::Stopped { .. } => 1,
                    What::Opened(_) => 2,
                    What::Received { .. } => 3,
                    What::Sent { .. } => 4,
                    What::Ended { .. } => 5,
                    What::Stated { .. } => 6,
                }] += 1;
            }
            segment::Next::Marked { .. } => marks += 1,
            segment::Next::End(end) => break end,
        }
    };
    let (cut, how) = match end {
        segment::End::Closed(cut) => (cut, "closed"),
        segment::End::Open(cut) => (cut, "open"),
    };
    Ok(format!(
        "first {}  began {} stopped {} opened {} received {} sent {} ended {} stated {}  marks {marks}  next {} digest {}  {how}",
        header.start.next.0,
        kinds[0],
        kinds[1],
        kinds[2],
        kinds[3],
        kinds[4],
        kinds[5],
        kinds[6],
        cut.next.0,
        cut.digest
    ))
}

pub fn segments_of(tape: &Path) -> ExitCode {
    let list = || -> Result<(), Failed> {
        for (first, path) in directory::segments(tape)? {
            println!("{:020}.tape  {}", first.0, segment_line(&path)?);
        }
        Ok(())
    };
    match list() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::from(1)
        }
    }
}
