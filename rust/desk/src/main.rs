//! The desk as a program, over one tape.
//!
//! - `desk count <tape>` reads the tape through the desk's fold to where it stands now and prints
//!   what every record came to.
//! - `desk follow <tape>` follows the tape as it is written, printing that each time it has grown
//!   or where it stands has changed, until it is stopped. A tape whose writers have all stopped
//!   is taken up again by the next one (the custodian's next run), and a writer that has taken a
//!   tape may not yet have written its beginning, so nothing the tape holds says it is finished,
//!   and following never ends on its own.
//! - `desk record <tape>` keeps the custodian's live run carrying what the desk records the
//!   markets by, within every scope the run states it carries ([`desk::carried`]): it instructs each
//!   act the run does not carry, each to be committed within two minutes on the run's own clock,
//!   and asks again for any whose instruction lapsed or whose subscription's stream ended, until
//!   that run stops. It waits for a live run that has stated its scopes. With `--ready <file>`,
//!   it signals the supervisor after taking the first marked venue or source assertion.
//! - `desk streams [origin or channel]... <tape>` tallies every stream of the tape without the
//!   fold: for each origin and channel, its streams, the frames received and sent and their bytes,
//!   and how its streams ended; the statements on each channel; and the first frames of every
//!   stream of each origin or channel named, as bytes.
//! - `desk books <tape>` reads the tape through the desk's fold to where it stands now, then reads
//!   the book of every listing a venue stated one of, under the protocol it named, and tallies the
//!   view's replies: the statements carried, latest first, each by how far it reaches, or what
//!   would fix the read; and, over every book carried, the distribution of the time since any path
//!   carrying it last delivered, exactly, with the step within which the venue combines changes on
//!   that path where it does. The learned state is not stepped.
//!
//! The catalog it reads by is the one the desk reads, `rows/compiled/full.json`, as it stood when
//! the program was built: a count is made under the catalog of the commit that built it. The
//! learned state is stepped as the desk steps it, from its untrained seed.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::thread;
use std::time::{Duration, Instant};

use desk::carried::{Carried, Owed, Wanted};
use desk::{Desk, Reached};
use exact::evidence::{BootClock, Descriptions};
use exact::history::{BookExtent, Occurrence, VenueEntry, Written};
use exact::instruct::{instruction_to, Claim, Connection, Deadline, Instruction, Intent};
use exact::name::{Agreement, Protocol};
use exact::num::{Cmp, Int, Mag, PosMag, Sign};
use exact::opt::Opt;
use exact::terms::Terms;
use exact::text::Text;
use exact::view::{
    Desk as Channels, Gave, Read as ViewRead, Reply, View, Wanted as Lacks, Writers,
};
use intake::count::{Count, Uses};
use intake::door::{DESK_SOURCE, INSTRUCTS_ON, SENDS_ON};
use intake::fold::{Fold, Took};
use intake::recording;
use intake::statement;
use latent::Latent;
use reading::corpus::{Corpus, Rulebook};
use tape::directory::{Delivery, End, Next, Reader};
use tape::record::{Digest, Run, StreamId, What, Why};
use tape::source::{digest_of_hex, Input, Read, Source};
use tape::submission::Submitter;
use tape::this_run;

/// The catalog the desk reads, as compiled when this program was built.
const CATALOG: &[u8] = include_bytes!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../rows/compiled/full.json"
));

/// How long a desk that follows a tape waits before asking again, where the tape gives no more for
/// now.
const WAIT: Duration = Duration::from_millis(200);

/// The seed of the learned state's weights, which nothing has trained yet.
const SEED: u64 = 0;

/// The view of the empty prefix of the desk, under the catalog's descriptions, the writers it
/// states for each log, and its terms, whose channels are the door's.
fn view(descriptions: Descriptions, writers: Writers, terms: Terms) -> View {
    let channels = Channels {
        instructs_on: Text::from_bytes(INSTRUCTS_ON.as_bytes()),
        sends_on: Text::from_bytes(SENDS_ON.as_bytes()),
    };
    View::of_desk(descriptions, writers, terms, channels).expect("the desk's two channels are two")
}

/// The desk at a tape's first record.
fn desk_at(tape: &Path) -> Result<Desk, String> {
    let fold = Fold::of_catalog(CATALOG, view).map_err(|error| error.to_string())?;
    Ok(Desk::new(tape, fold, Latent::new(SEED)))
}

/// A part of a whole, in percent to a thousandth.
fn percent(part: u64, whole: u64) -> String {
    if whole == 0 {
        return "none of none".to_owned();
    }
    let thousandths = u128::from(part) * 100_000 / u128::from(whole);
    format!("{}.{:03}%", thousandths / 1_000, thousandths % 1_000)
}

fn uses(of: &Uses) -> String {
    format!(
        "{} permitted, {} not permitted, {} with no right",
        of.permitted, of.not_permitted, of.no_right
    )
}

/// What every record of the tape came to, as the desk has taken it.
fn print(tape: &Path, desk: &Desk, end: &End) {
    let count: &Count = desk.count();
    println!("tape: {} ({end:?})", tape.display());
    println!(
        "records: {}, filed once each: {}, marks: {}",
        count.records,
        count.filed(),
        count.marks
    );
    let frames: u64 = count.flows.values().map(|of| of.frames).sum();
    let owed: u64 = count
        .flows
        .values()
        .map(|of| of.owed.values().sum::<u64>())
        .sum();
    println!(
        "frames: {frames}, as described: {} ({}), repairs owed: {owed}",
        frames - owed,
        percent(frames - owed, frames)
    );
    for (name, of) in &count.flows {
        let owed: u64 = of.owed.values().sum();
        println!(
            "  {:?} {} {}: {} frames, {} as described, assertions {} constitutive and {} reportive, owed {:?}",
            name.going,
            name.origin,
            name.channel,
            of.frames,
            percent(of.frames - owed, of.frames),
            of.constitutive,
            of.reportive,
            of.owed
        );
        let judged = &of.instructed;
        if judged.admitted + judged.refused + judged.unmeetable + judged.again > 0 {
            println!(
                "    instructions: {} admitted, {} refused, {} unmeetable, {} held already",
                judged.admitted, judged.refused, judged.unmeetable, judged.again
            );
        }
        let tied = &of.tied;
        if tied.eligible + tied.late + tied.not_awaited > 0 {
            println!(
                "    ties: {} eligible, {} late, {} awaited by no act",
                tied.eligible, tied.late, tied.not_awaited
            );
            println!("    attempts: {}", uses(&of.attempted));
            println!("    withholds: {}", uses(&of.withheld));
        }
    }
    let parts: u64 = count.parts.values().sum();
    let transport: u64 = count.transport.values().map(|of| of.frames).sum();
    let not_of_its_form: u64 = count.transport.values().map(|of| of.not_of_its_form).sum();
    let faults: u64 = count.malformed.values().map(|of| of.frames).sum();
    println!(
        "parts: {parts}, transport frames: {transport} ({not_of_its_form} not of their form), faults recorded: {faults}"
    );
    let custody = &count.custody;
    println!(
        "custody: {} begun, {} stopped, {} streams opened, ended {} by the desk, {} by the origin, {} failed; {} holds, {} ns held",
        custody.began,
        custody.stopped,
        custody.opened,
        custody.ended.desk,
        custody.ended.origin,
        custody.ended.failed,
        custody.held,
        custody.held_ns
    );
    println!(
        "taken already: {}, acts expired: {}, learned state stepped: {}",
        count.not_after,
        count.expired,
        desk.stepped()
    );
}

/// Read the tape to where it stands now.
fn count(tape: &Path) -> ExitCode {
    let mut desk = match desk_at(tape) {
        Ok(desk) => desk,
        Err(error) => {
            eprintln!("{error}");
            return ExitCode::FAILURE;
        }
    };
    match desk.catch_up() {
        Ok(end) => {
            print(tape, &desk, &end);
            ExitCode::SUCCESS
        }
        Err(stopped) => {
            eprintln!("{stopped}");
            ExitCode::FAILURE
        }
    }
}

/// The bytes a book is told apart by: its listing's and its protocol's names.
fn book_name(listing: &Agreement, protocol: &Protocol) -> Vec<u8> {
    let mut name = Vec::new();
    for part in [
        listing.id().registry(),
        listing.id().code(),
        protocol.id().registry(),
        protocol.id().code(),
    ] {
        name.extend_from_slice(&part.len().to_be_bytes());
        name.extend_from_slice(part);
    }
    name
}

/// How far a statement of a book reaches: the whole book, its top, or the venue's statement that it
/// hides it.
fn reach(entry: &Occurrence) -> &'static str {
    let Written::Venue { entry, .. } = &entry.written else {
        return "no venue's entry";
    };
    if let VenueEntry::BookSnapshot {
        extent: BookExtent::Whole,
        ..
    } = entry
    {
        "the whole book"
    } else if let VenueEntry::BookSnapshot {
        extent: BookExtent::Top,
        ..
    } = entry
    {
        "its top"
    } else if matches!(entry, VenueEntry::BookHidden { .. }) {
        "that the venue hides it"
    } else {
        "another entry"
    }
}

/// How the view answers a read of a book: the statements it carries, latest first, each by how far
/// it reaches; or what would fix it.
fn book_read(reply: &Reply) -> String {
    match reply {
        Reply::Book { carried, now: _ } => {
            let reaches: Vec<&str> = carried.iter().map(|one| reach(&one.entry)).collect();
            format!("carried: {}", reaches.join(", then "))
        }
        Reply::NotFixed {
            wants: Lacks::ReadBack { .. },
        } => "wanting the venue's read-back".to_owned(),
        Reply::NotFixed {
            wants: Lacks::Coverage { .. },
        } => "wanting coverage".to_owned(),
        Reply::NotFixed {
            wants: Lacks::Terms { .. },
        } => "wanting the governing terms".to_owned(),
        Reply::NotFixed {
            wants: Lacks::TermPrecedence { .. },
        } => "wanting the precedence of the governing terms".to_owned(),
        Reply::Fixed { .. } => "fixed as a log's entries, which a read of a book is not".to_owned(),
    }
}

/// For a book carried: how long, on the clock of the run that holds its paths, since any of them
/// last delivered (the view's greatest reading less the greatest reading of a delivery on any of
/// its paths), and the step within which the venue combines the book's changes on that path, where
/// it does. None where no open path carries it.
fn since_delivered(reply: &Reply) -> Option<(Int, Option<Mag>)> {
    let Reply::Book { carried, now } = reply else {
        return None;
    };
    let mut freshest: Option<(Mag, Option<Mag>)> = None;
    for one in carried {
        for path in &one.delivered {
            let fresher = match &freshest {
                Some((reading, _)) => matches!(reading.compare(&path.reading), Cmp::Less),
                None => true,
            };
            if fresher {
                let step = match &path.conflated {
                    Opt::Some { value } => Some(value.step_ns().as_mag().clone()),
                    Opt::None => None,
                };
                freshest = Some((path.reading.clone(), step));
            }
        }
    }
    freshest.map(|(reading, step)| (now.difference(&reading), step))
}

/// A natural number in decimal, exactly, however wide.
fn decimal(mag: &Mag) -> String {
    let ten = PosMag::from_u64(10).expect("ten is not zero");
    let mut digits: Vec<u8> = Vec::new();
    let mut rest = mag.clone();
    loop {
        let parts = rest.div_rem(&ten);
        let digit = u8::try_from(parts.rem.limb_at(0)).expect("a remainder of ten is below ten");
        digits.push(b'0' + digit);
        if parts.quot.is_zero() {
            break;
        }
        rest = parts.quot;
    }
    digits.reverse();
    String::from_utf8(digits).expect("digits are text")
}

/// An integer in decimal, exactly.
fn int_decimal(value: &Int) -> String {
    match value {
        Int::Zero => "0".to_owned(),
        Int::Of {
            sign: Sign::Pos,
            mag,
        } => decimal(mag.as_mag()),
        Int::Of {
            sign: Sign::Neg,
            mag,
        } => format!("-{}", decimal(mag.as_mag())),
    }
}

/// Read the tape to where it stands now and say how the view reads every book a venue stated.
fn books(tape: &Path) -> ExitCode {
    let mut fold = match Fold::of_catalog(CATALOG, view) {
        Ok(fold) => fold,
        Err(error) => {
            eprintln!("{error}");
            return ExitCode::FAILURE;
        }
    };
    let mut reader = Reader::open(tape);
    let mut stated: BTreeMap<Vec<u8>, (Agreement, Protocol)> = BTreeMap::new();
    let mut records: u64 = 0;
    let started = Instant::now();
    loop {
        match reader.next_delivered() {
            Ok(Delivery::Record(delivered)) => {
                records += 1;
                match fold.take(&delivered) {
                    Ok(Took::Gave {
                        gave: Gave::World { held },
                        ..
                    }) => {
                        for one in &held {
                            let written = &one.stated().occurrence().written;
                            let Written::Venue { listing, entry } = written else {
                                continue;
                            };
                            let protocol = match entry {
                                VenueEntry::BookSnapshot { protocol, .. }
                                | VenueEntry::BookHidden { protocol } => protocol,
                                VenueEntry::LevelNow { .. }
                                | VenueEntry::LevelChange { .. }
                                | VenueEntry::RowInserted { .. }
                                | VenueEntry::RowUpdated { .. }
                                | VenueEntry::RowDeleted { .. }
                                | VenueEntry::RowsReset { .. }
                                | VenueEntry::Trade { .. }
                                | VenueEntry::Fill { .. }
                                | VenueEntry::InterestStep { .. }
                                | VenueEntry::InterestState { .. }
                                | VenueEntry::Alias { .. }
                                | VenueEntry::Refusal { .. }
                                | VenueEntry::ListingTerms { .. }
                                | VenueEntry::AgreementTerms { .. }
                                | VenueEntry::Attestation { .. } => continue,
                            };
                            stated
                                .entry(book_name(listing, protocol))
                                .or_insert_with(|| (listing.clone(), protocol.clone()));
                        }
                    }
                    Ok(_) => {}
                    Err(not_taken) => {
                        eprintln!("the fold took record {records} no further: {not_taken}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            Ok(Delivery::Marked { .. }) => {}
            Ok(Delivery::End(end)) => {
                println!(
                    "tape: {} ({end:?}): {records} records read in {:.1} s",
                    tape.display(),
                    started.elapsed().as_secs_f64()
                );
                break;
            }
            Err(error) => {
                eprintln!("the tape could not be read on: {error}");
                return ExitCode::FAILURE;
            }
        }
    }
    let view = fold.view();
    let mut tally: BTreeMap<String, u64> = BTreeMap::new();
    let mut windows: Vec<Int> = Vec::new();
    let mut steps: BTreeMap<String, u64> = BTreeMap::new();
    for (listing, protocol) in stated.values() {
        let reply = view.reply(&ViewRead::Book {
            listing: listing.clone(),
            protocol: protocol.clone(),
        });
        *tally.entry(book_read(&reply)).or_default() += 1;
        if let Some((window, step)) = since_delivered(&reply) {
            windows.push(window);
            let combined = match step {
                Some(step) => format!("combined within {} ns", decimal(&step)),
                None => "each change sent".to_owned(),
            };
            *steps.entry(combined).or_default() += 1;
        }
    }
    let whole = u64::try_from(stated.len()).expect("a count of books fits 64 bits");
    println!("books a venue stated: {whole}");
    for (how, count) in &tally {
        println!("  {how}: {count} ({})", percent(*count, whole));
    }
    windows.sort_by(|left, right| match left.compare(right) {
        Cmp::Less => std::cmp::Ordering::Less,
        Cmp::Equal => std::cmp::Ordering::Equal,
        Cmp::Greater => std::cmp::Ordering::Greater,
    });
    let n = windows.len();
    if n > 0 {
        println!(
            "since a path carrying the book last delivered, ns, over {n} books carried: least {}, \
             median {}, 90th percentile {}, 99th percentile {}, greatest {}",
            int_decimal(&windows[0]),
            int_decimal(&windows[n / 2]),
            int_decimal(&windows[n * 9 / 10]),
            int_decimal(&windows[n * 99 / 100]),
            int_decimal(&windows[n - 1]),
        );
        for (combined, count) in &steps {
            println!("  freshest path {combined}: {count}");
        }
    }
    ExitCode::SUCCESS
}

/// Follow the tape as it is written, until the program is stopped.
fn follow(tape: &Path) -> ExitCode {
    let mut desk = match desk_at(tape) {
        Ok(desk) => desk,
        Err(error) => {
            eprintln!("{error}");
            return ExitCode::FAILURE;
        }
    };
    let mut printed = None;
    loop {
        match desk.catch_up() {
            Ok(end) => {
                let now = (desk.count().records, end);
                if printed != Some(now) {
                    print(tape, &desk, &end);
                    printed = Some(now);
                }
                std::thread::sleep(WAIT);
            }
            Err(stopped) => {
                eprintln!("{stopped}");
                return ExitCode::FAILURE;
            }
        }
    }
}

fn text(written: &str) -> Text {
    Text::from_bytes(written.as_bytes())
}

/// A name the kernel holds as bytes, as the text it is.
fn written(name: &Text) -> Result<String, String> {
    String::from_utf8(name.bytes().to_vec()).map_err(|_| "a name that is not text".to_owned())
}

/// How long after the desk instructs an act the custodian may commit it, on its run's clock.
const COMMIT_WITHIN_NS: u64 = 120_000_000_000;

/// The custodian's live run: its name (the place of its beginning), the run it is, every scope it
/// has stated it carries (an origin and the public identifier of a key or none), and what it
/// carries of what the desk records by.
struct Live {
    name: u64,
    run: Run,
    scopes: Vec<(String, Option<String>)>,
    carried: Carried,
}

/// A reading of the tape that follows it as it is written, for the custodian's live run: one reader
/// and one fold, each record taken once.
struct Following {
    reader: Reader,
    fold: Fold,
    catalog: recording::Catalog,
    live: Option<Live>,
    ready: Option<PathBuf>,
}

impl Following {
    fn of(tape: &Path, ready: Option<&Path>) -> Result<Following, String> {
        Ok(Following {
            reader: Reader::open(tape),
            fold: Fold::of_catalog(CATALOG, view).map_err(|error| error.to_string())?,
            catalog: recording::Catalog::of(CATALOG).map_err(|error| error.to_string())?,
            live: None,
            ready: ready.map(Path::to_path_buf),
        })
    }

    /// Read on to where the tape stands now, keeping what the live run carries: each scope it
    /// states brings what the desk records by in that scope, and each of its records moves what it
    /// carries.
    fn read_on(&mut self) -> Result<End, String> {
        loop {
            let delivered = match self
                .reader
                .next_delivered()
                .map_err(|error| error.to_string())?
            {
                Delivery::Record(delivered) => delivered,
                Delivery::Marked { .. } => continue,
                Delivery::End(end) => return Ok(end),
            };
            match &delivered.record.what {
                What::Began(run) => {
                    self.live = Some(Live {
                        name: delivered.record.seq.0,
                        run: run.clone(),
                        scopes: Vec::new(),
                        carried: Carried::default(),
                    });
                }
                // A stop ends the live run only where it is that run's: a run's beginning states
                // the stop of each earlier run that did not say it stopped.
                What::Stopped { run, .. } => {
                    if self.live.as_ref().is_some_and(|live| live.name == run.0 .0) {
                        self.live = None;
                    }
                }
                What::Opened(_)
                | What::Received { .. }
                | What::Sent { .. }
                | What::Ended { .. }
                | What::Stated { .. } => {}
            }
            let took = self
                .fold
                .take(&delivered)
                .map_err(|error| error.to_string())?;
            let Some(live) = &mut self.live else {
                continue;
            };
            if matches!(&delivered.record.what, What::Received { .. })
                && matches!(&took, Took::Gave { gave: Gave::World { held }, .. } if !held.is_empty())
            {
                if let Some(path) = self.ready.take() {
                    let mut pending = path.as_os_str().to_owned();
                    pending.push(".pending");
                    let record = delivered.record.seq.0;
                    std::fs::write(&pending, format!("{record}\n"))
                        .and_then(|()| std::fs::rename(&pending, &path))
                        .map_err(|error| {
                            format!("record readiness at {}: {error}", path.display())
                        })?;
                }
            }
            if let Took::Gave {
                gave: Gave::Holding { holding },
                ..
            } = &took
            {
                let origin = written(&holding.origin)?;
                let credential = match &holding.credential {
                    Opt::Some { value } => Some(written(value)?),
                    Opt::None => None,
                };
                let derived = recording::of(CATALOG, &origin, credential.is_some())
                    .map_err(|error| error.to_string())?;
                let under = match &credential {
                    Some(key) => format!("key {key}"),
                    None => "no key".to_owned(),
                };
                println!(
                    "{origin} under {under}: {} acts, {} reads left out",
                    derived.acts.len(),
                    derived.left_out.len()
                );
                for left in &derived.left_out {
                    println!("  left out {} on {}: {}", left.row, left.channel, left.why);
                }
                live.carried.want(
                    derived
                        .acts
                        .into_iter()
                        .map(|act| Wanted {
                            origin: origin.clone(),
                            credential: credential.clone(),
                            act,
                        })
                        .collect(),
                );
                live.carried
                    .waits(&origin, credential.as_deref(), derived.waiting);
                live.scopes.push((origin, credential));
            }
            live.carried
                .took(&delivered.record.what, &took, self.fold.view());
        }
    }
}

/// The deadline of an act instructed now: two minutes on the live run's own clock.
fn deadline_of(run: &Run) -> Deadline {
    Deadline {
        clock: BootClock {
            host: text(&run.host),
            boot: text(&run.boot),
            clock: text(&run.monotonic_clock),
        },
        last: Mag::from_u64(this_run::now().monotonic_ns + COMMIT_WITHIN_NS),
    }
}

/// What this desk process states of itself (`tape::source`): the program, the source it was built
/// from, as its build script embedded it, and the catalog it reads by, which it took in when it was
/// built.
fn source_of(program: &str) -> Result<Source, String> {
    let run = this_run::run().map_err(|error| format!("this process: {error}"))?;
    Ok(Source {
        program: program.to_owned(),
        process: run.process,
        commit: env!("SEMARB_COMMIT").to_owned(),
        clean: env!("SEMARB_CLEAN") == "true",
        sources: digest_of_hex(env!("SEMARB_SOURCES"))
            .ok_or_else(|| "the build stated no digest of its sources".to_owned())?,
        binary: run.binary,
        inputs: vec![Input {
            name: "rows/compiled/full.json, taken in by the build".to_owned(),
            read: Read::Bytes(Digest::of(CATALOG)),
        }],
    })
}

/// Keep the custodian's live run carrying what the desk records by, until that run stops: how many
/// instructions it gave. Before its first instruction it states its source on the run's tape.
fn kept(tape: &Path, ready: Option<&Path>) -> Result<u64, String> {
    let mut following = Following::of(tape, ready)?;
    let mut submitter: Option<Submitter> = None;
    let mut keeping: Option<u64> = None;
    let mut instructed = 0;
    loop {
        let end = following.read_on()?;
        if matches!(end, End::Closed(cut) if cut.next.0 > 0) {
            return Ok(instructed);
        }
        let ended = match (&following.live, keeping) {
            (None, Some(_)) => true,
            (Some(live), Some(kept)) => live.name != kept,
            (Some(_) | None, None) => false,
        };
        if ended {
            return Ok(instructed);
        }
        if let Some(live) = following
            .live
            .as_mut()
            .filter(|live| !live.scopes.is_empty())
        {
            keeping = Some(live.name);
            // The acts the names the records gave make derivable, in each scope the run carries.
            let said = live
                .carried
                .fill(&following.catalog)
                .map_err(|error| error.to_string())?;
            for line in said {
                println!("{line}");
            }
            let owed: Vec<Owed> = live.carried.owed();
            if !owed.is_empty() && submitter.is_none() {
                let mut desk = Submitter::connect(tape).map_err(|error| error.to_string())?;
                let source = source_of("desk record")?;
                desk.submit(DESK_SOURCE, &source.bytes())
                    .map_err(|error| format!("{error:?}"))?;
                println!(
                    "stated desk record's source: {}{}",
                    source.commit,
                    if source.clean { "" } else { " with changes" }
                );
                submitter = Some(desk);
            }
            let deadline = deadline_of(&live.run);
            for owed in owed {
                let Some(desk) = submitter.as_mut() else {
                    unreachable!("a submitter is connected above for every act owed");
                };
                let wanted = &owed.wanted;
                let instruction = Instruction {
                    follows: Opt::None,
                    act: Intent {
                        origin: text(&wanted.origin),
                        channel: text(&wanted.act.channel),
                        credential: match &wanted.credential {
                            Some(key) => Opt::Some { value: text(key) },
                            None => Opt::None,
                        },
                        connection: Connection {
                            server: text(&owed.connection.server),
                            ordinal: Mag::from_u64(owed.connection.ordinal),
                        },
                        frame: wanted.act.frame.clone(),
                    },
                    claim: Claim::Informs,
                    deadline: deadline.clone(),
                };
                let bytes = statement::bytes_of(&instruction_to(&instruction));
                desk.submit(INSTRUCTS_ON, &bytes)
                    .map_err(|error| format!("{error:?}"))?;
                live.carried.instructed(statement::identity(&bytes), &owed);
                instructed += 1;
                println!(
                    "instructed {} {} ({}) on {} #{}",
                    wanted.origin,
                    wanted.act.channel,
                    wanted.act.row,
                    owed.connection.server,
                    owed.connection.ordinal
                );
            }
        }
        thread::sleep(WAIT);
    }
}

fn record(tape: &Path, ready: Option<&Path>) -> ExitCode {
    match kept(tape, ready) {
        Ok(count) => {
            println!("the run stopped; {count} instructions given");
            ExitCode::SUCCESS
        }
        Err(why) => {
            eprintln!("desk record: {why}");
            ExitCode::FAILURE
        }
    }
}

/// What a channel's streams carried.
#[derive(Default)]
struct Carriage {
    streams: u64,
    received: u64,
    received_bytes: u64,
    sent: u64,
    sent_bytes: u64,
    /// How its streams ended, by why.
    ended: BTreeMap<String, u64>,
}

/// How many frames of each stream of a named origin are printed, and how many bytes of each.
const FRAMES: usize = 60;
const FRAME_BYTES: usize = 400;

/// Bytes as text, every byte that is not printable ASCII written as `\xNN`.
fn escaped(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::new();
    for byte in bytes.iter().take(FRAME_BYTES) {
        match byte {
            0x20..=0x7e => out.push(char::from(*byte)),
            other => {
                out.push_str("\\x");
                out.push(char::from(HEX[usize::from(other >> 4)]));
                out.push(char::from(HEX[usize::from(other & 0x0f)]));
            }
        }
    }
    if bytes.len() > FRAME_BYTES {
        out.push_str(" ... (");
        out.push_str(&bytes.len().to_string());
        out.push_str(" bytes)");
    }
    out
}

fn why_of(why: &Why) -> String {
    match why {
        Why::Desk => "by the desk".to_owned(),
        Why::Origin => "by the origin".to_owned(),
        Why::Failed(words) => format!("failed: {words}"),
    }
}

/// Tally every stream of the tape without the fold.
fn tallied(tape: &Path, origins: &[String]) -> Result<(), String> {
    let mut reader = Reader::open(tape);
    let mut records: u64 = 0;
    let mut by_channel: BTreeMap<(String, String), Carriage> = BTreeMap::new();
    let mut statements: BTreeMap<String, (u64, u64)> = BTreeMap::new();
    let mut opened: BTreeMap<StreamId, (String, String)> = BTreeMap::new();
    let mut shown: BTreeMap<StreamId, Vec<String>> = BTreeMap::new();
    let mut runs: Vec<String> = Vec::new();
    let end = loop {
        let record = match reader.next_item().map_err(|error| error.to_string())? {
            Next::Record(record) => record,
            Next::Marked { .. } => continue,
            Next::End(end) => break end,
        };
        records += 1;
        match &record.what {
            What::Began(run) => runs.push(format!(
                "run {} began: process {} on {} (boot {})",
                record.seq.0, run.process, run.host, run.boot
            )),
            What::Stopped { run, by } => runs.push(format!(
                "run {} stopped, said by run {}, at record {}",
                run.0 .0, by.0 .0, record.seq.0
            )),
            What::Opened(stream) => {
                let key = (stream.origin.clone(), stream.channel.clone());
                by_channel.entry(key.clone()).or_default().streams += 1;
                opened.insert(StreamId(record.seq), key);
                if origins.contains(&stream.origin) || origins.contains(&stream.channel) {
                    shown.insert(
                        StreamId(record.seq),
                        vec![format!(
                            "stream {} of run {}: {} {} over {} to {}",
                            record.seq.0,
                            stream.run.0 .0,
                            stream.origin,
                            stream.channel,
                            stream.transport,
                            stream.endpoint
                        )],
                    );
                }
            }
            What::Received { stream, frame } | What::Sent { stream, frame } => {
                let received = matches!(record.what, What::Received { .. });
                if let Some(of) = opened.get(stream).and_then(|key| by_channel.get_mut(key)) {
                    let bytes = u64::try_from(frame.bytes.len()).expect("a length fits 64 bits");
                    if received {
                        of.received += 1;
                        of.received_bytes += bytes;
                    } else {
                        of.sent += 1;
                        of.sent_bytes += bytes;
                    }
                }
                if let Some(lines) = shown.get_mut(stream) {
                    if lines.len() <= FRAMES {
                        let going = if received { "received" } else { "sent" };
                        lines.push(format!(
                            "  {going} kind {}: {}",
                            frame.kind,
                            escaped(&frame.bytes)
                        ));
                    }
                }
            }
            What::Ended { stream, why } => {
                if let Some(of) = opened.get(stream).and_then(|key| by_channel.get_mut(key)) {
                    *of.ended.entry(why_of(why)).or_insert(0) += 1;
                }
                if let Some(lines) = shown.get_mut(stream) {
                    lines.push(format!("  ended {}", why_of(why)));
                }
            }
            What::Stated { channel, bytes, .. } => {
                let of = statements.entry(channel.clone()).or_insert((0, 0));
                of.0 += 1;
                of.1 += u64::try_from(bytes.len()).expect("a length fits 64 bits");
            }
        }
    };
    println!("tape: {} ({end:?}), {records} records", tape.display());
    for run in &runs {
        println!("{run}");
    }
    let total: u64 = by_channel.values().map(|of| of.received_bytes).sum();
    let mut channels: Vec<(&(String, String), &Carriage)> = by_channel.iter().collect();
    channels.sort_by_key(|(_, of)| std::cmp::Reverse(of.received_bytes));
    println!("channels, most bytes received first ({total} bytes received in all):");
    for ((origin, channel), of) in channels {
        println!(
            "  {origin} {channel}: {} streams, {} received ({} bytes, {}), {} sent ({} bytes), ended {:?}",
            of.streams,
            of.received,
            of.received_bytes,
            percent(of.received_bytes, total),
            of.sent,
            of.sent_bytes,
            of.ended
        );
    }
    println!("statements, by channel:");
    for (channel, (count, bytes)) in &statements {
        println!("  {channel}: {count} ({bytes} bytes)");
    }
    for lines in shown.values() {
        for line in lines {
            println!("{line}");
        }
    }
    Ok(())
}

fn streams(tape: &Path, origins: &[String]) -> ExitCode {
    match tallied(tape, origins) {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("desk streams: {why}");
            ExitCode::FAILURE
        }
    }
}

/// Measure the sources and the reads owed by each venue-declared listing at a marked cut.
fn rulebooks(tape: &Path, after: &str) -> Result<(), String> {
    #[derive(Default)]
    struct Coverage {
        listed: usize,
        with_text: usize,
        documents: usize,
        named_sources_owed: usize,
        terms_owed: usize,
    }
    let after: u64 = after
        .parse()
        .map_err(|_| "expected a tape record count".to_owned())?;
    let mut desk = desk_at(tape)?;
    let cut = loop {
        match desk.next_mark().map_err(|why| why.to_string())? {
            Reached::Mark { cut, .. } if cut.next.0 >= after => break cut,
            Reached::Mark { .. } => {}
            Reached::End(end) => {
                return Err(format!("the tape reached {end:?} before record {after}"))
            }
        }
    };
    let corpus = Corpus::default();
    let mut venues: BTreeMap<Vec<u8>, Coverage> = BTreeMap::new();
    for book in Rulebook::listings(desk.view()) {
        let coverage = venues
            .entry(book.listing.agreement.id().registry().to_vec())
            .or_default();
        let scope = book.close(&corpus);
        coverage.listed += 1;
        coverage.with_text += usize::from(!scope.documents.is_empty());
        coverage.documents += scope.documents.len();
        coverage.named_sources_owed += usize::from(!scope.owed.is_empty());
        coverage.terms_owed += usize::from(!book.listing.wants.is_empty());
    }
    println!("{} records at {}", cut.next.0, cut.digest);
    for (
        venue,
        Coverage {
            listed,
            with_text,
            documents,
            named_sources_owed,
            terms_owed,
        },
    ) in venues
    {
        let venue = String::from_utf8_lossy(&venue);
        println!("{venue}: {listed} listings, {with_text} with {documents} inline documents, {named_sources_owed} owe named source versions, {terms_owed} owe term reads");
    }
    Ok(())
}

/// The stack of the thread that folds the tape, whose fold walks each tree it reads by calls as
/// deep as the tree is wide in places: a venue's page of thousands of listings overflows the main
/// thread's eight megabytes. Reserved, not used, until a tree needs it.
const STACK: usize = 1 << 30;

fn main() -> ExitCode {
    let folding = thread::Builder::new()
        .name("desk".to_owned())
        .stack_size(STACK)
        .spawn(run);
    match folding {
        Ok(thread) => match thread.join() {
            Ok(code) => code,
            Err(_) => {
                eprintln!("desk: the fold's thread panicked");
                ExitCode::FAILURE
            }
        },
        Err(error) => {
            eprintln!("desk: the fold's thread did not start: {error}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [word, tape] if word == "count" => count(Path::new(tape)),
        [word, tape] if word == "follow" => follow(Path::new(tape)),
        [word, tape] if word == "record" => record(Path::new(tape), None),
        [word, tape, flag, ready] if word == "record" && flag == "--ready" => {
            record(Path::new(tape), Some(Path::new(ready)))
        }
        [word, tape] if word == "books" => books(Path::new(tape)),
        [word, tape, after] if word == "rulebooks" => match rulebooks(Path::new(tape), after) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("desk rulebooks: {error}");
                ExitCode::FAILURE
            }
        },
        [word, rest @ ..] if word == "streams" && !rest.is_empty() => {
            // The desk's command puts the tape last, after the origins named.
            let (tape, origins) = rest.split_last().expect("the tape is named");
            streams(Path::new(tape), origins)
        }
        _ => {
            eprintln!(
                "usage: desk count <tape> | desk follow <tape> | desk record <tape> [--ready <file>] | desk books <tape> | desk rulebooks <tape> <records> | desk streams [origin or channel]... <tape>"
            );
            ExitCode::from(2)
        }
    }
}
