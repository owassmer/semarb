//! The desk as a program, over one tape.
//!
//! - `desk count <tape>` reads the tape through the desk's fold to where it stands now and prints
//!   what every record came to.
//! - `desk follow <tape>` follows the tape as it is written, printing that each time it has grown
//!   or where it stands has changed, until it is stopped. A tape whose writers have all stopped
//!   is taken up again by the next one (the custodian's next run), and a writer that has taken a
//!   tape may not yet have written its beginning, so nothing the tape holds says it is finished,
//!   and following never ends on its own.
//! - `desk record <tape>` instructs the reads and subscriptions the desk records the markets by,
//!   within every scope the custodian's live run states it carries, each to be committed within
//!   two minutes on that run's own clock. It waits for a live run that has stated its scopes.
//!
//! The catalog it reads by is the one the desk reads, `rows/compiled/full.json`, as it stood when
//! the program was built: a count is made under the catalog of the commit that built it. The
//! learned state is stepped as the desk steps it, from its untrained seed.

use std::path::Path;
use std::process::ExitCode;
use std::thread;
use std::time::Duration;

use desk::Desk;
use exact::evidence::{BootClock, Descriptions};
use exact::instruct::{instruction_to, Claim, Deadline, Instruction, Intent};
use exact::num::Mag;
use exact::opt::Opt;
use exact::terms::Terms;
use exact::text::Text;
use exact::view::{Desk as Channels, Gave, View, Writers};
use intake::count::{Count, Uses};
use intake::door::{INSTRUCTS_ON, SENDS_ON};
use intake::fold::{Fold, Took};
use intake::recording::{self, Act};
use intake::statement;
use latent::Latent;
use tape::directory::{Delivery, End, Reader};
use tape::record::{Run, What};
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

/// The custodian's live run: its name (the place of its beginning), the run it is, and every scope
/// it has stated it carries, an origin and the public identifier of a key or none.
struct Live {
    name: u64,
    run: Run,
    scopes: Vec<(String, Option<String>)>,
}

/// A reading of the tape that follows it as it is written, for the custodian's live run: one reader
/// and one fold, each record taken once.
struct Following {
    reader: Reader,
    fold: Fold,
    live: Option<Live>,
}

impl Following {
    fn of(tape: &Path) -> Result<Following, String> {
        Ok(Following {
            reader: Reader::open(tape),
            fold: Fold::of_catalog(CATALOG, view).map_err(|error| error.to_string())?,
            live: None,
        })
    }

    /// Read on to where the tape stands now: whether a run is live there and has stated a scope.
    fn read_on(&mut self) -> Result<bool, String> {
        loop {
            let delivered = match self
                .reader
                .next_delivered()
                .map_err(|error| error.to_string())?
            {
                Delivery::Record(delivered) => delivered,
                Delivery::Marked { .. } => continue,
                Delivery::End(_) => break,
            };
            match &delivered.record.what {
                What::Began(run) => {
                    self.live = Some(Live {
                        name: delivered.record.seq.0,
                        run: run.clone(),
                        scopes: Vec::new(),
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
            if let (
                Some(Live { scopes, .. }),
                Took::Gave {
                    gave: Gave::Holding { holding },
                    ..
                },
            ) = (&mut self.live, &took)
            {
                let credential = match &holding.credential {
                    Opt::Some { value } => Some(written(value)?),
                    Opt::None => None,
                };
                scopes.push((written(&holding.origin)?, credential));
            }
        }
        Ok(self
            .live
            .as_ref()
            .is_some_and(|live| !live.scopes.is_empty()))
    }
}

/// Instruct the acts the desk records the markets by, within the live run's scopes: how many.
fn instructed(tape: &Path) -> Result<usize, String> {
    let mut following = Following::of(tape)?;
    let Live { run, scopes, .. } = loop {
        if following.read_on()? {
            break following
                .live
                .take()
                .expect("a live run with scopes was found");
        }
        thread::sleep(WAIT);
    };
    let last = this_run::now().monotonic_ns + COMMIT_WITHIN_NS;
    let deadline = Deadline {
        clock: BootClock {
            host: text(&run.host),
            boot: text(&run.boot),
            clock: text(&run.monotonic_clock),
        },
        last: Mag::from_u64(last),
    };
    let mut desk = Submitter::connect(tape).map_err(|error| error.to_string())?;
    let mut count = 0;
    for (origin, credential) in scopes {
        let derived = recording::of(CATALOG, &origin, credential.is_some())
            .map_err(|error| error.to_string())?;
        println!(
            "{origin}: {} acts, {} reads left out",
            derived.acts.len(),
            derived.left_out.len()
        );
        for Act { channel, frame } in derived.acts {
            let instruction = Instruction {
                follows: Opt::None,
                act: Intent {
                    origin: text(&origin),
                    channel: text(&channel),
                    credential: match &credential {
                        Some(key) => Opt::Some { value: text(key) },
                        None => Opt::None,
                    },
                    frame,
                },
                claim: Claim::Informs,
                deadline: deadline.clone(),
            };
            let bytes = statement::bytes_of(&instruction_to(&instruction));
            desk.submit(INSTRUCTS_ON, &bytes)
                .map_err(|error| format!("{error:?}"))?;
            println!("instructed {origin} {channel}");
            count += 1;
        }
    }
    Ok(count)
}

fn record(tape: &Path) -> ExitCode {
    match instructed(tape) {
        Ok(count) => {
            println!("{count} acts instructed");
            ExitCode::SUCCESS
        }
        Err(why) => {
            eprintln!("desk record: {why}");
            ExitCode::FAILURE
        }
    }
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
        [word, tape] if word == "record" => record(Path::new(tape)),
        _ => {
            eprintln!("usage: desk count <tape> | desk follow <tape> | desk record <tape>");
            ExitCode::from(2)
        }
    }
}
