//! The desk as a program, over one tape.
//!
//! - `desk count <tape>` reads the tape through the desk's fold to where it stands now and prints
//!   what every record came to.
//! - `desk follow <tape>` follows the tape as it is written, printing that each time it has grown
//!   or where it stands has changed, until it is stopped. A tape whose writers have all stopped
//!   is taken up again by the next one (the custodian's next run), and a writer that has taken a
//!   tape may not yet have written its beginning, so nothing the tape holds says it is finished,
//!   and following never ends on its own.
//!
//! The catalog it reads by is the one the desk reads, `rows/compiled/full.json`, as it stood when
//! the program was built: a count is made under the catalog of the commit that built it. The
//! learned state is stepped as the desk steps it, from its untrained seed.

use std::path::Path;
use std::process::ExitCode;
use std::time::Duration;

use desk::Desk;
use exact::evidence::Descriptions;
use exact::terms::Terms;
use exact::text::Text;
use exact::view::{writers, Desk as Channels, View};
use intake::count::{Count, Uses};
use intake::door::{INSTRUCTS_ON, SENDS_ON};
use intake::fold::Fold;
use latent::Latent;
use tape::directory::End;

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

/// The view of the empty prefix of the desk, under the catalog's descriptions and terms, whose
/// channels are the door's.
fn view(descriptions: Descriptions, terms: Terms) -> View {
    let channels = Channels {
        instructs_on: Text::from_bytes(INSTRUCTS_ON.as_bytes()),
        sends_on: Text::from_bytes(SENDS_ON.as_bytes()),
    };
    let writers = writers(Vec::new()).expect("no writer stated is a table of writers");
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

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [word, tape] if word == "count" => count(Path::new(tape)),
        [word, tape] if word == "follow" => follow(Path::new(tape)),
        _ => {
            eprintln!("usage: desk count <tape> | desk follow <tape>");
            ExitCode::from(2)
        }
    }
}
