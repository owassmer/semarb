//! What a tape's ops store holds, read back through `intake::ops::Steps` the way every reader of
//! history reads it: which store this build reads, and every store it passes over with why; how
//! many steps it read, from which cut through which, and why it stopped before the store's end if
//! it did; how many steps are public and how many carry a reading failure; which bindings stated
//! them; and the events a reader of history takes, by kind, all of them and the public ones.
//!
//! `ops_steps TAPE_DIR...` prints, for each tape, tab-separated lines:
//! - `tape`, then `passed` for every store passed over, then `store` (or `store -` where none is
//!   read);
//! - `steps`, with the count, the public count, the count carrying a reading failure, the first
//!   and the last cut;
//! - `ended` where reading stopped before the store's end;
//! - `stated` for each binding (origin and channel grammar) with its count of steps;
//! - `events`, the count of every event, then one `event` line per kind a reader of history takes,
//!   with its count and its public count.
use std::collections::BTreeMap;
use std::path::Path;

use intake::ops::Steps;
use view::Event;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// The kinds of event a reader of history takes from a step, by name.
fn kind(event: &Event) -> Option<&'static str> {
    if matches!(event, Event::ListingDeclared { .. }) {
        return Some("listing declared");
    }
    if matches!(event, Event::AgreementTerms { .. }) {
        return Some("agreement terms");
    }
    if matches!(event, Event::Determination { .. }) {
        return Some("determination");
    }
    if matches!(event, Event::SettlementFinalized { .. }) {
        return Some("settlement finalized");
    }
    if matches!(event, Event::SourceServed { .. }) {
        return Some("source served");
    }
    if matches!(event, Event::VenueTermDeclared(..)) {
        return Some("venue term declared");
    }
    None
}

/// What one tape's store holds.
#[derive(Default)]
struct Held {
    steps: u64,
    public: u64,
    failed: u64,
    first: Option<u64>,
    last: Option<u64>,
    stated: BTreeMap<String, u64>,
    events: u64,
    kinds: BTreeMap<&'static str, (u64, u64)>,
}

fn report(tape: &Path) -> Result<()> {
    println!("tape\t{}", tape.display());
    let found = Steps::open(tape)?;
    for (dir, why) in &found.passed {
        println!("passed\t{}\t{why}", dir.display());
    }
    let Some(mut steps) = found.steps else {
        println!("store\t-");
        return Ok(());
    };
    println!("store\t{}", steps.dir().display());
    let mut held = Held::default();
    while let Some(published) = steps.next_step()? {
        let step = published.step;
        held.steps += 1;
        if step.public {
            held.public += 1;
        }
        if step.decode_error.is_some() {
            held.failed += 1;
        }
        held.first.get_or_insert(step.transition.cut);
        held.last = Some(step.transition.cut);
        if let Some(by) = &step.stated_by {
            *held.stated.entry(format!("{}\t{}", by.origin, by.grammar)).or_default() += 1;
        }
        for event in step.transition.events() {
            held.events += 1;
            if let Some(name) = kind(event) {
                let counted = held.kinds.entry(name).or_default();
                counted.0 += 1;
                if step.public {
                    counted.1 += 1;
                }
            }
        }
    }
    let cut = |at: Option<u64>| match at {
        Some(cut) => cut.to_string(),
        None => "-".to_owned(),
    };
    println!(
        "steps\t{}\tpublic\t{}\tfailed\t{}\tfirst\t{}\tlast\t{}",
        held.steps,
        held.public,
        held.failed,
        cut(held.first),
        cut(held.last)
    );
    if let Some(why) = steps.ended() {
        println!("ended\t{why}");
    }
    for (by, count) in &held.stated {
        println!("stated\t{by}\t{count}");
    }
    println!("events\t{}", held.events);
    for (name, (count, public)) in &held.kinds {
        println!("event\t{name}\t{count}\tpublic\t{public}");
    }
    Ok(())
}

fn main() -> Result<()> {
    let tapes: Vec<String> = std::env::args().skip(1).collect();
    if tapes.is_empty() {
        return Err("usage: ops_steps TAPE_DIR...".into());
    }
    for tape in &tapes {
        report(Path::new(tape))?;
    }
    Ok(())
}
