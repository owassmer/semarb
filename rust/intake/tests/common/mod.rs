//! What intake's tests share: a directory of a test's own, a test's clock and its run, the
//! catalogs, a desk's view, the desk's instruction to fetch, a tape's deliveries, and a fold of
//! them.

#![allow(
    dead_code,
    reason = "each test file of the crate uses its own part of what is shared"
)]

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::time::Duration;

use codec::rows_description::LoadedCatalog;
use exact::evidence::BootClock;
use exact::instruct::instruction_from;
use exact::num::Mag;
use exact::text::Text;
use exact::tree::Node;
use exact::view::{writers, Desk, View};
use intake::count::{Count, FlowName, Going};
use intake::door::{Door, INSTRUCTS_ON, SENDS_ON};
use intake::fold::Fold;
use tape::directory::{Delivered, Delivery, Reader};
use tape::receipt::{Clock, Settings};
use tape::record::{Digest, Run, Stamp};

/// A directory of this test's own, empty.
pub fn scratch(name: &str) -> PathBuf {
    let directory =
        std::env::temp_dir().join(format!("semarb-intake-{}-{name}", std::process::id()));
    if directory.try_exists().unwrap() {
        fs::remove_dir_all(&directory).unwrap();
    }
    directory
}

/// A clock that moves on by a microsecond each time it is read, on both of its readings.
pub fn clock() -> Clock {
    let ticks = Arc::new(AtomicU64::new(0));
    Arc::new(move || {
        let tick = ticks.fetch_add(1, Ordering::SeqCst);
        Stamp {
            wall_ns: 1_800_000_000_000_000_000 + tick * 1_000,
            monotonic_ns: 5_000_000 + tick * 1_000,
        }
    })
}

pub fn run() -> Run {
    Run {
        process: u64::from(std::process::id()),
        monotonic_clock: "a test's clock".to_owned(),
        host: "host".to_owned(),
        boot: "boot".to_owned(),
        binary: Digest::of(b"a test"),
    }
}

/// This test's writer, on a boot of its host.
pub fn run_on(boot: &str) -> Run {
    Run {
        boot: boot.to_owned(),
        ..run()
    }
}

/// The clock this test's run names, by its host, its boot and the clock's name.
pub fn the_run_s_clock() -> BootClock {
    BootClock {
        host: Text::from_bytes(b"host"),
        boot: Text::from_bytes(b"boot"),
        clock: Text::from_bytes(b"a test's clock"),
    }
}

pub fn settings() -> Settings {
    Settings {
        level: 3,
        segment_bytes: 256 << 10,
        mark_every: Duration::from_millis(20),
        hold_bytes: 64 << 20,
        feeds: 0,
    }
}

/// The catalog the desk reads, as committed: the publishers' schemas, with the departures their
/// own captured messages prove.
pub fn full() -> Vec<u8> {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../rows/compiled/full.json");
    fs::read(path).unwrap()
}

/// The publishers' schemas alone, as compiled: the measure of how faithful their documents are.
pub fn pure() -> Vec<u8> {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../rows/compiled/pure.json");
    fs::read(path).unwrap()
}

pub fn catalog(bytes: &[u8]) -> LoadedCatalog {
    LoadedCatalog::from_json_bytes(bytes).unwrap()
}

/// The view of the empty prefix of a desk whose channels are the door's.
pub fn desk_view(bytes: &[u8]) -> View {
    let desk = Desk {
        instructs_on: Text::from_bytes(INSTRUCTS_ON.as_bytes()),
        sends_on: Text::from_bytes(SENDS_ON.as_bytes()),
    };
    View::of_desk(
        catalog(bytes).into_descriptions(),
        writers(Vec::new()).unwrap(),
        desk,
    )
    .unwrap()
}

/// The flow the desk's processes state on a channel of their own.
pub fn stated_on(channel: &str) -> FlowName {
    FlowName {
        going: Going::Stated,
        origin: String::new(),
        channel: channel.to_owned(),
    }
}

/// The desk's instruction to fetch at a cost of at most 0 USD, resting on the law of work that
/// costs nothing, to be committed by reading `last` of the test's clock on a boot of its host. A
/// name is the kernel's to make, so the desk states an instruction in the kernel's form, as the
/// tree it is; the kernel reads this one back with that deadline.
pub fn a_fetch(boot: &str, last: u64) -> Node {
    let number = |digits: &str| Node::Number {
        bytes: Text::from_bytes(digits.as_bytes()),
    };
    let text = |written: &str| Node::Text {
        bytes: Text::from_bytes(written.as_bytes()),
    };
    let array = |items: Vec<Node>| Node::Array { items };
    let tree = array(vec![
        array(vec![number("0")]),
        array(vec![
            number("4"),
            number("0"),
            array(vec![text("iso4217"), text("USD")]),
            array(vec![number("0"), number("1")]),
        ]),
        array(vec![number("0")]),
        array(vec![
            array(vec![text("host"), text(boot), text("a test's clock")]),
            number(&last.to_string()),
        ]),
    ]);
    assert!(instruction_from(&tree).is_some_and(|read| read.deadline.last == Mag::from_u64(last)));
    tree
}

/// Every record a tape's reader delivers now, in its order.
pub fn deliveries(directory: &Path) -> Vec<Delivered> {
    let mut reader = Reader::open(directory);
    let mut out = Vec::new();
    loop {
        match reader.next_delivered().unwrap() {
            Delivery::Record(delivered) => out.push(delivered),
            Delivery::Marked { .. } => {}
            Delivery::End(_) => return out,
        }
    }
}

/// Records given to a fold from a desk's view of the empty prefix, each filed as it is taken: the
/// fold after the last, and the count.
pub fn folded<'a>(bytes: &[u8], records: impl IntoIterator<Item = &'a Delivered>) -> (Fold, Count) {
    let mut fold = Fold::new(Door::new(catalog(bytes)), desk_view(bytes));
    let mut count = Count::default();
    for delivered in records {
        count.took(&fold.take(delivered).unwrap());
    }
    (fold, count)
}
