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
use exact::instruct::{
    custody_to, instruction_from, instruction_to, Claim, Custody, Deadline, Holding, Instruction,
    Intent,
};
use exact::num::Mag;
use exact::opt::Opt;
use exact::text::Text;
use exact::tree::{Member, Node};
use exact::view::{writers, Desk, View};
use intake::count::{Count, FlowName, Going};
use intake::door::{Door, INSTRUCTS_ON, SENDS_ON};
use intake::fold::Fold;
use intake::statement;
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

/// PMUS's origin, and the channel its balances are read on.
pub const PMUS: &str = "polymarket-us";
pub const BALANCES: &str = "api.polymarket.us/v1/account/balances";

/// The row of what the desk sends on PMUS's balances: the request of its portfolio document's
/// `AccountService_GetAccountBalances`.
const BALANCES_REQUEST: &str = "pmus_portfolio_openapi.AccountService_GetAccountBalances.request";

/// The public identifier of the key the test's reads go under.
pub const KEY: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

/// The public identifier of a key no run of the test's states it holds.
pub const ANOTHER_KEY: &str = "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210";

/// The custodian's statement that its run carries PMUS under a key: the bytes it states on its
/// channel.
pub fn carrying(key: &str) -> Vec<u8> {
    let holding = Custody::Holding {
        holding: Holding {
            origin: Text::from_bytes(PMUS.as_bytes()),
            credential: Opt::Some {
                value: Text::from_bytes(key.as_bytes()),
            },
        },
    };
    statement::bytes_of(&custody_to(&holding))
}

/// The catalog the desk reads, as committed (the publishers' schemas, with the departures their
/// own captured messages prove), with PMUS's balances read stated as the compiler will state
/// every operation (`with_the_balances_read`).
pub fn full() -> Vec<u8> {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../rows/compiled/full.json");
    with_the_balances_read(&fs::read(path).unwrap())
}

/// A catalog with PMUS's balances read stated as the compiler will state it, until it emits
/// them: the request row holds `record` as the place framing writes, which no act holds, and says
/// what its frames ask, the balances step of PMUS's request and reply, for the account the
/// signing key acts for; and the terms say that step only informs, and put PMUS's request protocol
/// under a schedule with no pay term on the step, so it costs nothing by closure. Each passage
/// cited is the operation's own document, standing in for the passages the compiler will cite.
pub fn with_the_balances_read(bytes: &[u8]) -> Vec<u8> {
    let mut catalog: serde_json::Value = serde_json::from_slice(bytes).unwrap();
    let protocol = serde_json::json!({"registry": "protocol", "code": "polymarket-us request"});
    let step = serde_json::json!({
        "registry": "polymarket-us request",
        "code": "AccountService_GetAccountBalances"
    });
    let passage = {
        let rows = catalog["rows"].as_array_mut().unwrap();
        let row = rows
            .iter_mut()
            .find(|row| row["rowId"]["code"] == BALANCES_REQUEST)
            .expect("the catalog describes what the desk sends on PMUS's balances");
        let members = row["group"]["shape"]["members"].as_array_mut().unwrap();
        let record = members
            .iter_mut()
            .find(|member| member["key"] == "record")
            .expect("a sent request holds the record of its first part");
        *record = serde_json::json!({
            "kind": "carries",
            "key": "record",
            "coordinate": {"kind": "record"}
        });
        row["request"] = serde_json::json!({
            "protocol": protocol,
            "step": step,
            "account": {"kind": "credential", "registry": "polymarket-us credential"},
            "listing": null,
            "interest": null,
            "side": null,
            "fields": []
        });
        let cited = &row["passages"][0];
        serde_json::json!({
            "source": cited["version"]["source"],
            "version": cited["version"]["digest"],
            "span": cited["span"]
        })
    };
    catalog["terms"] = serde_json::json!({
        "protocols": [{
            "protocol": protocol,
            "states": [{"code": "answered", "terminal": true}],
            "steps": [{
                "step": step,
                "from": null,
                "to": "answered",
                "effect": {"kind": "informs"},
                "passages": [passage]
            }],
            "passages": [passage]
        }],
        "schedules": [{"protocols": [protocol], "passages": [passage]}],
        "pay": []
    });
    serde_json::to_vec(&catalog).unwrap()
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
    let (descriptions, terms) = catalog(bytes).into_descriptions_and_terms();
    View::of_desk(descriptions, writers(Vec::new()).unwrap(), terms, desk).unwrap()
}

/// The flow the desk's processes state on a channel of their own.
pub fn stated_on(channel: &str) -> FlowName {
    FlowName {
        going: Going::Stated,
        origin: String::new(),
        channel: channel.to_owned(),
    }
}

/// The desk's instruction to read PMUS's balances under the test's key, resting on the law that a
/// step which only informs, and which the origin's terms charge nothing for, may be taken; to be
/// committed by reading `last` of the test's clock on a boot of its host. The desk states it as
/// the kernel writes an instruction, and the kernel reads it back as it was.
pub fn a_fetch(boot: &str, last: u64) -> Node {
    a_fetch_under(boot, last, KEY)
}

/// The same read, under a key named by its public identifier.
pub fn a_fetch_under(boot: &str, last: u64, key: &str) -> Node {
    let text = |written: &str| Text::from_bytes(written.as_bytes());
    let token = |written: &str| Node::Text {
        bytes: text(written),
    };
    let member = |key: &str, value: Node| Member {
        key: text(key),
        value,
    };
    let frame = Node::Object {
        members: vec![
            member("method", token("GET")),
            member(
                "path",
                Node::Array {
                    items: vec![token("v1"), token("account"), token("balances")],
                },
            ),
            member(
                "query",
                Node::Object {
                    members: Vec::new(),
                },
            ),
        ],
    };
    let instruction = Instruction {
        follows: Opt::None,
        act: Intent {
            origin: text(PMUS),
            channel: text(BALANCES),
            credential: Opt::Some { value: text(key) },
            frame,
        },
        claim: Claim::Informs,
        deadline: Deadline {
            clock: BootClock {
                host: text("host"),
                boot: text(boot),
                clock: text("a test's clock"),
            },
            last: Mag::from_u64(last),
        },
    };
    let tree = instruction_to(&instruction);
    assert!(instruction_from(&tree).is_some_and(|read| read == instruction));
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
