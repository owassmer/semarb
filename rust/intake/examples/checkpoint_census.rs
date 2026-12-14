//! What a tape's state holds of its listings at a kept checkpoint, by origin and series: the
//! listings declared through it, those still held (declared and not retired), the encoded bytes
//! of their latest parameters and their legs, and the listings that ended, with how many of
//! those retired and how many our records pin.
//!
//! `checkpoint_census STORE_DIR CUT` reads the store's ledger records through the newest
//! checkpoint at or before CUT, each listing's latest declaration with them, then resumes that
//! checkpoint (`intake::ops::resume_at`; a store that keeps every one, `ops_archive
//! --checkpoint-every`) for what ended and retired. A group is a listing's registry and, where
//! its code has one, the code up to its first `-` (a Kalshi series). Groups are printed by the
//! encoded bytes of the parameters held, largest first; then each group with ended listings that
//! neither retired nor are pinned by our records, which is where retirement waits.
use std::collections::{BTreeMap, HashMap};
use std::path::Path;

use exact::name::{Agreement, Scoped};
use intake::ops::LedgerReader;
use view::encoding::Encoded;
use view::{Event, LifecycleKind, Op};

/// The allocator capture folds with, so this tool's time and memory are capture's.
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Default)]
struct Group {
    declared: u64,
    held: u64,
    param_bytes: u64,
    legs: u64,
    ended: u64,
    retired: u64,
    pinned: u64,
}

fn group_of(registry: &[u8], code: &[u8]) -> String {
    let series = match code.iter().position(|&b| b == b'-') {
        Some(at) => &code[..at],
        None => &code[..0],
    };
    format!("{}:{}", String::from_utf8_lossy(registry), String::from_utf8_lossy(series))
}

fn main() -> Result<()> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [store, cut] = args.as_slice() else {
        return Err("usage: checkpoint_census STORE_DIR CUT".into());
    };
    let cut: u64 = cut.parse().map_err(|_| format!("{cut} is not a receipt"))?;
    let store = Path::new(store);
    let resumed = intake::ops::resume_at(store, None, cut)?.ok_or("no checkpoint at or before that receipt")?;
    let at = resumed.cut;
    let view = resumed.publisher.view();
    println!("checkpoint\t{at}");

    // Each listing's latest declaration through the checkpoint: its parameters' bytes and legs.
    let mut latest: HashMap<(Vec<u8>, Vec<u8>), (u64, u64)> = HashMap::new();
    let mut declarations: BTreeMap<String, u64> = BTreeMap::new();
    // Each parameter's encoded bytes across the declarations, by group and parameter name.
    let mut by_param: BTreeMap<(String, String), u64> = BTreeMap::new();
    let mut one = Vec::new();
    let mut ledger = LedgerReader::open(store)?;
    let mut bytes = Vec::new();
    while let Some((entry, _)) = ledger.next_entry()? {
        if entry.step.transition.cut > at {
            break;
        }
        for op in &entry.step.transition.ops {
            let Op::Apply { event: Event::ListingDeclared { listing, params, legs, .. }, .. } = op else { continue };
            let key = view::scoped_key(listing.id());
            let group = group_of(&key.0, &key.1);
            for param in params {
                one.clear();
                param.encode(&mut one);
                let (_, name) = view::scoped_key(param.quantity.id());
                *by_param.entry((group.clone(), String::from_utf8_lossy(&name).into_owned())).or_default() += u64::try_from(one.len())?;
            }
            *declarations.entry(group).or_default() += 1;
            bytes.clear();
            params.encode(&mut bytes);
            latest.insert(key, (u64::try_from(bytes.len())?, u64::try_from(legs.len())?));
        }
    }
    if let Some(why) = ledger.ended() {
        println!("ledger_stopped\t{why}");
    }

    let mut groups: BTreeMap<String, Group> = BTreeMap::new();
    for (name, count) in declarations {
        groups.entry(name).or_default().declared = count;
    }
    for ((registry, code), (param_bytes, legs)) in &latest {
        let agreement = Agreement::of(Scoped::of(registry, code));
        if view.is_retired(&agreement) {
            continue;
        }
        let group = groups.entry(group_of(registry, code)).or_default();
        group.held += 1;
        group.param_bytes += param_bytes;
        group.legs += legs;
    }
    // A listing ended by a final determination or a finalized lifecycle.
    let mut ended: BTreeMap<(Vec<u8>, Vec<u8>), Agreement> = BTreeMap::new();
    for (key, fix) in view.payout_fixes() {
        if !fix.preliminary {
            ended.insert(key.clone(), fix.listing.clone());
        }
    }
    for (key, records) in view.lifecycle_signals() {
        if let Some(record) = records.iter().find(|record| record.kind == LifecycleKind::Finalized) {
            ended.entry(key.clone()).or_insert_with(|| record.target.clone());
        }
    }
    for ((registry, code), agreement) in &ended {
        let group = groups.entry(group_of(registry, code)).or_default();
        group.ended += 1;
        if view.is_retired(agreement) {
            group.retired += 1;
        }
        if view.is_pinned(agreement) {
            group.pinned += 1;
        }
    }

    let line = |name: &str, g: &Group| {
        format!(
            "{name}\tdeclared={}\theld={}\tparam_bytes={}\tlegs={}\tended={}\tretired={}\tpinned={}",
            g.declared, g.held, g.param_bytes, g.legs, g.ended, g.retired, g.pinned
        )
    };
    let mut total = Group::default();
    for g in groups.values() {
        total.declared += g.declared;
        total.held += g.held;
        total.param_bytes += g.param_bytes;
        total.legs += g.legs;
        total.ended += g.ended;
        total.retired += g.retired;
        total.pinned += g.pinned;
    }
    println!("{}", line("total", &total));
    let mut ranked: Vec<(&String, &Group)> = groups.iter().collect();
    ranked.sort_by(|a, b| b.1.param_bytes.cmp(&a.1.param_bytes).then(b.1.ended.cmp(&a.1.ended)));
    for (name, g) in ranked.iter().take(25) {
        println!("{}", line(name, g));
    }
    // What the largest group's declarations hold, parameter by parameter.
    if let Some((largest, _)) = ranked.first() {
        let mut params: Vec<(&String, &u64)> = by_param.iter().filter(|((group, _), _)| group == *largest).map(|((_, name), bytes)| (name, bytes)).collect();
        params.sort_by(|a, b| b.1.cmp(a.1));
        for (name, bytes) in params.iter().take(20) {
            println!("param\t{largest}\t{name}\t{bytes}");
        }
    }
    for (name, g) in &groups {
        // Ended and neither retired nor pinned by our records: waiting for its origin's history.
        if g.retired + g.pinned < g.ended {
            println!("not_retired\t{name}\tended={}\tretired={}\tpinned={}", g.ended, g.retired, g.pinned);
        }
    }
    // Lifecycle records that restate the one before them from the same origin: the same kind,
    // detail and effective instant, nothing new.
    let (mut records, mut restated) = (0u64, 0u64);
    for history in view.lifecycle_signals().values() {
        for (index, record) in history.iter().enumerate() {
            records += 1;
            let before = history[..index].iter().rev().find(|earlier| earlier.origin == record.origin);
            if before.is_some_and(|before| {
                before.kind == record.kind && before.detail == record.detail && before.effective_at == record.effective_at
            }) {
                restated += 1;
            }
        }
    }
    println!("lifecycle\trecords={records}\trestated={restated}");
    let census: Vec<String> = view.census().into_iter().map(|(name, count)| format!("{name}={count}")).collect();
    println!("census\t{}", census.join("\t"));
    Ok(())
}
