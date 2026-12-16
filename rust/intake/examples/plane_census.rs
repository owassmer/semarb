//! What one plane's ops store holds and why it is the size it is: every stored step by the
//! binding that stated it, every op and event by kind with its encoded bytes, and the census of
//! the state at the store's newest checkpoint (`View::census`).
//!
//!     plane_census STORE_DIR
//!
//! A live store is pruned to its newest checkpoint: the steps read are the ones after it.
//!
//! `STORE_DIR` is a plane's store (`<tape>/ops/<identity>/<plane>`). Lines are tab-separated:
//! `steps` (count, first and last cut), `stated` (origin and grammar, steps, encoded op bytes),
//! `op` and `event` (kind, count, encoded bytes), largest first, then `state` (map, size).
use std::collections::BTreeMap;
use std::path::Path;

use intake::ops::resume_at;
use view::encoding::Encoded;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// A value's kind: its Debug spelling up to the first character that cannot be in a name.
fn kind(debug: &str) -> String {
    debug.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect()
}

/// An encoded enum's variant: its first byte, in declaration order.
fn tag(bytes: &[u8]) -> String {
    match bytes.first() {
        Some(byte) => byte.to_string(),
        None => "-".to_owned(),
    }
}

fn largest(map: BTreeMap<String, (u64, u64)>) -> Vec<(String, (u64, u64))> {
    let mut rows: Vec<_> = map.into_iter().collect();
    rows.sort_by_key(|(_, (_, bytes))| std::cmp::Reverse(*bytes));
    rows
}

fn main() -> Result<()> {
    let dir = std::env::args().nth(1).ok_or("usage: plane_census STORE_DIR")?;
    let dir = Path::new(&dir);
    // A live store keeps only what follows its newest checkpoint: read that, and the state there.
    let resumed = resume_at(dir, None, u64::MAX)?.ok_or("the store holds no checkpoint")?;
    println!("checkpoint\t{}", resumed.cut);
    for (map, size) in resumed.publisher.fold().view().census() {
        println!("state\t{map}\t{size}");
    }
    let mut steps = resumed.steps;
    let (mut count, mut first, mut last) = (0_u64, None, None);
    let mut stated: BTreeMap<String, (u64, u64)> = BTreeMap::new();
    let mut ops: BTreeMap<String, (u64, u64)> = BTreeMap::new();
    let mut events: BTreeMap<String, (u64, u64)> = BTreeMap::new();
    while let Some(published) = steps.next_step()? {
        let step = published.step;
        count += 1;
        first.get_or_insert(step.transition.cut);
        last = Some(step.transition.cut);
        let by = match &step.stated_by {
            Some(by) => format!("{}\t{}", by.origin, by.grammar),
            None => format!("{}\t-", kind(&format!("{:?}", step.receipt))),
        };
        let mut step_bytes = 0_u64;
        for op in &step.transition.ops {
            let mut bytes = Vec::new();
            op.encode(&mut bytes);
            let size = u64::try_from(bytes.len())?;
            step_bytes += size;
            let entry = ops.entry(format!("op#{}", tag(&bytes))).or_default();
            entry.0 += 1;
            entry.1 += size;
            if let Some(event) = op.event() {
                let mut own = Vec::new();
                event.encode(&mut own);
                let entry = events.entry(format!("event#{}", tag(&own))).or_default();
                entry.0 += 1;
                entry.1 += size;
            }
        }
        let entry = stated.entry(by).or_default();
        entry.0 += 1;
        entry.1 += step_bytes;
    }
    let cut = |at: Option<u64>| match at {
        Some(cut) => cut.to_string(),
        None => "-".to_owned(),
    };
    println!("steps\t{count}\tfirst\t{}\tlast\t{}", cut(first), cut(last));
    if let Some(why) = steps.ended() {
        println!("ended\t{why}");
    }
    for (by, (n, bytes)) in largest(stated) {
        println!("stated\t{by}\t{n}\t{bytes}");
    }
    for (name, (n, bytes)) in largest(ops) {
        println!("op\t{name}\t{n}\t{bytes}");
    }
    for (name, (n, bytes)) in largest(events) {
        println!("event\t{name}\t{n}\t{bytes}");
    }
    Ok(())
}
