//! The listings a plane store's newest checkpoint holds, counted by the namespace of their
//! agreement, with how many of each are pinned: the measure of what a reader that keeps only
//! the listings it can trade would hold.
//!
//!     plane_listings STORE_DIR
use std::collections::BTreeMap;
use std::path::Path;

fn main() -> Result<(), String> {
    let dir = std::env::args().nth(1).ok_or("plane_listings STORE_DIR")?;
    let started = std::time::Instant::now();
    let resumed = intake::ops::resume_at(Path::new(&dir), None, u64::MAX)
        .map_err(|e| format!("{e:?}"))?
        .ok_or("the store holds no checkpoint")?;
    let cut = resumed.cut;
    let view = resumed.publisher.into_folded().view;
    let opened = started.elapsed();
    let mut by: BTreeMap<String, (u64, u64)> = BTreeMap::new();
    for listing in view.resolved_listings() {
        let key = view::scoped_key(listing.agreement.id());
        let entry = by.entry(String::from_utf8_lossy(&key.0).into_owned()).or_default();
        entry.0 += 1;
        if view.is_pinned(&listing.agreement) {
            entry.1 += 1;
        }
    }
    println!("checkpoint {cut} opened in {:.1}s", opened.as_secs_f64());
    let mut rows: Vec<_> = by.into_iter().collect();
    rows.sort_by_key(|row| std::cmp::Reverse(row.1 .0));
    for (namespace, (listings, pinned)) in rows {
        println!("{listings}\t{pinned}\t{namespace}");
    }
    for (name, count) in view.census() {
        if count > 0 {
            println!("census\t{name}\t{count}");
        }
    }
    Ok(())
}
