//! Historical diagnostic for the ordinary scalar projection of the order grammar.
//! The settlement instrument over recorded Kalshi market pages: every page decoded by `codec`,
//! folded into a `View`, every fix held against the reader's program in the exact kernel
//! (`reading::validation`).
//!
//! Usage: `d4_kalshi OUT_DIR PAGE_DIR [PAGE_DIR ...]`
//!
//! Each `*.json.gz` under a PAGE_DIR is one `GET /markets` reply as Kalshi served it. Pages are
//! independent, so each is folded alone and the work runs in parallel at constant memory per
//! page. OUT_DIR receives `summary.json` (every count, every page error, every structure's
//! verdicts) and `departs.jsonl` (each fix the program departs from, whole).

use std::collections::BTreeMap;
use std::fs;
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use codec::declared_frame;
use codec::gzip::decode_gzip;
use exact::num::Q;
use exact::schema::ParamValue;
use reading::corpus::Corpus;
use reading::rules::listing_program;
use reading::validation::{judge, Verdict};
use serde_json::{json, Value};
use view::{Listing, Stamp, View};

#[derive(Default, Clone)]
struct Counts {
    fixes: u64,
    preliminary: u64,
    finalized_unpaid: u64,
    undeclared: u64,
    uncompiled: u64,
    stated_no_number: u64,
    reproduced: u64,
    departs: u64,
}

impl Counts {
    fn add(&mut self, other: &Counts) {
        self.fixes += other.fixes;
        self.preliminary += other.preliminary;
        self.finalized_unpaid += other.finalized_unpaid;
        self.undeclared += other.undeclared;
        self.uncompiled += other.uncompiled;
        self.stated_no_number += other.stated_no_number;
        self.reproduced += other.reproduced;
        self.departs += other.departs;
    }

    fn json(&self) -> Value {
        json!({
            "fixes": self.fixes,
            "preliminary": self.preliminary,
            "finalized_unpaid": self.finalized_unpaid,
            "undeclared": self.undeclared,
            "uncompiled": self.uncompiled,
            "stated_no_number": self.stated_no_number,
            "reproduced": self.reproduced,
            "departs": self.departs,
        })
    }
}

#[derive(Default)]
struct Tally {
    pages: u64,
    markets: u64,
    page_errors: Vec<(String, String)>,
    /// Pages where the listings judged differ from the markets the page holds: (page, markets,
    /// judged).
    unreconciled: Vec<(String, u64, u64)>,
    total: Counts,
    by_structure: BTreeMap<String, Counts>,
}

fn term_text(listing: &Listing, field: &[u8]) -> Option<String> {
    listing.params.iter().find_map(|param| {
        let id = param.quantity.id();
        if id.registry() != b"term" || id.code() != field {
            return None;
        }
        match &param.value {
            ParamValue::Quantity { quantity } => {
                Some(String::from_utf8_lossy(quantity.id().code()).into_owned())
            }
            ParamValue::Inline { text, .. } => {
                Some(String::from_utf8_lossy(text.bytes()).into_owned())
            }
            ParamValue::Scalar { .. }
            | ParamValue::Instant { .. }
            | ParamValue::Asset { .. }
            | ParamValue::Flag { .. }
            | ParamValue::Legs { .. }
            | ParamValue::Agreement { .. }
            | ParamValue::Source { .. } => None,
        }
    })
}

/// The venue's own structured declaration of a listing's shape, the key the counts are kept by:
/// its market type, strike type and settlement bounds, each `null` where the venue states none.
fn structure(listing: Option<&Listing>) -> String {
    match listing {
        None => json!("undeclared").to_string(),
        Some(listing) => json!([
            term_text(listing, b"market type"),
            term_text(listing, b"strike type"),
            term_text(listing, b"settlement bounds"),
        ])
        .to_string(),
    }
}

fn sign(value: &Q) -> &'static str {
    if value.is_zero() {
        "0"
    } else if value.is_positive() {
        "positive"
    } else {
        "negative"
    }
}

/// The page's events, and the count of market records the page holds as served.
fn read_page(path: &Path) -> Result<(Vec<view::Event>, u64), String> {
    let packed = fs::read(path).map_err(|e| e.to_string())?;
    let bytes = decode_gzip(&packed).map_err(|e| e.0)?;
    let served: Value = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
    let markets = served["markets"]
        .as_array()
        .ok_or("the page holds no markets array")?
        .len();
    let events =
        declared_frame("kalshi", "rest/markets", "", 0, &bytes).map_err(|e| e.to_string())?;
    Ok((events, u64::try_from(markets).map_err(|e| e.to_string())?))
}

fn page(path: &Path, departs: &Mutex<BufWriter<fs::File>>) -> Result<Tally, String> {
    let (events, markets) = read_page(path)?;
    let mut view = View::new();
    for (at, event) in events.iter().enumerate() {
        let cut = u64::try_from(at).map_err(|e| e.to_string())?;
        view.apply(
            cut,
            Stamp {
                wall_ns: cut,
                monotonic_ns: cut,
            },
            event,
        );
    }
    let corpus = Corpus::default();
    let mut tally = Tally {
        pages: 1,
        markets,
        ..Tally::default()
    };
    let mut lines = Vec::new();
    judge(
        &view,
        &corpus,
        listing_program,
        |settled, listing, verdict| {
            let mut one = Counts {
                fixes: 1,
                ..Counts::default()
            };
            match &verdict {
                Verdict::Preliminary => one.preliminary = 1,
                Verdict::FinalizedUnpaid => one.finalized_unpaid = 1,
                Verdict::Undeclared => one.undeclared = 1,
                Verdict::Uncompiled => one.uncompiled = 1,
                Verdict::StatedNoNumber => one.stated_no_number = 1,
                Verdict::Reproduced => one.reproduced = 1,
                Verdict::Departs { paid } => {
                    one.departs = 1;
                    lines.push(json!({
                    "listing": String::from_utf8_lossy(settled.listing.id().code()),
                    "page": path.display().to_string(),
                    "result": settled.fix.map(|fix| fix.label.clone()),
                    "fix": settled.fix.map(|fix| sign(&fix.value)),
                    "paid": paid.as_ref().map(sign),
                    "stated": settled.fix.and_then(|fix| fix.stated_underlying.as_ref().map(|s| s.text.clone())),
                    "rules_primary": listing.and_then(|l| term_text(l, b"primary rules")),
                    "structure": structure(listing),
                }));
                }
            }
            tally.total.add(&one);
            tally
                .by_structure
                .entry(structure(listing))
                .or_default()
                .add(&one);
        },
    );
    if tally.total.fixes != markets {
        tally
            .unreconciled
            .push((path.display().to_string(), markets, tally.total.fixes));
    }
    if !lines.is_empty() {
        let mut out = departs.lock().map_err(|_| "departs writer poisoned")?;
        for line in lines {
            writeln!(out, "{line}").map_err(|e| e.to_string())?;
        }
    }
    Ok(tally)
}

fn pages_under(dirs: &[PathBuf]) -> Result<Vec<PathBuf>, String> {
    let mut all = Vec::new();
    for dir in dirs {
        for entry in fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
            let path = entry.map_err(|e| e.to_string())?.path();
            let packed = path.extension() == Some("gz".as_ref());
            let json = path
                .file_stem()
                .and_then(|stem| Path::new(stem).extension())
                == Some("json".as_ref());
            if packed && json {
                all.push(path);
            }
        }
    }
    all.sort();
    Ok(all)
}

fn main() -> Result<(), String> {
    let args: Vec<PathBuf> = std::env::args_os().skip(1).map(PathBuf::from).collect();
    let [out, dirs @ ..] = args.as_slice() else {
        return Err("usage: d4_kalshi OUT_DIR PAGE_DIR [PAGE_DIR ...]".to_owned());
    };
    if dirs.is_empty() {
        return Err("usage: d4_kalshi OUT_DIR PAGE_DIR [PAGE_DIR ...]".to_owned());
    }
    fs::create_dir_all(out).map_err(|e| e.to_string())?;
    let files = pages_under(dirs)?;
    let departs = Mutex::new(BufWriter::new(
        fs::File::create(out.join("departs.jsonl")).map_err(|e| e.to_string())?,
    ));
    let workers = std::thread::available_parallelism()
        .map_err(|e| e.to_string())?
        .get()
        .min(4);
    let started = std::time::Instant::now();
    let tallies: Vec<Tally> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|worker| {
                let files = &files;
                let departs = &departs;
                scope.spawn(move || {
                    let mut tally = Tally::default();
                    for path in files.iter().skip(worker).step_by(workers) {
                        match page(path, departs) {
                            Ok(one) => {
                                tally.pages += one.pages;
                                tally.markets += one.markets;
                                tally.unreconciled.extend(one.unreconciled);
                                tally.total.add(&one.total);
                                for (key, counts) in one.by_structure {
                                    tally.by_structure.entry(key).or_default().add(&counts);
                                }
                            }
                            Err(reason) => {
                                tally.page_errors.push((path.display().to_string(), reason));
                            }
                        }
                    }
                    tally
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|handle| handle.join().expect("a worker panicked"))
            .collect()
    });
    let mut all = Tally::default();
    for tally in tallies {
        all.pages += tally.pages;
        all.markets += tally.markets;
        all.page_errors.extend(tally.page_errors);
        all.unreconciled.extend(tally.unreconciled);
        all.total.add(&tally.total);
        for (key, counts) in tally.by_structure {
            all.by_structure.entry(key).or_default().add(&counts);
        }
    }
    departs
        .into_inner()
        .map_err(|_| "departs writer poisoned")?
        .flush()
        .map_err(|e| e.to_string())?;
    let summary = json!({
        "reader": "aligned_order_projection",
        "population": "per_page_observations",
        "files": files.len(),
        "pages_read": all.pages,
        "markets_on_pages": all.markets,
        "unreconciled_pages": all.unreconciled.iter().map(|(p, m, j)| json!({"page": p, "markets": m, "judged": j})).collect::<Vec<_>>(),
        "page_errors": all.page_errors.iter().map(|(p, e)| json!({"page": p, "error": e})).collect::<Vec<_>>(),
        "seconds": started.elapsed().as_secs_f64(),
        "total": all.total.json(),
        "by_structure": all.by_structure.iter().map(|(k, c)| (k.clone(), c.json())).collect::<serde_json::Map<_, _>>(),
    });
    fs::write(
        out.join("summary.json"),
        serde_json::to_vec_pretty(&summary).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;
    println!(
        "{}",
        serde_json::to_string_pretty(&summary["total"]).map_err(|e| e.to_string())?
    );
    println!(
        "files {} pages_read {} markets_on_pages {} unreconciled_pages {} page_errors {} seconds {:.1}",
        files.len(),
        all.pages,
        all.markets,
        all.unreconciled.len(),
        all.page_errors.len(),
        started.elapsed().as_secs_f64()
    );
    if all.markets == 0
        || all.pages != u64::try_from(files.len()).map_err(|e| e.to_string())?
        || !all.page_errors.is_empty()
        || !all.unreconciled.is_empty()
        || all.total.fixes != all.markets
    {
        return Err("settlement observations do not reconcile to nonempty raw pages".to_owned());
    }
    Ok(())
}
