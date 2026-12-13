//! Reconcile complete raw page manifests. The optional structure filter
//! selects a diagnostic denominator, never a graph or boundary convention.
//! Usage: conditional_replay pages.jsonl repeats-directory threads [strike type]
use codec::{declared_frame, gzip::decode_gzip};
use reading::{
    corpus::{Corpus, Rulebook},
    formula::{Awards, Bindings},
    governing::{declaration, disagreement::Effects, Input},
    safetensors::hex,
};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{BufRead, BufReader},
    path::Path,
    sync::Mutex,
};
use view::{Stamp, View};
type Counts = BTreeMap<String, u64>;
fn page(row: &Value, repeat: &Path, filter: Option<&str>) -> Counts {
    let mut counts = Counts::new();
    let file = Path::new(row["path"].as_str().unwrap());
    let bytes = fs::read(file).unwrap();
    assert_eq!(hex(&Sha256::digest(&bytes).into()), row["packed_sha256"]);
    let raw = decode_gzip(&bytes).unwrap();
    let doc: Value = serde_json::from_slice(&raw).unwrap();
    let ms = doc["markets"].as_array().unwrap();
    assert_eq!(u64::try_from(ms.len()).unwrap(), row["count"]);
    let ids = repeat.join(file.file_name().unwrap());
    let mut skip = if row["stream"] == "kalshi_settled" && ids.exists() {
        fs::read_to_string(ids)
            .unwrap()
            .lines()
            .map(str::to_owned)
            .collect::<BTreeSet<_>>()
    } else {
        BTreeSet::new()
    };
    let mut members = BTreeSet::new();
    for m in ms {
        let t = m["ticker"].as_str().unwrap();
        let bucket = if skip.remove(t) {
            "overlap"
        } else if filter.is_some_and(|f| m["strike_type"] != f) {
            "other structure"
        } else {
            assert!(members.insert(t.as_bytes()));
            "members"
        };
        *counts.entry(bucket.into()).or_default() += 1;
    }
    assert!(skip.is_empty());
    if members.is_empty() {
        return counts;
    }
    let mut view = View::new();
    let corpus = Corpus::default();
    for e in declared_frame("kalshi", "rest/markets", "", 0, &raw).unwrap() {
        view.apply(
            0,
            Stamp {
                wall_ns: 0,
                monotonic_ns: 0,
            },
            &e,
        );
    }
    for book in Rulebook::listings(&view) {
        let claim = &book.listing.agreement;
        if !members.remove(claim.id().code()) {
            continue;
        }
        let grade =
            || -> String {
                let Some(fix) = view.payout_fix(claim) else {
                    return "no fix".into();
                };
                if fix.disputed || fix.preliminary {
                    return "disputed or preliminary".into();
                }
                let reading = match declaration(&book, &book.close(&corpus)) {
                    Ok(v) => v,
                    Err(e) => return format!("fault: {e}"),
                };
                let Some(port) = &reading.basis.reported else {
                    return "named operands".into();
                };
                let Some(value) = fix
                    .stated_underlying
                    .as_ref()
                    .and_then(|v| v.value.as_ref())
                else {
                    return "no scalar".into();
                };
                let facts = Bindings::from([(port.clone(), value.clone())]);
                if reading.basis.inputs.iter().any(|(p, r)| {
                    p != port && !matches!(r, Input::Boundary { .. } | Input::Structured)
                }) {
                    return "further measurements".into();
                }
                let agrees = |a: &Awards| {
                    if fix.value.is_zero() {
                        a.is_empty()
                    } else {
                        a.len() == 1 && a.values().next() == Some(&fix.value)
                    }
                };
                let state = match reading.basis.project(&reading.graph, &facts).unwrap() {
                    Effects::Identified(v) => {
                        if agrees(&v) {
                            "activation agrees"
                        } else {
                            "activation differs"
                        }
                    }
                    Effects::Disputed(d) => match (agrees(&d.left), agrees(&d.right)) {
                        (false, true)
                            if reading
                                .basis
                                .inputs
                                .values()
                                .any(|r| matches!(r, Input::Structured)) =>
                        {
                            "distinguishes second reading"
                        }
                        (true, false)
                            if reading
                                .basis
                                .inputs
                                .values()
                                .any(|r| matches!(r, Input::Structured)) =>
                        {
                            "distinguishes first reading"
                        }
                        (false, true) => "distinguishes inclusion",
                        (true, false) => "distinguishes exclusion",
                        (false, false) => "neither reading",
                        (true, true) => panic!("nondistinguishing award"),
                    },
                };
                state.into()
            };
        let status = grade();
        if !matches!(status.as_str(), "activation agrees" | "other structure") {
            if let Some(log) = std::env::var_os("AUDIT") {
                let record = serde_json::json!([
                    row["stream"],
                    row["page"],
                    std::str::from_utf8(claim.id().code()).unwrap(),
                    status
                ]);
                use std::io::Write;
                let path = Path::new(&log).join(format!(
                    "{}-{}.jsonl",
                    row["stream"].as_str().unwrap(),
                    row["page"]
                ));
                writeln!(
                    fs::OpenOptions::new()
                        .create(true)
                        .append(true)
                        .open(path)
                        .unwrap(),
                    "{record}"
                )
                .unwrap();
            }
        }
        *counts.entry(status).or_default() += 1;
    }
    *counts.entry("undeclared".into()).or_default() += u64::try_from(members.len()).unwrap();
    counts
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let source = BufReader::new(fs::File::open(&args[1]).unwrap());
    let lines = Mutex::new(source.lines());
    let count = Mutex::new((0usize, Counts::new()));
    let threads = args[3].parse::<usize>().unwrap();
    assert!(threads > 0);
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| loop {
                let item = lines.lock().unwrap().next();
                let Some(line) = item else { break };
                let row = serde_json::from_str(&line.unwrap()).unwrap();
                let result = page(&row, Path::new(&args[2]), args.get(4).map(String::as_str));
                let mut n = count.lock().unwrap();
                n.0 += 1;
                for (k, v) in result {
                    *n.1.entry(k).or_default() += v;
                }
                if n.0.is_multiple_of(1000) {
                    eprintln!("{} pages {:?}", n.0, n.1);
                }
            });
        }
    });
    let (pages, counts) = count.into_inner().unwrap();
    assert!(pages > 0);
    println!("{}", serde_json::json!({"pages":pages,"counts":counts}));
    if counts
        .get("members")
        .is_none_or(|n| Some(n) != counts.get("activation agrees"))
    {
        std::process::exit(1);
    }
}
