//! Only declarations, public component facts and governing layers. The parent
//! answer file is deliberately not an input. Invoke as TRAINING PANEL RESULT.
#[path = "combination_replay/evaluate.rs"]
mod evaluate;
use evaluate::{evaluate, Action};
use exact::{
    amount::{Inputs, ScalarExpr},
    num::{Mag, Q},
    schema::Digest,
};
use reading::combination;
use reading::{
    combination::{
        induction::Reader,
        selection::Outcome,
        terms::{Parameters, Plan, Program, Temporal},
        timeline::{Cut, History, Revision, RevisionWindow, Status},
    },
    corpus::Document,
    quantity::numeral,
    safetensors::hex,
    source_text::SourceText,
};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fs::{read_to_string, File},
    io::{BufRead, BufReader, BufWriter, Write},
    path::Path,
    sync::Arc,
    time::Instant,
};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn rows(file: &Path) -> Result<impl Iterator<Item = Result<Value>>> {
    Ok(BufReader::new(File::open(file)?)
        .lines()
        .map(|line| Ok(serde_json::from_str(&line?)?)))
}
fn s(v: &Value) -> Result<&str> {
    Ok(v.as_str().filter(|s| !s.is_empty()).ok_or("empty name")?)
}
fn decimal(v: &Value) -> Result<Q> {
    Ok(numeral(s(v)?.as_bytes()).ok_or("invalid fraction")?)
}
fn fraction(v: &Q) -> Value {
    let limbs = |m: &Mag| (0..m.limb_len()).map(|i| m.limb_at(i)).collect::<Vec<_>>();
    match v {
        Q::Zero => json!([false, [0], [1]]),
        Q::Of { size, .. } => json!([
            v.is_negative(),
            limbs(size.numer().as_mag()),
            limbs(size.denom().as_mag())
        ]),
    }
}
struct Empty;
impl Inputs<()> for Empty {
    fn value(&self, _: &()) -> Q {
        unreachable!("closed expression")
    }
}

// The archive adapter supplies the market settlement rule only where the
// published YES amount and one-dollar scalar complement are both evidenced.
fn complement(v: &Q) -> Q {
    use ScalarExpr::{Add, Const, Neg};
    Add {
        a: Box::new(Const { value: Q::one() }),
        b: Box::new(Neg {
            a: Box::new(Const { value: v.clone() }),
        }),
    }
    .eval(&Empty)
}
struct Fact {
    event: String,
    key: view::Key,
    stamp: Option<String>,
    effective: u64,
    received: u64,
}
fn timestamp(v: &Value) -> Result<String> {
    let raw = s(v)?;
    let (base, zone) = raw.split_once('Z').ok_or("not UTC")?;
    if !zone.is_empty() {
        return Err("ambiguous time".into());
    }
    let (whole, parts) = match base.split_once('.') {
        Some(v) => v,
        None => (base, ""),
    };
    if whole.len() != 19 || parts.len() > 9 || !parts.bytes().all(|b| b.is_ascii_digit()) {
        return Err("invalid resolution time".into());
    }
    Ok(format!("{whole}.{parts:0<9}Z"))
}

fn fact(v: &Value, history: &mut History) -> Result<Fact> {
    let event = s(&v[2])?.to_owned();
    let sides = if v[3].is_null() {
        if !v[4].is_null() || matches!(s(&v[5])?, "Settled" | "finalized") {
            return Err("incomplete component cash".into());
        }
        None
    } else {
        let yes = decimal(&v[3])?;
        let no = if !v[4].is_null() {
            decimal(&v[4])?
        } else if v[8] == "unit-complement" {
            complement(&yes)
        } else {
            return Err("no negative-side authority".into());
        };
        Some([yes, no])
    };
    let stamp = if sides.is_some() {
        Some(timestamp(&v[6])?)
    } else {
        None
    };
    let received = v[10].as_u64().ok_or("missing receipt cut")?;
    let (effective, status) = match sides {
        Some([yes, no]) => (
            v[9].as_u64().ok_or("missing determination clock")?,
            Status::Settled { yes, no },
        ),
        None => (
            received,
            match s(&v[5])? {
                "Under Review" => Status::Review,
                "Active" | "Closed" | "active" | "closed" | "inactive" => Status::Open,
                _ => return Err(format!("unknown public state {}", v[5]).into()),
            },
        ),
    };
    let key = (s(&v[0])?.as_bytes().to_vec(), s(&v[1])?.as_bytes().to_vec());
    let d = Document::field(&key.0, &key.1, Arc::from(serde_json::to_vec(v)?))?;
    let evidence = SourceText::read(&d)?.cite(1, 0..d.bytes().len())?;
    history.insert(
        key.clone(),
        Revision {
            effective_ns: effective,
            until_ns: None,
            seq: received,
            evidence,
            status,
            version: 0,
            correction: false,
        },
    )?;
    Ok(Fact {
        event,
        key,
        stamp,
        effective,
        received,
    })
}

// Replay in issuer order and, independently, in actual body receipt order.
// For each axis, consume equal stamps together. The latter experiment asks
// when the archived numerical evidence sufficed, not when the desk could act.
struct Prefix<'a> {
    date: &'a Fact,
    branch: usize,
}
fn first<'a>(
    p: &Program,
    legs: &[(&'a Fact, Outcome)],
    history: &History,
    facts: &BTreeMap<&str, Q>,
    by_receipt: bool,
    terminal: &[(usize, Action)],
) -> Result<Option<Prefix<'a>>> {
    let mut stamps: Vec<_> = legs
        .iter()
        .enumerate()
        .filter(|(_, (x, _))| x.stamp.is_some())
        .map(|(i, (x, _))| {
            (
                if by_receipt {
                    x.received.max(x.effective)
                } else {
                    x.effective
                },
                i,
            )
        })
        .collect();
    stamps.sort_unstable();
    let mut prefix = vec![None; legs.len()];
    for (j, &(t, i)) in stamps.iter().enumerate() {
        let (x, side) = legs[i];
        let cut = Cut {
            valid_ns: t,
            before_seq: if by_receipt {
                t.checked_add(1).ok_or("receipt overflow")?
            } else {
                u64::MAX
            },
        };
        let rows = history.at(&x.key, cut, RevisionWindow::Continuing)?;
        let [r] = rows.as_slice() else {
            return Err("competing issuer revisions".into());
        };
        prefix[i] = Some(
            r.status
                .selected(side)
                .ok_or("no cash at determination")?
                .clone(),
        );
        if stamps.get(j + 1).is_some_and(|(next, _)| *next == t) {
            continue;
        }
        let active = evaluate(p, &prefix, facts)?;
        if let [(branch, action @ Action::Pay(..))] = active.as_slice() {
            if !matches!(terminal,[(_,final_action)] if action==final_action) {
                return Err("early award changes under a monotone extension".into());
            }
            return Ok(Some(Prefix {
                date: x,
                branch: *branch,
            }));
        }
    }
    Ok(None)
}

struct Model {
    plan: Plan,
    images: BTreeMap<Parameters, Program>,
}
fn main() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [training, root, destination] = args.as_slice() else {
        return Err("combination_replay TRAINING PANEL RESULT".into());
    };
    let root = Path::new(root);
    let layers = read_to_string(training)?
        .lines()
        .map(serde_json::from_str::<String>)
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let reader = Reader::fit(&layers)?;
    let mut models = BTreeMap::new();
    let mut refused = 0;
    for row in rows(&root.join("governing.jsonl"))? {
        let v = row?;
        let url = s(&v[0])?;
        let d = Document::field(
            b"public text layer",
            url.as_bytes(),
            Arc::from(s(&v[2])?.as_bytes()),
        )?;
        if Digest::from_lower_hex(s(&v[1])?.as_bytes()).as_ref() != Some(&d.version().digest) {
            return Err("replaced layer".into());
        }
        let source = SourceText::read(&d)?;
        let chart = reader.read(&source)?;
        let mut roles = Vec::new();
        for (role, sites) in chart.roles() {
            for site in sites {
                roles.push((*role, source.text_at(site)?));
            }
        }
        let plan = chart.plan();
        match plan {
            Ok(plan) => {
                let arcs = chart
                    .deadlines
                    .iter()
                    .map(|e| format!("{:?} -> {:?}: {:?}", e.from, e.to, e.relation))
                    .collect::<Vec<_>>();
                println!(
                    "{}",
                    json!({"url":url,"sha256":v[1],"roles":roles,"links":arcs})
                );
                if models
                    .insert(
                        url.to_owned(),
                        Model {
                            plan,
                            images: BTreeMap::new(),
                        },
                    )
                    .is_some()
                {
                    return Err("repeated rule identity".into());
                }
            }
            Err(e) => {
                refused += 1;
                eprintln!(
                    "{}",
                    json!({"url":url,"sha256":v[1],"roles":roles,"error":e})
                );
            }
        }
    }
    if refused > 0 || models.is_empty() {
        return Err("incomplete governing readings".into());
    }
    let mut components = HashMap::new();
    let mut history = History::default();
    for row in rows(&root.join("components.jsonl"))? {
        let v = row?;
        let group = components
            .entry(s(&v[0])?.to_owned())
            .or_insert_with(HashMap::new);
        if group
            .insert(s(&v[1])?.to_owned(), fact(&v, &mut history)?)
            .is_some()
        {
            return Err("competing component receipts".into());
        }
    }
    // Explicit ordinary, eligible scenario. These conditioning values
    // are not inferences of permissions, absence of review or release.
    let facts = BTreeMap::from([
        ("component-eligibility-established", Q::one()),
        ("review-in-progress", Q::zero()),
        ("review-ruling-issued", Q::zero()),
        ("special-determination", Q::zero()),
        ("outcome-impossible", Q::zero()),
    ]);
    let mut out = BufWriter::new(File::create_new(destination)?);
    let mut counts = BTreeMap::<String, usize>::new();
    let mut errors = 0;
    let mut latencies = Vec::new();
    for row in rows(&root.join("declarations.jsonl"))? {
        let v = row?;
        let cohort = s(&v[0])?;
        let id = s(&v[2])?;
        let model = models.get_mut(s(&v[3])?).ok_or("no governing layer")?;
        let legs = v[5].as_array().ok_or("legs")?;
        let misses = serde_json::from_value(v[4].clone())?;
        let params = Parameters {
            arity: legs.len(),
            misses,
        };
        if let std::collections::btree_map::Entry::Vacant(entry) = model.images.entry(params) {
            let image = model.plan.compile(params)?;
            entry.insert(image);
        }
        let p = &model.images[&params];
        let mut inputs = Vec::new();
        let mut selected = Vec::new();
        let mut unique = BTreeSet::new();
        for l in legs {
            let name = s(&l[0])?;
            if !unique.insert(name) {
                return Err(format!("duplicate market {id}/{name}").into());
            }
            let value = components
                .get(cohort)
                .and_then(|c| c.get(name))
                .ok_or("missing component record")?;
            if s(&l[1])? != value.event {
                return Err("market not in event".into());
            }
            let side = match s(&l[2])? {
                "yes" => Outcome::Yes,
                "no" => Outcome::No,
                _ => return Err("foreign side".into()),
            };
            let rows = history.at(
                &value.key,
                Cut {
                    valid_ns: u64::MAX,
                    before_seq: u64::MAX,
                },
                RevisionWindow::Continuing,
            )?;
            let [record] = rows.as_slice() else {
                return Err("competing final evidence".into());
            };
            inputs.push(record.status.selected(side).cloned());
            selected.push((value, side));
        }
        let start = Instant::now();
        let result = evaluate(p, &inputs, &facts);
        latencies.push(start.elapsed().as_nanos());
        let mut active = vec![];
        let mut error = None;
        let mut sufficient = None;
        let mut selection = None;
        let mut received = None;
        let mut immediate = false;
        match result {
            Ok(choices) => {
                if let Some(x) = first(p, &selected, &history, &facts, false, &choices)? {
                    sufficient = x.date.stamp.as_deref();
                    selection = Some(x.branch);
                    immediate = p.branches()[x.branch]
                        .timing
                        .iter()
                        .any(|t| t.relation == Temporal::Upon);
                }
                if let Some(x) = first(p, &selected, &history, &facts, true, &choices)? {
                    received = Some(x.date.received.max(x.date.effective));
                }
                for (index, effect) in choices {
                    active.push(match effect {
                        Action::Wait => json!([index, "open"]),
                        Action::Void => json!([index, "void"]),
                        Action::Review => json!([index, "review"]),
                        Action::Return(v) => json!([index, "return", fraction(&v)]),
                        Action::Pay(y, n) => {
                            json!([index, "pay", fraction(&y), n.as_ref().map(fraction)])
                        }
                    });
                }
            }
            Err(reason) => {
                errors += 1;
                error = Some(reason);
            }
        }
        *counts.entry(cohort.to_owned()).or_default() += 1;
        writeln!(
            out,
            "{}",
            json!([cohort, id, v[6], active, sufficient, error, selection, immediate, received])
        )?;
    }
    out.flush()?;
    latencies.sort_unstable();
    let n = latencies.len();
    if n == 0 {
        return Err("empty panel".into());
    }
    println!(
        "{}",
        json!({"reader":hex(&reader.version()),"parents":counts,"errors":errors,"shapes":models.values().map(|m|m.images.len()).sum::<usize>(),"eval_p50_ns":latencies[(n-1)/2],"eval_p999_ns":latencies[(999*n-1)/1000],"eval_max_ns":latencies[n-1]})
    );
    if errors != 0 {
        return Err("unresolved predictions".into());
    }
    Ok(())
}
