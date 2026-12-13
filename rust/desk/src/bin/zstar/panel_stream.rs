//! Read-only application of an already frozen panel to a later, sparse
//! projection of public Kalshi RFQs. Original sequence numbers are retained.
//! An observed request, a deletion and a desk execution are different things.
use super::Request;
use exact::schema::Side;
use intake::Fold;
use latent::factor::{
    scenarios::{Distribution, Engine},
    Error,
};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, HashSet},
    io::{BufReader, BufWriter, Read as IoRead, Write},
    path::Path,
    time::Instant,
};
use tape::{
    record::{Direction, Record},
    segment::SegmentReader,
};
use view::{Event, RfqAction};

pub(super) struct Segment<'a> {
    pub file: &'a str,
    pub clocks: &'a str,
    pub registry: &'a str,
    pub start: u64,
    pub end: u64,
    pub pin: &'a str,
}

fn times(values: &mut [u64]) -> Value {
    if values.is_empty() {
        return Value::Null;
    }
    values.sort_unstable();
    let n = values.len();
    let f = |q: usize| values[(n * q).div_ceil(1000) - 1];
    json!({"n":n,"median":f(500usize),"p99":f(990),"p999":f(999),"max":f(1000)})
}
fn ns(t: Instant) -> Result<u64, String> {
    u64::try_from(t.elapsed().as_nanos()).map_err(|_| "duration overflow".into())
}
struct Read {
    legs: Vec<(String, bool)>,
    misses: usize,
    law: Distribution,
    compiled: bool,
    first: u64,
    count: u64,
}
fn io(e: std::io::Error) -> String {
    e.to_string()
}
fn err(e: Error) -> String {
    format!("{e:?}")
}

pub(super) fn evaluate(
    input: Segment<'_>,
    engine: &Engine,
    registered: &BTreeMap<String, Request>,
    path: &str,
) -> Result<(), String> {
    if input.registry.is_empty() || input.start >= input.end {
        return Err("invalid study scope".into());
    }
    let mut reader = SegmentReader::open(Path::new(input.file)).map_err(io)?;
    let mut clocks = BufReader::new(std::fs::File::open(input.clocks).map_err(io)?);
    let mut prefix = (0, 0);
    let mut lags = Vec::new();
    let mut fold = Fold::declared().map_err(|e| e.to_string())?;
    let snapshot = engine.snapshot();
    let board = engine.materialize().map_err(err)?;
    let prior = registered
        .iter()
        .enumerate()
        .map(|(i, (id, r))| (id.as_str(), (i, r)))
        .collect::<BTreeMap<_, _>>();
    let mut seen = HashSet::new();
    let mut parents = BTreeMap::<String, Read>::new();
    let mut counters = BTreeMap::<&str, u64>::new();
    let mut first = None;
    let mut last = None;
    let mut count = 0u64;
    let mut decode = Vec::new();
    let mut read = Vec::new();
    let mut new = Vec::new();
    let mut repeated = Vec::new();
    let mut complete = Vec::new();
    while let Some(env) = reader.next_envelope().map_err(io)? {
        let seq = env.seq.0;
        let mut bytes = [0u8; 24];
        clocks.read_exact(&mut bytes).map_err(io)?;
        let word = |i: usize| u64::from_le_bytes(bytes[i..i + 8].try_into().expect("eight bytes"));
        let (w, t) = (word(8), word(16));
        if word(0) != seq
            || w < env.stamp.wall_ns
            || t < env.stamp.monotonic_ns
            || w < prefix.0
            || t < prefix.1
        {
            return Err(format!("misbound physical watermark at {seq}"));
        }
        prefix = (w, t);
        let start = Instant::now();
        if last.is_some_and(|s| s >= seq) || !(input.start..input.end).contains(&env.stamp.wall_ns)
        {
            return Err(format!("invalid sparse prefix at {seq}"));
        }
        first.get_or_insert(seq);
        last = Some(seq);
        count += 1;
        let Record::Frame {
            origin,
            channel,
            direction: Direction::In,
            account,
            payload,
            ..
        } = &env.record
        else {
            return Err("not a public frame".into());
        };
        let Some((code, _, _)) = super::super::rfq::communications_header(payload) else {
            return Err("not a public communication".into());
        };
        if !matches!(code, 16 | 17 | 21 | 22)
            || origin != "kalshi"
            || channel != "ws/v2"
            || !account.is_empty()
        {
            return Err("unexpected frame scope".into());
        }
        let out = fold.take_projected(&env, |_| false);
        if let Some(e) = out.decode_error {
            return Err(format!("{seq}: {e:?}"));
        }
        decode.push(ns(start)?);
        for ev in out.events {
            let Event::RfqSignal {
                action,
                rfq_id,
                listing,
                details,
                ..
            } = ev
            else {
                return Err("not a request".into());
            };
            if action == RfqAction::Deleted {
                *counters.entry("deletions").or_default() += 1;
                continue;
            }
            if action != RfqAction::Created || rfq_id.is_empty() {
                return Err("unidentified or private request".into());
            }
            *counters.entry("creations").or_default() += 1;
            if !seen.insert(rfq_id) {
                *counters.entry("duplicate").or_default() += 1;
                continue;
            }
            let Some(d) = details else {
                *counters.entry("missing_details").or_default() += 1;
                continue;
            };
            let Some(m) = d.allowed_leg_misses else {
                *counters.entry("missing_allowance").or_default() += 1;
                continue;
            };
            let t = Instant::now();
            let misses = usize::from(m);
            if d.legs.is_empty() || misses >= d.legs.len() {
                *counters.entry("invalid_arity").or_default() += 1;
                continue;
            }
            if listing.id().registry() != input.registry.as_bytes()
                || !d.legs.iter().all(|l| {
                    l.listing.as_ref().is_some_and(|key| {
                        key.id().registry() == input.registry.as_bytes()
                            && key.id().code() == l.market_id.as_bytes()
                    }) && l.side.is_some()
                })
            {
                *counters.entry("unbound").or_default() += 1;
                continue;
            }
            if d.legs.iter().any(|l| l.yes_settlement_value.is_some()) {
                *counters.entry("partially_determined").or_default() += 1;
                continue;
            }
            let parent = std::str::from_utf8(listing.id().code()).map_err(|e| e.to_string())?;
            if parent.is_empty() {
                return Err("invalid parent".into());
            }
            if !d
                .legs
                .iter()
                .all(|leg| engine.source().covers(&leg.market_id))
            {
                *counters.entry("out_of_panel").or_default() += 1;
                continue;
            }
            let mut legs = d
                .legs
                .into_iter()
                .map(|l| (l.market_id, l.side == Some(Side::Buy)))
                .collect::<Vec<_>>();
            legs.sort_unstable();
            if legs.windows(2).any(|p| p[0].0 == p[1].0) || legs.iter().any(|l| l.0 == parent) {
                return Err("duplicate or circular leg".into());
            }
            // Reuse is keyed by the actual full exposure, not the name alone.
            if let Some(r) = parents.get_mut(parent) {
                if r.legs != legs || r.misses != misses {
                    return Err("changed request meaning".into());
                }
                std::hint::black_box(r.law);
                r.count += 1;
                repeated.push(ns(t)?);
            } else {
                let compiled = prior.get(parent);
                let law = if let Some(&(slot, q)) = compiled {
                    if q.legs != legs || q.misses != misses {
                        return Err("registered exposure mismatch".into());
                    }
                    let d = board
                        .read(&engine.handles()[slot], snapshot.generation())
                        .map_err(err)?;
                    read.push(ns(t)?);
                    d
                } else {
                    let d = engine.source().price(&legs, misses).map_err(err)?;
                    new.push(ns(t)?);
                    d
                };
                parents.insert(
                    parent.to_owned(),
                    Read {
                        legs,
                        misses,
                        law,
                        compiled: compiled.is_some(),
                        first: seq,
                        count: 1,
                    },
                );
            }
            complete.push(ns(start)?);
            lags.push(prefix.1 - env.stamp.monotonic_ns);
        }
    }
    if reader.has_incomplete_tail() || count == 0 || clocks.read(&mut [0]).map_err(io)? != 0 {
        return Err("incomplete projection".into());
    }
    let mut output = BufWriter::new(std::fs::File::create_new(path).map_err(io)?);
    let mut known = 0;
    let mut fresh = 0;
    for (parent, r) in &parents {
        if r.compiled {
            known += r.count;
        } else {
            fresh += r.count;
        }
        let d = r.law;
        writeln!(output,"{}",json!({"parent":parent,"legs":r.legs,"misses":r.misses,"first":r.first,"requests":r.count,"registered":r.compiled,"joint":d.joint,"independent":d.independent,"conditional_product":d.conditional_product})).map_err(io)?;
    }
    output.flush().map_err(io)?;
    output.get_ref().sync_all().map_err(io)?;
    let excluded: u64 = counters
        .iter()
        .filter(|(k, _)| !matches!(**k, "creations" | "deletions" | "duplicate"))
        .map(|(_, v)| *v)
        .sum();
    if known + fresh + excluded != u64::try_from(seen.len()).map_err(|_| "request count")? {
        return Err("unreconciled exposures".into());
    }
    println!(
        "{}",
        json!({"visibility_lag_ns":times(&mut lags),"study":input.pin,"first":first,"last":last,"frames":count,"counts":counters,"unique_requests":seen.len(),"known_creations":known,"new_creations":fresh,"parents":parents.len(),"frame_decode_ns":times(&mut decode),"known_read_ns":times(&mut read),"new_read_ns":times(&mut new),"repeat_ns":times(&mut repeated),"decode_through_read_ns":times(&mut complete)})
    );
    Ok(())
}
