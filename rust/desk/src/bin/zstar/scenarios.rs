//! Statistical panel operator. Each binding points to a measurement on the
//! precommitted source panel; no user, portfolio or authorization is an input.
use latent::factor::scenarios::{Measurement, Panel, Panels};
#[path = "panel_profile.rs"]
mod profile;
#[path = "panel_stream.rs"]
mod stream;
use serde::Deserialize;
use serde_json::json;
use std::{
    collections::BTreeMap,
    io::{BufWriter, Write},
};
use tape::blob::{digest_hex, sha256_bytes};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Block {
    weights: Vec<f64>,
    columns: BTreeMap<String, String>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    legs: Vec<(String, bool)>,
    misses: usize,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Study {
    evidence_sha256: [u8; 32],
    groups: BTreeMap<String, Block>,
    requests: BTreeMap<String, Request>,
}

pub(super) fn run(args: &[String]) -> Result<(), String> {
    let (input, output, profile, transfer) = match args {
        [input, output] => (input, output, false, None),
        [input, output, flag] if flag == "--profile" => (input, output, true, None),
        [input, output, flag, file, clocks, registry, start, end, pin]
            if flag == "--public-segment" =>
        {
            (
                input,
                output,
                false,
                Some(stream::Segment {
                    file,
                    clocks,
                    registry,
                    start: start.parse().map_err(|_| "start ns")?,
                    end: end.parse().map_err(|_| "end ns")?,
                    pin,
                }),
            )
        }
        _ => return Err(super::USAGE.into()),
    };
    let bytes = std::fs::read(input).map_err(|e| e.to_string())?;
    let study: Study = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
    if study.evidence_sha256 == [0; 32] || study.requests.is_empty() {
        return Err("missing study evidence or requests".into());
    }
    let mut panels = Vec::new();
    let mut control = Vec::new();
    for (name, p) in study.groups {
        if name.is_empty() {
            return Err("unnamed measurement panel".into());
        }
        let mut columns = BTreeMap::new();
        for (key, col) in p.columns {
            let outcomes = col
                .bytes()
                .map(|v| match v {
                    b'1' => Ok(Measurement::Observed(true)),
                    b'0' => Ok(Measurement::Observed(false)),
                    b'-' => Ok(Measurement::Absent),
                    _ => Err("invalid panel observation"),
                })
                .collect::<Result<Vec<_>, _>>()?;
            columns.insert(key, outcomes);
        }
        if profile {
            control.push(Panel {
                weights: p.weights.clone(),
                columns: columns.clone(),
            });
        }
        panels.push(Panel {
            weights: p.weights,
            columns,
        });
    }
    let start = std::time::Instant::now();
    let law = Panels::compile(panels).map_err(|e| format!("invalid joint panel: {e:?}"))?;
    let mut engine = law
        .subscribe(
            study
                .requests
                .values()
                .map(|q| (q.legs.as_slice(), q.misses)),
        )
        .map_err(|e| format!("compile: {e:?}"))?;
    let compile_ns = start.elapsed().as_nanos();
    if let Some(segment) = transfer {
        if segment.pin != digest_hex(&sha256_bytes(&bytes)) {
            return Err("unregistered scenario model".into());
        }
        return stream::evaluate(segment, &engine, &study.requests, output);
    }
    let mut work = engine
        .snapshot()
        .scratch()
        .map_err(|e| format!("scratch: {e:?}"))?;
    let mut out = BufWriter::new(std::fs::File::create_new(output).map_err(|e| e.to_string())?);
    let mut n = 0u64;
    let mut split = 0u64;
    for (id, handle) in study.requests.keys().zip(engine.handles()) {
        if id.is_empty() {
            return Err("unnamed observation".into());
        }
        let d = engine
            .snapshot()
            .read(handle, &mut work)
            .map_err(|e| format!("{id}: {e:?}"))?;
        let row = json!({"id":id,"groups":d.groups,"joint":d.joint,"independent":d.independent,"conditional_product":d.conditional_product});
        writeln!(out, "{row}").map_err(|e| e.to_string())?;
        n += 1;
        split += u64::from(d.groups < study.requests[id].legs.len());
    }
    out.flush().map_err(|e| e.to_string())?;
    out.get_ref().sync_all().map_err(|e| e.to_string())?;
    if profile {
        profile::run(&mut engine, &study.requests, control, compile_ns)?;
    }
    println!(
        "{}",
        json!({"input":digest_hex(&sha256_bytes(&bytes)),"evidence":digest_hex(&study.evidence_sha256),"readings":n,"with_shared_panel":split,"parts":engine.parts()})
    );
    Ok(())
}
