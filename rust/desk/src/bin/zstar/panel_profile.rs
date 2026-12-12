//! Same inputs, same hypotheses. Every column is complemented and restored
//! as an adversarial sensitivity control, not a claim about future revisions.
use super::Request;
use latent::factor::{
    scenarios::{Engine, Measurement, Panel},
    Error,
};
use serde_json::{json, Value};
use std::{collections::BTreeMap, hint::black_box, time::Instant};

fn timings(mut data: Vec<u128>) -> Value {
    if data.is_empty() {
        return Value::Null;
    }
    data.sort_unstable();
    let at = |i: usize| data[(i * data.len()).div_ceil(1000) - 1];
    json!({"n":data.len(),"median":at(500),"p99":at(990),"p999":at(999),"max":at(1000)})
}
fn err(e: Error) -> String {
    format!("panel control {e:?}")
}

pub(super) fn run(
    engine: &mut Engine,
    requests: &BTreeMap<String, Request>,
    mut controls: Vec<Panel>,
    compile_ns: u128,
) -> Result<(), String> {
    let snapshot = engine.snapshot().clone();
    let mut scratch = snapshot.scratch().map_err(err)?;
    let mut expected = Vec::new();
    let mut singles = Vec::new();
    let mut cold = Vec::new();
    let mut uses = BTreeMap::<&str, Vec<usize>>::new();
    let mut incidence = 0;
    for (i, r) in requests.values().enumerate() {
        let start = Instant::now();
        let d = engine.source().price(&r.legs, r.misses).map_err(err)?;
        cold.push(start.elapsed().as_nanos());
        incidence += d.groups;
        expected.push(d);
        for (k, _) in &r.legs {
            uses.entry(k.as_str()).or_default().push(i);
        }
    }
    let t = Instant::now();
    let mut board = engine.materialize().map_err(err)?;
    let board_build = t.elapsed().as_nanos();
    let mut hot = Vec::new();
    let mut all_hot = Vec::new();
    let mut publication = Vec::new();
    for _ in 0..31 {
        let begin = Instant::now();
        for h in engine.handles() {
            black_box(board.read(h, snapshot.generation()).map_err(err)?);
        }
        all_hot.push(begin.elapsed().as_nanos());
    }
    for (h, prior) in engine.handles().iter().zip(&expected) {
        let t = Instant::now();
        let d = black_box(board.read(h, snapshot.generation()).map_err(err)?);
        hot.push(t.elapsed().as_nanos());
        if &d != prior {
            return Err("wrong materialized forecast".into());
        }
    }
    let mut sweep = Vec::new();
    for _ in 0..31 {
        let begin = Instant::now();
        for h in engine.handles() {
            black_box(snapshot.read(h, &mut scratch).map_err(err)?);
        }
        sweep.push(begin.elapsed().as_nanos());
    }
    for (h, prior) in engine.handles().iter().zip(&expected) {
        let start = Instant::now();
        let d = black_box(snapshot.read(h, &mut scratch).map_err(err)?);
        singles.push(start.elapsed().as_nanos());
        if &d != prior {
            return Err("compiled and ad hoc answers differ".into());
        }
    }
    let mut changed = Vec::new();
    let mut fanouts = Vec::new();
    let mut fan_ns = Vec::new();
    let mut untouched = 0;
    let mut cold_checks = 0;
    let ordered = requests.values().collect::<Vec<_>>();
    for panel in &controls {
        for (key, values) in &panel.columns {
            let flip = values
                .iter()
                .map(|&v| match v {
                    Measurement::Observed(x) => Measurement::Observed(!x),
                    Measurement::Absent => Measurement::Absent,
                })
                .collect::<Vec<_>>();
            let version = engine.snapshot().generation();
            let previous = engine.snapshot().clone();
            let start = Instant::now();
            let impact = engine.refresh(version, &[(key, &flip)], &[]).map_err(err)?;
            let updated = start.elapsed().as_nanos();
            let sealed = engine.advance(&board, &impact).map_err(err)?;
            let published = start.elapsed().as_nanos();
            let lookup_start = Instant::now();
            for &i in impact.affected() {
                black_box(
                    engine
                        .snapshot()
                        .read(&engine.handles()[i], &mut scratch)
                        .map_err(err)?,
                );
            }
            let fan = updated + lookup_start.elapsed().as_nanos();
            if flip == *values || !uses.contains_key(key.as_str()) {
                if !impact.affected().is_empty() {
                    return Err("false fanout".into());
                }
                untouched += 1;
            } else {
                if impact.affected() != uses[key.as_str()] {
                    return Err("wrong reverse incidence".into());
                }
                fanouts.push(impact.affected().len());
                changed.push(updated);
                fan_ns.push(fan);
                publication.push(published);
            }
            for &i in impact.affected() {
                let h = &engine.handles()[i];
                let q = ordered[i];
                if engine.snapshot().read(h, &mut scratch).map_err(err)?
                    != engine.source().price(&q.legs, q.misses).map_err(err)?
                {
                    return Err("incremental column mismatch".into());
                }
                if sealed.read(h, version + 1).map_err(err)?
                    != engine.snapshot().read(h, &mut scratch).map_err(err)?
                {
                    return Err("board didn't advance".into());
                }
                if previous.read(h, &mut scratch).map_err(err)? != expected[i]
                    || board.read(h, version).map_err(err)? != expected[i]
                {
                    return Err("mutated old snapshot".into());
                }
            }
            let restored = engine
                .refresh(version + 1, &[(key, values)], &[])
                .map_err(err)?;
            board = engine.advance(&sealed, &restored).map_err(err)?;
            if impact.affected() != restored.affected() {
                return Err("asymmetric revision".into());
            }
            for &i in impact.affected() {
                if engine
                    .snapshot()
                    .read(&engine.handles()[i], &mut scratch)
                    .map_err(err)?
                    != expected[i]
                    || board.read(&engine.handles()[i], version + 2).map_err(err)? != expected[i]
                {
                    return Err("restoration changed forecast".into());
                }
            }
        }
    }
    let mut full_updates = Vec::new();
    for (i, block) in controls.iter_mut().enumerate() {
        // A nonuniform panel exercises the general weighted path, not just
        // popcount. Compare all potentially affected queries to fresh reads.
        let mut weights = block.weights.clone();
        weights[0] *= 0.5;
        let version = engine.snapshot().generation();
        let previous = engine.snapshot().clone();
        let start = Instant::now();
        let delta = engine
            .refresh(version, &[], &[(i, &weights)])
            .map_err(err)?;
        full_updates.push(start.elapsed().as_nanos());
        for &j in delta.affected() {
            let h = &engine.handles()[j];
            let q = ordered[j];
            let independent = engine.source().price(&q.legs, q.misses).map_err(err)?;
            if engine.snapshot().read(h, &mut scratch).map_err(err)? != independent
                || previous.read(h, &mut scratch).map_err(err)? != expected[j]
            {
                return Err("weighted refresh mismatch".into());
            }
            cold_checks += 1;
        }
        engine
            .refresh(version + 1, &[], &[(i, &block.weights)])
            .map_err(err)?;
    }
    let max = fanouts.iter().max();
    println!(
        "{}",
        json!({"board_build_ns":board_build,"board_read_ns":timings(hot),"board_sweep_ns":timings(all_hot),"refresh_and_publish_ns":timings(publication),"compile_ns":compile_ns,"incidence":incidence,"parts":engine.parts(),"ad_hoc_ns":timings(cold),"compiled_ns":timings(singles),"sweep_ns":timings(sweep),"column_refresh_ns":timings(changed),"refresh_and_read_affected_ns":timings(fan_ns),"max_affected":max,"no_effect":untouched,"reweight_ns":timings(full_updates),"weighted_checks":cold_checks})
    );
    Ok(())
}
