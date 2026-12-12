//! Read-only profile of authenticated intervention evidence. No arm file,
//! manual labels, order identifier joins, or private receipt payload output.
//! Example: continuation_profile TAPE EXCLUSIVE_CUT HORIZON_NS... [--blobs DIR]
use desk::execution::ExecutionJournal;
use desk::settlement::continuation::{Continuations, Estimate};
use proposer::q_to_ratio_string as ratio;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};
use tape::{
    blob::{digest_hex, sha256_bytes},
    record::encode_envelope,
    store::TapeReader,
};

fn report(e: Estimate) -> Value {
    json!({"horizon_ns":e.horizon_ns,"started":e.started,"absent_submission":e.without_submission,
           "partial_submission":e.partially_submitted,"retracted":e.retracted,"timed_releases":e.timed_releases,
           "marked":[e.mark.necessary,e.mark.possible],"released":[e.released.necessary,e.released.possible],
           "marked_and_released":[e.marked_release.necessary,e.marked_release.possible],
           "marked_and_not_released":[e.marked_survival.necessary,e.marked_survival.possible],
           "restricted_sum_ns":e.restricted_ns.map(|n|n.to_string()),
           "release_given_positive_mark_mass":e.recovery_given_mark().map(|(a,b)|[ratio(&a),ratio(&b)])})
}

fn inspect(
    journal: &ExecutionJournal,
    tape: [u8; 32],
    cut: u64,
    horizons: &[u64],
    model: &mut Continuations,
) -> Result<Value, String> {
    let observations = journal.observations()?;
    let mut arms = BTreeMap::new();
    let mut no_citation = BTreeSet::new();
    for r in &observations {
        if r.observed_through != cut {
            return Err("observation not at requested cut".into());
        }
        match journal.public_arm(r.decision_seq)? {
            Some(arm) => {
                if !arm.at(tape, r.decision_seq) {
                    return Err("foreign public arm".into());
                }
                if arms
                    .insert(r.decision_seq, arm.id())
                    .is_some_and(|prior| prior != arm.id())
                {
                    return Err("inconsistent policy across legs".into());
                }
            }
            None => {
                no_citation.insert(r.decision_seq);
            }
        }
    }
    let mut profile = Vec::new();
    // Never condition on the observed subset of a mixed or unbound run.
    // Native fills with no decision lineage cannot even enter this population.
    if no_citation.is_empty() {
        journal.update_continuations(model, |seq| {
            arms.get(&seq)
                .copied()
                .ok_or_else(|| "unbound arm".to_owned())
        })?;
        for &id in arms.values().collect::<BTreeSet<_>>() {
            for &h in horizons {
                let any = model.estimate(id, cut, h, |_| true, |_| true)?;
                let race = model.estimate(
                    id,
                    cut,
                    h,
                    |_| true,
                    |m| m.cancel_requests_before > 0 && m.cancel_confirmations_before == 0,
                )?;
                let sibling = model.estimate(
                    id,
                    cut,
                    h,
                    |_| true,
                    |m| {
                        m.sibling_depth.iter().any(|d| {
                            d.leg != m.leg
                                && !d.trading_halted
                                && !d.determined
                                && d.bid.is_some()
                                && d.ask.is_some()
                        })
                    },
                )?;
                profile.push(json!({"arm":digest_hex(&id),"any_fill":report(any),"during_cancel":report(race),"observed_sibling_touch":report(sibling)}));
            }
        }
    }
    Ok(
        json!({"observed_legs":observations.len(),"submitted_legs":observations.iter().filter(|o|o.submitted.is_some()).count(),
        "cited_baskets":arms.len(),"uncited_baskets":no_citation.len(),"profiles":profile}),
    )
}

fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let path = args.next().ok_or("missing tape")?;
    let dir = Path::new(&path);
    let end: u64 = args
        .next()
        .ok_or("exclusive cut")?
        .parse()
        .map_err(|_| "bad cut")?;
    let mut horizons = BTreeSet::<u64>::new();
    let mut blob = None;
    while let Some(x) = args.next() {
        if x == "--blobs" && blob.is_none() {
            blob = Some(args.next().ok_or("missing blob directory")?);
        } else if !horizons.insert(x.parse().map_err(|_| "bad horizon")?) {
            return Err("repeated horizon".into());
        }
    }
    if end == 0 || horizons.is_empty() {
        return Err("empty cut or horizon query".into());
    }
    let horizons = horizons.into_iter().collect::<Vec<_>>();
    let io = |e: std::io::Error| e.to_string();
    let first = TapeReader::open(dir)
        .map_err(io)?
        .read_next()
        .map_err(io)?
        .ok_or("empty tape")?;
    if first.seq.0 != 0 {
        return Err("no origin".into());
    }
    let tape = sha256_bytes(&encode_envelope(&first).map_err(io)?);
    let mut prior = None;
    for advancing in [true, false] {
        let mut model = Continuations::default();
        let mut journal = ExecutionJournal::open(dir, None, blob.as_deref().map(Path::new))?;
        for s in 0..end {
            if journal.step()? != Some(s) {
                return Err("journal continuity".into());
            }
            if advancing && s + 1 == end / 2 {
                inspect(&journal, tape, s + 1, &horizons, &mut model)?;
            }
        }
        let data = inspect(&journal, tape, end, &horizons, &mut model)?;
        if data != inspect(&journal, tape, end, &horizons, &mut model)? {
            return Err("duplicated trial on refresh".into());
        }
        if prior.as_ref().is_some_and(|previous| previous != &data) {
            return Err("changed continuation law on cold replay".into());
        }
        prior = Some(data);
    }
    println!(
        "{}",
        json!({"tape":digest_hex(&tape),"cut":end,"result":prior,"scope":"Whole linked baskets only. Prefix observability, not exchange latency. Empty support is no statistical trial."})
    );
    Ok(())
}
