//! Prospective challenger: compare the same source at the opening reference
//! window and now. It receives the original forecast receipt locators, not
//! another set of current quotes. No information after a named receipt enters.
use desk::settlement::journal::Journal;
use exact::name::{Agreement, Scoped};
use exact::num::{PosMag, PosQ, Sign, Q};
use latent::{
    factor::{Average, Exposure, Integration},
    Latent,
};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};
use tape::blob::{digest_hex, sha256_bytes};

fn ns(s: u64) -> Result<u64, String> {
    s.checked_mul(1_000_000_000)
        .ok_or_else(|| "clock overflow".into())
}
fn field(v: &Value, key: &str) -> Result<u64, String> {
    v[key].as_u64().ok_or_else(|| format!("no {key}"))
}
fn text<'a>(v: &'a Value, key: &str) -> Result<&'a str, String> {
    v[key].as_str().ok_or_else(|| format!("no {key}"))
}
fn counts(integration: Integration, legs: &[Exposure]) -> Result<Value, String> {
    let mut bins = Vec::new();
    for m in 0..legs.len() {
        let est = integration
            .estimate(legs, m)
            .map_err(|e| format!("{e:?}"))?;
        bins.push(json!([
            est.independent,
            est.probability,
            est.integration_se
        ]));
    }
    Ok(json!(bins))
}

pub(super) fn run(args: &[String]) -> Result<(), String> {
    let [tape, plan, target, pairs, seed] = args else {
        return Err(super::USAGE.into());
    };
    let end = ns(target.parse().map_err(|_| "bad target")?)?;
    let integration = Integration {
        pairs: pairs.parse().map_err(|_| "bad integration budget")?,
        seed: seed.parse().map_err(|_| "bad seed")?,
    };
    let bytes = std::fs::read(plan).map_err(|e| e.to_string())?;
    let plan_hash = sha256_bytes(&bytes);
    let plan: Value = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
    let length = ns(field(&plan, "average_s")?)?;
    let opening = end
        .checked_sub(ns(field(&plan, "period_s")?)?)
        .ok_or("invalid calendar")?;
    let low = opening.checked_sub(length).ok_or("invalid first window")?;
    let roles = plan["roles"].as_array().ok_or("missing roles")?;
    let mut sources = BTreeMap::new();
    for r in roles {
        let [reg, code]: [String; 2] =
            serde_json::from_value(r["source"].clone()).map_err(|e| e.to_string())?;
        let claim = Agreement::of(Scoped::of(reg.as_bytes(), code.as_bytes()));
        sources.insert(text(r, "id")?, (text(r, "publisher")?, claim));
    }
    let mut journal = Journal::open(Path::new(tape), Latent::new(43), None)?;
    let mut refs = BTreeMap::<String, Vec<(u64, u64, Q)>>::new();
    let mut readings = BTreeMap::new();
    let mut indices = BTreeSet::new();
    let mut last = 0;
    let mut common = None;
    while readings.len() < roles.len() {
        let seq = journal.step()?.ok_or("target not yet complete")?;
        let view = journal.desk().view();
        for (&role, (origin, name)) in &sources {
            if let Some(q) = view
                .top_quote(origin, name)
                .filter(|q| q.cut == seq && (low..opening).contains(&q.updated_at.wall_ns))
            {
                let bid = q.bids.first().ok_or("missing opening bid")?;
                let ask = q.asks.first().ok_or("missing opening ask")?;
                if !ask.price.sub(&bid.price).is_positive()
                    || !bid.qty.is_positive()
                    || !ask.qty.is_positive()
                {
                    return Err("invalid opening touch".into());
                }
                refs.entry(role.into()).or_default().push((
                    seq,
                    q.updated_at.wall_ns,
                    bid.price.add(&ask.price),
                ));
            }
        }
        if journal.entries().len() == last {
            continue;
        }
        let issue = journal.binding(last)?;
        last += 1;
        let m = &issue.manifest;
        if m.close_wall_ns != end {
            continue;
        }
        let o = m.observation.as_ref().ok_or("unregistered forecast")?;
        if o.plan_sha256 != plan_hash || m.cut != seq || issue.seq != seq {
            return Err("wrong program or intervening receipt".into());
        }
        let role = &o.role;
        let points = refs.get(role).ok_or("no opening reference")?;
        let mut total = Q::zero();
        let mut previous = low;
        let mut receipts = Vec::new();
        for (s, t, x) in points {
            if *t < previous || *t - previous > ns(field(&plan, "max_age_s")?)? {
                return Err("opening reference gap".into());
            }
            previous = *t;
            total = total.add(x);
            receipts.push(*s);
        }
        if opening - previous > ns(field(&plan, "max_age_s")?)?
            || points.last().ok_or("no sample")?.1 - points[0].1 < ns(field(&plan, "min_span_s")?)?
        {
            return Err("incomplete reference window".into());
        }
        let count = u64::try_from(points.len()).map_err(|_| "reference count")?;
        let denom = PosMag::from_u64(count.checked_mul(2).ok_or("count overflow")?)
            .ok_or("empty reference")?;
        let strike = total.over(Sign::Pos, &PosQ::whole(denom));
        let (origin, source) = sources.get(role.as_str()).ok_or("unknown source")?;
        let a = Average {
            start_ns: end - length,
            length_ns: length,
            samples: usize::try_from(field(&plan, "samples")?).map_err(|_| "samples")?,
            strike: strike.clone(),
            lookback_ns: ns(field(&plan, "lookback_s")?)?,
            min_span_ns: ns(field(&plan, "min_span_s")?)?,
            max_age_ns: ns(field(&plan, "max_age_s")?)?,
        };
        let (p, path, exposure) = journal
            .desk()
            .state()
            .ok_or("no state")?
            .market()
            .average_factors(view, origin, source, &a)
            .map_err(|e| format!("{e:?}"))?;
        if common.as_ref().is_some_and(|c| c != &path)
            || !path
                .iter()
                .all(|s| m.evidence_seqs.binary_search(s).is_ok())
        {
            return Err("non-synchronous sources".into());
        }
        common = Some(path);
        if !indices.insert(role.clone()) {
            return Err("repeated trial".into());
        }
        let row = json!({"role":role,"seq":seq,"issue":digest_hex(&issue.manifest_sha256),"reference_seqs":receipts,"reference":proposer::q_to_ratio_string(&strike),"p":proposer::q_to_ratio_string(&p)});
        readings.insert(role.clone(), (row, exposure));
    }
    let (rows, legs): (Vec<_>, Vec<_>) = readings.into_values().unzip();
    let cdf = counts(integration, &legs)?;
    println!(
        "{}",
        json!({"close_ns":end,"tape":digest_hex(&journal.tape_identity()),"plan":digest_hex(&plan_hash),"current_seqs":common,"forecasts":rows,"miss_cdf_independent_joint_se":cdf,"pairs":integration.pairs,"seed":integration.seed})
    );
    Ok(())
}
