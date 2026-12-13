//! Public declaration-to-activation replay. The direct-document intervention
//! tests version invalidation; it is NOT an assertion of reference closure or
//! contractual completeness. No parent outcome enters the compiler.
use codec::declared_frame;
use exact::{num::Q, schema::ParamValue};
use reading::{
    corpus::{Corpus, Document, Rulebook},
    formula::Bindings,
    governing::Public,
    quantity::quantity,
    safetensors::hex,
};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::read,
    path::PathBuf,
    sync::Arc,
    time::Instant,
};
use view::{scoped_key, Event, Stamp, View};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
fn main() -> Result<()> {
    let dir = PathBuf::from(std::env::args().nth(1).ok_or("public receipt directory")?);
    let mut view = View::new();
    let mut corpus = Corpus::default();
    let mut index = Public::default();
    let mut claims = vec![];
    for (api, label) in [
        ("rest/series", "series"),
        ("rest/events", "events"),
        ("rest/markets", "markets"),
    ] {
        let raw = read(dir.join(format!("{label}.json")))?;
        let cut = view.cut_u64();
        for event in declared_frame("kalshi", api, "", 0, &raw)? {
            if let Event::ListingDeclared { listing, .. } = &event {
                claims.push(listing.clone());
            }
            view.apply(
                cut,
                Stamp {
                    wall_ns: cut,
                    monotonic_ns: cut,
                },
                &event,
            );
        }
    }
    if claims.is_empty() {
        return Err("empty declaration stream".into());
    }
    let n = claims.len();
    let direct = index.refresh(&view, &corpus, &claims, &[])?;
    println!(
        "incomplete direct GETs: {} faults, {} exploratory implications",
        direct.faults.len(),
        direct.conditional.len()
    );
    if direct.faults.len() != n || direct.conditional.len() != n || !direct.updated.is_empty() {
        return Err("unexpected direct scope".into());
    }
    let mut roots = BTreeSet::new();
    for b in Rulebook::listings(&view) {
        for p in &b.listing.params {
            if let Some(doc) = Document::inline(&p.value) {
                corpus.file(doc, vec![])?;
            }
            if let ParamValue::Source { source } = &p.value {
                roots.insert(scoped_key(source.id()));
            }
        }
    }
    let mut docs = vec![];
    for entry in std::fs::read_dir(&dir)? {
        let path = entry?.path();
        if path.extension() != Some(std::ffi::OsStr::new("pdf")) {
            continue;
        }
        let meta: Value = serde_json::from_slice(&read(path.with_extension("receipt"))?)?;
        let body = read(&path)?;
        let doc = Document::field(
            b"url",
            meta["url"].as_str().ok_or("source URL")?.as_bytes(),
            Arc::from(body.clone()),
        )?;
        let version = doc.version();
        let k = scoped_key(version.source.id());
        if !roots.contains(&k)
            || meta["sha256"] != hex(&version.digest.bytes().try_into()?)
            || meta["bytes"] != body.len()
        {
            return Err("source digest, length or declaration mismatch".into());
        }
        let cut = view.cut_u64();
        let stamp = meta["received"].as_u64().ok_or("receipt")?;
        view.apply(
            cut,
            Stamp {
                wall_ns: stamp,
                monotonic_ns: cut,
            },
            &Event::SourceServed {
                source: version.source.clone(),
                digest: version.digest.clone(),
                body_len: Some(body.len().try_into()?),
                body: Some(body),
                body_stored: false,
                version_tag: None,
                published_at: None,
                effective_at: None,
                supersedes: None,
                content_type: Some("application/pdf".into()),
            },
        );
        corpus.file(doc.clone(), vec![])?;
        docs.push(doc);
    }
    if docs.is_empty() || docs.len() != roots.len() {
        return Err("direct documents absent".into());
    }
    let changed: Vec<_> = roots.into_iter().collect();
    let t = Instant::now();
    let delta = index.refresh(&view, &corpus, &[], &changed)?;
    let ns = t.elapsed().as_nanos();
    if delta.updated.len() != n {
        return Err(format!(
            "{} installed, {} faults: {:?}",
            delta.updated.len(),
            delta.faults.len(),
            delta.faults.values().next()
        )
        .into());
    }
    if !index
        .refresh(&view, &corpus, &claims, &changed)?
        .updated
        .is_empty()
    {
        return Err("duplicate issue".into());
    }
    let mut readings = BTreeMap::new();
    let mut ports = BTreeSet::new();
    for claim in &claims {
        let key = scoped_key(claim.id());
        let r = index.get(&key).ok_or("missing claim")?;
        assert!(!r.issuer_established());
        ports.extend(r.graph.ports().iter().map(|s| s.to_string()));
        let fix = view.payout_fix(claim).ok_or("parent")?;
        let x = fix
            .stated_underlying
            .as_ref()
            .and_then(|v| v.value.as_ref())
            .ok_or("numeric fixing")?;
        readings.insert(key, (x.clone(), fix.value.clone()));
    }
    if ports.len() != 1 {
        return Err(format!("{} coordinates", ports.len()).into());
    }
    let port = ports.pop_first().ok_or("measurement")?;
    let x = readings
        .first_key_value()
        .ok_or("no observations")?
        .1
         .0
        .clone();
    let env = |x: Q| Bindings::from([(port.clone(), x)]);
    let all = index.evaluate(&env(x.clone()))?;
    if all.len() != n {
        return Err("missing projection".into());
    }
    for (k, (fixed, paid)) in &readings {
        if fixed != &x || all[k].is_empty() != paid.is_zero() || all[k].values().any(|v| v != paid)
        {
            return Err("observed activation differs".into());
        }
    }
    let ladder = index.ladder(&port)?;
    let delta = quantity("0.0000001").ok_or("probe")?;
    let mut prior = x;
    let mut state = all;
    let mut elapsed = vec![];
    let mut changes = 0;
    for k in ladder.cuts() {
        for next in [k.sub(&delta), k.clone(), k.add(&delta)] {
            let start = Instant::now();
            let mut updates = vec![];
            ladder.changes(&prior, &next, |key, flow| updates.push((key, flow)));
            elapsed.push(start.elapsed().as_nanos());
            changes += updates.len();
            for (key, flow) in updates {
                let before = state.get_mut(key).ok_or("wrong claim")?;
                if before.is_empty() != flow.is_some() {
                    return Err("redundant delta".into());
                }
                *before = index
                    .get(key)
                    .ok_or("retired")?
                    .graph
                    .evaluate(&env(next.clone()))?;
            }
            if index.evaluate(&env(next.clone()))? != state {
                return Err("incremental differs".into());
            }
            prior = next;
        }
    }
    elapsed.sort();
    let cuts = ladder.cuts().len();
    let quantile = |i: usize| elapsed[(elapsed.len() * i).div_ceil(1000) - 1];
    for doc in docs {
        let change = [scoped_key(doc.version().source.id())];
        corpus.withdraw(doc.version());
        let loss = index.refresh(&view, &corpus, &[], &change)?;
        if loss.retired.len() != n || index.affected(&port).next().is_some() {
            return Err("stale after withdrawal".into());
        }
        corpus.file(doc, vec![])?;
        if index.refresh(&view, &corpus, &[], &change)?.updated.len() != n {
            return Err("lost reverse edge".into());
        }
    }
    println!(
        "{}",
        json!({"direct_scope_claims":n,"compiled_ns":ns,"cuts":cuts,"steps":elapsed.len(),"changes":changes,"activation_delta_ns":[quantile(500),quantile(990),quantile(999),quantile(1000)],"active_at_fix":readings.values().filter(|(_,q)|!q.is_zero()).count(),"withdrawals":changed.len()})
    );
    Ok(())
}
