//! Historical order-control replay. A trade is credited to its own immutable
//! execution, not every quote on its parent. Cash is read from the canonical
//! posting events and aggregated/compared by exact. Never a forecast receipt,
//! a simulated order, a reallocation of capital or proof of an available exit.
use super::{decode, Archive, Response};
use exact::certificate::Verdict;
use exact::conservation::{
    claim_value, compare_amounts, funded_binary_claim, sum_postings, Coordinate,
};
use exact::num::Q;
use exact::schema::Side;
use latent::factor::surface::{Region, Sample, Series, Window};
use latent::factor::{Action, ResponseModel};
use proposer::q_to_ratio_string as ratio;
use serde::Deserialize;
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use tape::blob::{digest_hex, sha256_bytes};
use view::{AccountFact, Event, Key};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Panel {
    history: Archive,
    settlements: Response,
    markets: Vec<Response>,
    claims: BTreeMap<String, Claim>,
    series: BTreeMap<String, History>,
    receipts: BTreeMap<String, String>,
    settlement_times: BTreeMap<String, u64>,
    embargo_ns: u64,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Claim {
    source: String,
    samples: Vec<u64>,
    interval: [Option<f64>; 2],
    rule_sha256: String,
    issued: u64,
    published: u64,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct History {
    window: u64,
    gap: u64,
    levels: Vec<(u64, f64)>,
}
struct Measurement {
    series: Series,
    window: Window,
}

fn err(e: latent::factor::Error) -> String {
    format!("{e:?}")
}
fn exact_cash(actual: &Q, expected: &Q) -> Result<(), String> {
    if !matches!(
        compare_amounts(Coordinate::Cash, actual, expected),
        Verdict::Established { .. }
    ) {
        return Err(format!(
            "cash mismatch {} vs {}",
            ratio(actual),
            ratio(expected)
        ));
    }
    Ok(())
}
fn name(key: &Key) -> Result<String, String> {
    String::from_utf8(key.1.clone()).map_err(|e| e.to_string())
}
fn grade(q: &Q) -> Result<usize, String> {
    if q.is_zero() {
        Ok(0)
    } else if *q == Q::one() {
        Ok(1)
    } else {
        Err("nonbinary public result".into())
    }
}

struct Execution {
    at: u64,
    key: Key,
    side: Side,
    price: Q,
    quantity: Q,
    fee: Q,
    cash: Q,
}
struct Trial {
    key: Key,
    action: Action,
    terminal: Q,
    side: Side,
    created: u64,
    end: u64,
    target: u64,
    fills: Vec<Execution>,
}
#[derive(Default)]
struct Clock {
    created: Vec<usize>,
    terminal: Vec<usize>,
    resolved: Vec<usize>,
}

fn replay(panel: Panel) -> Result<(), String> {
    let Panel {
        history: h,
        settlements,
        markets,
        claims,
        series,
        receipts,
        settlement_times,
        embargo_ns,
    } = panel;
    if receipts.is_empty() || embargo_ns == 0 {
        return Err("missing source history or embargo".into());
    }
    let mut sources = BTreeMap::new();
    for (id, raw) in series {
        let mut s = Series::default();
        for (t, x) in raw.levels {
            s.append(t, x).map_err(err)?;
        }
        let window = Window {
            lookback_ns: raw.window,
            max_gap_ns: raw.gap,
            min_span_ns: raw.window / 2,
        };
        sources.insert(id, Measurement { series: s, window });
    }
    // Only the exogenous projection and the pre-action order coordinates
    // are handed to the predictor. Final labels never enter a source curve.
    let mut public = BTreeMap::new();
    for page in markets {
        for ev in decode(&h.origin, page)? {
            if let Event::Determination {
                listing,
                value,
                preliminary: false,
                ..
            } = ev
            {
                if public
                    .insert(view::scoped_key(listing.id()), value)
                    .is_some()
                {
                    return Err("duplicate market final".into());
                }
            }
        }
    }
    if public.len() != claims.len() {
        return Err(format!(
            "{} markets vs {} finals",
            claims.len(),
            public.len()
        ));
    }
    let mut cash = BTreeMap::new();
    let mut postings = BTreeMap::new();
    let mut payoffs = BTreeMap::<Key, Vec<Q>>::new();
    let mut keeper = BTreeMap::new();
    let mut fills = Vec::new();
    let mut assets = BTreeSet::new();
    for ev in decode(&h.origin, h.fills)?
        .into_iter()
        .chain(decode(&h.origin, settlements)?)
    {
        if let Event::CashPosting {
            account,
            asset,
            posting_id,
            amount,
            ..
        } = ev
        {
            assets.insert((account, view::scoped_key(asset.id())));
            if cash.insert(posting_id, amount).is_some() {
                return Err("duplicate posting".into());
            }
        } else if let Event::AccountEvidence {
            fact: AccountFact::PostingInputs { posting },
            ..
        } = ev
        {
            if postings
                .insert(posting.posting_id.clone(), posting)
                .is_some()
            {
                return Err("repeated posting inputs".into());
            }
        } else if let Event::Determination {
            listing,
            value,
            preliminary: false,
            ..
        } = ev
        {
            let key = view::scoped_key(listing.id());
            if public.get(&key) != Some(&value) || keeper.insert(key, value).is_some() {
                return Err("keeper/public final disagreement".into());
            }
        } else if let Event::Fill { .. } = ev {
            fills.push(ev);
        }
    }
    if assets.len() != 1 || keeper.len() != settlement_times.len() {
        return Err("ambiguous keeper scope".into());
    }
    let posted = sum_postings(&cash.values().cloned().collect::<Vec<_>>());
    let mut principal = BTreeMap::new();
    let mut applied = BTreeMap::<Key, Vec<Q>>::new();
    for (id, p) in postings {
        let key = view::scoped_key(p.listing.id());
        let amount = cash.remove(&id).ok_or("unlinked posting inputs")?;
        if let Some(order) = p.order_id {
            if principal
                .insert((order, p.record_id), (key, amount))
                .is_some()
            {
                return Err("duplicate principal".into());
            }
        } else {
            applied.entry(key).or_default().push(amount);
        }
    }
    let mut corrections = Vec::new();
    let mut seen = BTreeSet::new();
    let mut joined = BTreeMap::new();
    let mut fees = Vec::new();
    for ev in fills {
        let Event::Fill {
            account,
            asset,
            order_id,
            trade_id,
            listing,
            side,
            price,
            qty,
            fee,
            ..
        } = ev
        else {
            return Err("not fill".into());
        };
        if !assets.contains(&(account.clone(), view::scoped_key(asset.id())))
            || !seen.insert(trade_id.clone())
            || !qty.is_positive()
        {
            return Err("ambiguous execution".into());
        }
        let (key, debit) = principal
            .remove(&(order_id.clone(), trade_id.clone()))
            .ok_or("no execution principal")?;
        if key != view::scoped_key(listing.id()) {
            return Err("foreign listing principal".into());
        }
        let at = *h.fill_times.get(&trade_id).ok_or("no execution clock")?;
        if at
            > *settlement_times
                .get(&name(&key)?)
                .ok_or("no keeper settlement clock")?
        {
            return Err("execution after settlement".into());
        }
        let Verdict::Established { checked } = funded_binary_claim(side, &qty, &Q::one()) else {
            return Err("not funded binary units".into());
        };
        let due = claim_value(&checked, keeper.get(&key).ok_or("orphan settlement")?);
        payoffs.entry(key.clone()).or_default().push(due.clone());
        fees.push(fee.neg());
        let net = sum_postings(&[debit, fee.neg(), due]);
        corrections.push(net.clone());
        joined
            .entry((account, order_id))
            .or_insert_with(Vec::new)
            .push(Execution {
                at,
                key,
                side,
                price,
                quantity: qty,
                fee,
                cash: net,
            });
    }
    if !principal.is_empty()
        || seen.len() != h.fill_times.len()
        || payoffs.len() != keeper.len()
        || cash.len() != fees.len()
    {
        return Err("incomplete posting population".into());
    }
    exact_cash(
        &sum_postings(&fees),
        &sum_postings(&cash.into_values().collect::<Vec<_>>()),
    )?;
    for (key, due) in payoffs {
        exact_cash(
            &sum_postings(&due),
            &sum_postings(&applied.remove(&key).ok_or("no settlement posting")?),
        )?;
    }
    if !applied.is_empty() {
        return Err("settlement without execution".into());
    }
    exact_cash(&sum_postings(&corrections), &posted)?;
    let mut orders = Vec::new();
    let mut ids = BTreeSet::new();
    for ev in decode(&h.origin, h.orders)? {
        let Event::OrderState {
            account,
            asset,
            order_id,
            listing,
            side,
            qty,
            filled,
            terminal,
            intent,
            limit,
            ..
        } = ev
        else {
            continue;
        };
        if !terminal
            || !assets.contains(&(account.clone(), view::scoped_key(asset.id())))
            || !ids.insert(order_id.clone())
        {
            return Err("missing or duplicate terminal lifecycle".into());
        }
        let [created, end] = *h.intervals.get(&order_id).ok_or("order clocks")?;
        let key = view::scoped_key(listing.id());
        let c = claims
            .get(&name(&key)?)
            .ok_or("missing measurement declaration")?;
        if created >= c.published
            || c.issued >= created
            || created > end
            || c.rule_sha256.len() != 64
        {
            return Err("order chronology".into());
        }
        let terminal = filled.ok_or("no terminal count")?;
        let fills = match joined.remove(&(account, order_id)) {
            Some(f) => f,
            None if terminal.is_zero() => Vec::new(),
            None => return Err("order without fills".into()),
        };
        let mut count = Q::zero();
        for f in &fills {
            if f.key != key
                || f.side != side
                || f.at < created
                || f.at > end
                || f.price.sub(&limit).is_positive()
            {
                return Err("invalid linked fill".into());
            }
            count = count.add(&f.quantity);
        }
        if count != terminal {
            return Err("incomplete fill chain".into());
        }
        let target = c.published.max(end);
        orders.push(Trial {
            key,
            action: Action {
                intent,
                limit,
                quantity: qty,
                touch: None,
            },
            side,
            terminal,
            created,
            end,
            target,
            fills,
        });
    }
    if orders.len() != h.intervals.len() || orders.is_empty() {
        return Err("unreconciled order population".into());
    }
    orders.sort_by_key(|o| o.created);
    let mut time = BTreeMap::<u64, Clock>::new();
    for (id, o) in orders.iter().enumerate() {
        time.entry(o.created).or_default().created.push(id);
        time.entry(o.end).or_default().terminal.push(id);
        time.entry(o.target).or_default().resolved.push(id);
    }
    let mut model = ResponseModel::new(2).map_err(err)?;
    let mut open = BTreeMap::new();
    let mut marked = BTreeMap::new();
    let mut ordinal = 0;
    let mut observations = Vec::new();
    let mut fitted_before = 0;
    for (at, step) in time {
        ordinal += 1;
        for i in step.created {
            let o = &orders[i];
            let ticker = name(&o.key)?;
            let c = &claims[&ticker];
            let schedule: Vec<_> = c
                .samples
                .iter()
                .map(|t| Sample {
                    at_ns: *t,
                    weight: 1.0,
                })
                .collect();
            let region = Region {
                lower: c.interval[0],
                upper: c.interval[1],
                inside: true,
            };
            let mut priors = BTreeMap::new();
            let mut chosen = None;
            for (id, m) in &sources {
                if id.split('/').next() != Some(c.source.as_str()) {
                    continue;
                }
                let s = m
                    .series
                    .project(
                        at.checked_sub(embargo_ns).ok_or("clock")?,
                        &m.window,
                        &schedule,
                    )
                    .map_err(|e| format!("{id} {i}: {e:?}"))?;
                let p = s.probability(region).map_err(err)?;
                if id == &c.source {
                    chosen = Some(p);
                }
                priors.insert(id,json!({"yes":p,"first":s.first_ns,"last":s.last_ns,"observed":s.observed,"mean":s.mean,"variance":s.variance}));
            }
            let yes = chosen.ok_or("missing public source")?;
            let issue = model
                .issue(ordinal, &o.action, &[1.0 - yes, yes])
                .map_err(err)?;
            // Save the forecasts before revealing a single outcome at this time.
            let report = json!({"id":i,"ticker":ticker,"source":c.source,"start":at,"last_label":fitted_before,"priors":priors,"buy_yes":o.side==Side::Buy,"limit":ratio(&o.action.limit),"qty":ratio(&o.action.quantity),"independent":issue.independent(),"joint":issue.joint()});
            open.insert(i, (issue, report));
        }
        ordinal += 1;
        for i in step.terminal {
            let (issue, report) = open.remove(&i).ok_or("terminal before issue")?;
            marked.insert(
                i,
                (
                    model
                        .terminate(issue, ordinal, &orders[i].terminal)
                        .map_err(err)?,
                    report,
                ),
            );
            fitted_before = at;
        }
        for i in step.resolved {
            let o = &orders[i];
            let (ticket, mut report) = marked.remove(&i).ok_or("settlement before terminal")?;
            let y = grade(public.get(&o.key).ok_or("no public final")?)?;
            model.settle(ticket, ordinal, y).map_err(err)?;
            fitted_before = at;
            report["result"] = json!({"yes":y,"at":at,"end":o.end,"volume":ratio(&o.terminal),"settled":settlement_times.get(&name(&o.key)?),
                "fills":o.fills.iter().map(|e|json!([e.at,ratio(&e.quantity),ratio(&e.price),ratio(&e.fee),ratio(&e.cash)])).collect::<Vec<_>>(),
                "cash":ratio(&sum_postings(&o.fills.iter().map(|f|f.cash.clone()).collect::<Vec<_>>()))});
            observations.push(report);
        }
    }
    if !open.is_empty() || !marked.is_empty() || observations.len() != orders.len() {
        return Err("right-censored study".into());
    }
    let orphan: Vec<_> = joined.into_values().flatten().map(|e| e.cash).collect();
    println!(
        "{}",
        json!({"scope":"historical logged actions; venue-time reconstruction, not issuance or counterfactual policy growth", "rows":observations,"keeper_settlements":keeper.len(),"fills":seen.len(),"orphan_fills":orphan.len(),"orphan_cash":ratio(&sum_postings(&orphan)),"cash":ratio(&posted),"fee_postings":ratio(&sum_postings(&fees)),"model_bits":model.parameters().map(f64::to_bits).collect::<Vec<_>>() })
    );
    Ok(())
}

pub(crate) fn run(args: &[String]) -> Result<(), String> {
    let [file] = args else {
        return Err("intervention PANEL.json".into());
    };
    let data = std::fs::read(file).map_err(|e| e.to_string())?;
    eprintln!("panel {}", digest_hex(&sha256_bytes(&data)));
    replay(serde_json::from_slice(&data).map_err(|e| e.to_string())?)
}
