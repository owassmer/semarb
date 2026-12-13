//! Retrospective execution control. Feed recorded keeper responses through
//! intake, cross-check terminal cumulative counts with distinct fills, then
//! reveal the action at creation and its outcome only at final update. These
//! are venue times reconstructed from history, NOT live issuance receipts.
use exact::num::Q;
use intake::Fold;
use latent::factor::{Action, Execution};
use serde::Deserialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use tape::record::{Direction, Envelope, Record, Seq};
use view::Event;

#[path = "intervention.rs"]
pub(super) mod intervention;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Response {
    channel: String,
    body: Value,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Archive {
    origin: String,
    orders: Response,
    fills: Response,
    // These are the archive's order and trade addresses, not row positions.
    intervals: BTreeMap<String, [u64; 2]>,
    fill_times: BTreeMap<String, u64>,
}

fn decode(origin: &str, response: Response) -> Result<Vec<Event>, String> {
    let mut f = Fold::declared().map_err(|e| e.to_string())?;
    let env = Envelope {
        seq: Seq(0),
        stamp: tape::clock::Stamp {
            wall_ns: 0,
            monotonic_ns: 0,
        },
        record: Record::Frame {
            stream_id: 1,
            origin: origin.into(),
            channel: response.channel,
            account: "member".into(),
            direction: Direction::In,
            kind: 200,
            payload: serde_json::to_vec(&response.body).map_err(|e| e.to_string())?,
        },
    };
    let out = f.take_projected(&env, |_| false);
    if let Some(e) = out.decode_error {
        return Err(format!("{e:?}"));
    }
    Ok(out.events)
}

#[derive(Default)]
struct At {
    created: Vec<(String, Action)>,
    settled: Vec<(String, Q)>,
}

fn replay(archive: Archive) -> Result<Value, String> {
    let mut timeline = BTreeMap::<u64, At>::new();
    let mut prints = BTreeMap::new();
    let mut trade_ids = BTreeSet::new();
    for ev in decode(&archive.origin, archive.fills)? {
        if let Event::Fill {
            account,
            order_id,
            trade_id,
            listing,
            qty,
            side,
            ..
        } = ev
        {
            let at = *archive.fill_times.get(&trade_id).ok_or("unknown fill")?;
            if !qty.is_positive() || !trade_ids.insert(trade_id) {
                return Err("bad or duplicate fill".into());
            }
            prints
                .entry((account, order_id))
                .or_insert_with(Vec::new)
                .push((at, listing, side, qty));
        }
    }
    let mut ids = BTreeSet::new();
    let mut outcomes = [0u64; 3];
    for ev in decode(&archive.origin, archive.orders)? {
        if let Event::OrderState {
            account,
            order_id,
            listing,
            qty,
            filled,
            terminal,
            limit,
            side,
            intent,
            ..
        } = ev
        {
            let [created, terminal_at] =
                *archive.intervals.get(&order_id).ok_or("unknown order")?;
            if !terminal || terminal_at < created || !ids.insert(order_id.clone()) {
                return Err("order scope or clock".into());
            }
            let volume = filled.ok_or("missing terminal cumulative quantity")?;
            let mut check = Q::zero();
            if let Some(fills) = prints.remove(&(account, order_id.clone())) {
                for (at, claim, direction, size) in fills {
                    if at < created || at > terminal_at || claim != listing || side != direction {
                        return Err("wrong order execution binding".into());
                    }
                    check = check.add(&size);
                }
            }
            if check != volume {
                return Err("terminal quantity differs from fills".into());
            }
            let kind = if volume.is_zero() {
                0
            } else if volume == qty {
                2
            } else {
                1
            };
            outcomes[kind] += 1;
            timeline.entry(created).or_default().created.push((
                order_id.clone(),
                Action {
                    intent,
                    limit,
                    quantity: qty,
                    touch: None,
                },
            ));
            timeline
                .entry(terminal_at)
                .or_default()
                .settled
                .push((order_id, volume));
        }
    }
    if ids.is_empty()
        || archive.intervals.len() != ids.len()
        || trade_ids.len() != archive.fill_times.len()
    {
        return Err("incomplete execution census".into());
    }
    let mut learner = Execution::default();
    let mut pending = BTreeMap::new();
    let mut labels = [0u32; 2];
    let mut historical_sse = 0.0;
    let mut simultaneous = 0u64;
    let mut ordinal = 0u64;
    for (at, mut events) in timeline {
        // Predict *all* tied actions before revealing any labels at this time.
        ordinal += 1;
        for (id, action) in events.created {
            let prior =
                (f64::from(labels[1]) + 0.5) / (1.0 + f64::from(labels[0]) + f64::from(labels[1]));
            let ticket = learner
                .issue(ordinal, &action)
                .map_err(|e| format!("{e:?}"))?;
            pending.insert(id, (ticket, prior, at));
        }
        ordinal += 1;
        events.settled.sort_by(|a, b| a.0.cmp(&b.0));
        for (id, volume) in events.settled {
            let (ticket, prior, start) = pending.remove(&id).ok_or("unissued lesson")?;
            simultaneous += u64::from(start == at);
            let any = !volume.is_zero();
            historical_sse += (prior - f64::from(any)).powi(2);
            labels[usize::from(any)] += 1;
            learner
                .resolve(ticket, ordinal, &volume)
                .map_err(|e| format!("{e:?}"))?;
        }
    }
    let (any, full) = learner.scores();
    let saved = learner.parameters().map(f64::to_bits).collect::<Vec<_>>();
    let restored =
        Execution::warm(ordinal + 1, &saved).map_err(|e| format!("order prior: {e:?}"))?;
    if !restored
        .parameters()
        .map(f64::to_bits)
        .eq(saved.iter().copied())
    {
        return Err("order prior mismatch".into());
    }
    if !pending.is_empty()
        || any.labels != outcomes.iter().sum::<u64>()
        || full.labels != outcomes[1] + outcomes[2]
    {
        return Err("execution exposure mismatch".into());
    }
    Ok(
        json!({"scope":"historical terminal orders, actions reconstructed at venue creation, not prospective or RFQ acceptance",
        "unfilled_partial_complete":outcomes,"same_timestamp":simultaneous,"distinct_fills":trade_ids.len(),
        "fills_without_order_in_scope":prints.values().map(Vec::len).sum::<usize>(),"any_fill":super::factors::score(any),
        "empirical_any_fill_sse":historical_sse,"complete_given_fill":super::factors::score(full),
        "weights_and_adagrad_bits":saved,"exclusive_cut":ordinal+1 }),
    )
}

pub(super) fn run(args: &[String]) -> Result<(), String> {
    let [file] = args else {
        return Err(super::USAGE.into());
    };
    let body = std::fs::read(file).map_err(|e| e.to_string())?;
    let archive: Archive = serde_json::from_slice(&body).map_err(|e| e.to_string())?;
    println!("{}", replay(archive)?);
    Ok(())
}
