//! Off the reaction lane, match each exercised order to its durable intent
//! and capture's transport receipt. A socket reply only wakes the reader.
use super::Timing;
use intake::transport::{self, WriteOutcome};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
    sync::mpsc::{channel, Sender},
    thread::{self, JoinHandle},
};
use tape::{
    record::{Envelope, Record},
    store::TapeReader,
};
use view::OrderRequest;

#[derive(Default)]
struct Leg {
    origin: String,
    deadline: u64,
    trigger: Option<(u64, u64)>,
    crossing_ns: u64,
    intent: Option<(u64, String, u64)>,
    receipt: Option<transport::Receipt>,
}

impl Leg {
    fn flushed(&self) -> Option<(u64, bool)> {
        let (input, trigger) = self.trigger?;
        let (_, _, deadline) = self.intent.as_ref()?;
        let receipt = self.receipt.as_ref()?;
        let end = receipt.write_end_monotonic_ns;
        (receipt.write_outcome == WriteOutcome::Flushed
            && self.crossing_ns <= trigger
            && input <= trigger
            && trigger <= receipt.write_start_monotonic_ns)
            .then_some((end, end < self.deadline.min(*deadline)))
    }

    fn observe(&mut self, env: &Envelope, receipt: transport::Receipt) -> Result<(), String> {
        let (seq, account, _) = self
            .intent
            .as_ref()
            .ok_or("transport without matching intent")?;
        if *seq != receipt.intent_seq
            || *account != receipt.account
            || self.origin != receipt.origin
            || self.receipt.is_some()
            || receipt.clone().into_frame()? != env.record
        {
            return Err("transport conflicts with the durable order identity".into());
        }
        self.receipt = Some(receipt);
        Ok(())
    }
}

struct Opportunity {
    future: bool,
    ids: Vec<String>,
}

#[derive(Default)]
struct Conversion {
    run: u64,
    recording: Option<u64>,
    legs: BTreeMap<String, Leg>,
    opportunities: BTreeMap<([u8; 32], u64), Opportunity>,
    displaced: usize,
}

impl Conversion {
    fn take(&mut self, env: &Envelope) -> Result<(), String> {
        if let Record::Began { run_id, .. } = &env.record {
            self.recording = Some(*run_id);
        }
        if self.recording != Some(self.run) {
            return Ok(());
        }
        match &env.record {
            Record::OrderIntent {
                client_order_id,
                origin,
                account,
                deadline_monotonic_ns,
                ..
            } => {
                if let Some(leg) = self.legs.get_mut(client_order_id) {
                    if leg.origin != *origin || leg.intent.is_some() {
                        return Err("conflicting intent for a qualified order".into());
                    }
                    leg.intent = Some((env.seq.0, account.clone(), *deadline_monotonic_ns));
                }
            }
            Record::Frame {
                channel,
                stream_id: 0,
                ..
            } if channel == transport::CHANNEL => {
                let receipt = transport::decode(env)?;
                if receipt.run_id != self.run {
                    return Err("transport from another run".into());
                }
                if let Some(leg) = self.legs.get_mut(&receipt.client_order_id) {
                    leg.observe(env, receipt)?;
                }
            }
            Record::Began { .. }
            | Record::Frame { .. }
            | Record::OrderOutcome { .. }
            | Record::Forecast { .. }
            | Record::EconomicDecision { .. }
            | Record::Word { .. }
            | Record::Stopped { .. } => {}
        }
        Ok(())
    }

    fn summary(&self) -> Value {
        let mut qualified = self.displaced;
        let mut dormant = 0;
        let mut emitted = 0;
        let mut latencies = Vec::new();
        let mut crossings = Vec::new();
        for opportunity in self.opportunities.values() {
            let mut newest = None;
            let mut crossing = None;
            let mut last = None;
            let mut complete = true;
            let mut timely = true;
            for id in &opportunity.ids {
                let leg = &self.legs[id];
                if leg.trigger.is_some() {
                    complete &= *crossing.get_or_insert(leg.crossing_ns) == leg.crossing_ns;
                }
                newest = newest.max(leg.trigger.map(|t| t.0));
                match leg.flushed() {
                    Some((end, valid)) => {
                        timely &= valid;
                        last = last.max(Some(end));
                    }
                    None => complete = false,
                }
            }
            if opportunity.future && newest.is_none() {
                dormant += 1;
                continue;
            }
            qualified += 1;
            if complete {
                if let (Some(input), Some(end), Some(start)) = (newest, last, crossing) {
                    crossings.push(end - start);
                    emitted += usize::from(timely);
                    latencies.push(end - input);
                }
            }
        }
        crossings.sort_unstable();
        let percentile = |permille: usize| {
            (crossings.len() * permille).div_ceil(1000).checked_sub(1).map(|i| crossings[i])
        };
        latencies.sort_unstable();
        let rank = (latencies.len() * 999).div_ceil(1000);
        let p999 = rank.checked_sub(1).map(|i| latencies[i]);
        json!({
            "run":self.run, "qualified_alternatives":qualified, "dormant_alternatives":dormant,
            "displaced_active":self.displaced,"all_legs_flushed_in_time":emitted,
            "conversion":(qualified>0).then(|| format!("{emitted}/{qualified}")),
            "all_legs_flushed":latencies.len(),
            "intent_legs":self.legs.values().filter(|l| l.intent.is_some()).count(),
            "transport_legs":self.legs.values().filter(|l| l.receipt.is_some()).count(),
            "crossing_to_last_flush_ns": {
                "samples": crossings.len(), "p50": percentile(500), "p99": percentile(990),
                "p999": percentile(999), "max": crossings.last(),
            },
            "latest_input_to_last_flush_p999_ns":p999
        })
    }
}

enum Event {
    Qualified {
        entries: Vec<([u8; 32], u64, String, Leg, bool)>,
        displaced: usize,
    },
    Trigger {
        id: String,
        deadline: u64,
        crossing: u64,
        input: u64,
        at: u64,
    },
    Read,
    Stop,
}

#[derive(Clone)]
pub(super) struct Tracker(Sender<Event>);

impl Tracker {
    pub(super) fn start(run: u64, tape: &Path) -> Result<(Self, JoinHandle<()>), String> {
        let (tx, rx) = channel();
        let path = tape.to_owned();
        let thread = thread::Builder::new()
            .name("order-transport".into())
            .spawn(move || {
                let mut state = Conversion {
                    run,
                    ..Conversion::default()
                };
                let mut reader = None;
                for event in rx {
                    let stop = matches!(event, Event::Stop);
                    match event {
                        Event::Qualified { entries, displaced } => {
                            state.displaced += displaced;
                            for (menu, column, id, leg, future) in entries {
                                let group = state
                                    .opportunities
                                    .entry((menu, column))
                                    .or_insert_with(|| Opportunity {
                                        future,
                                        ids: Vec::new(),
                                    });
                                group.ids.push(id.clone());
                                state.legs.insert(id, leg);
                            }
                        }
                        Event::Trigger {
                            id,
                            deadline,
                            crossing,
                            input,
                            at,
                        } => {
                            if let Some(leg) = state.legs.get_mut(&id) {
                                leg.deadline = leg.deadline.min(deadline);
                                leg.crossing_ns = crossing;
                                leg.trigger = Some((input, at));
                            }
                        }
                        Event::Read | Event::Stop => {
                            if !state.legs.is_empty() {
                                if let Err(reason) = read(&mut reader, &path, &mut state) {
                                    eprintln!("order transport evidence: {reason}");
                                }
                            }
                        }
                    }
                    eprintln!("{}", json!({"execution_conversion":state.summary()}));
                    if stop {
                        break;
                    }
                }
            })
            .map_err(|e| e.to_string())?;
        Ok((Self(tx), thread))
    }

    pub(crate) fn register(&self, orders: &[OrderRequest], record: &Value) {
        let future: BTreeSet<_> = record
            .get("branches")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .flat_map(|b| b["orders"].as_array().into_iter().flatten())
            .filter_map(Value::as_str)
            .collect();
        let displaced = record
            .get("displaced_active")
            .and_then(|v| v["alternatives"].as_array())
            .map(Vec::len);
        if orders.is_empty() && displaced.is_none() {
            return;
        }
        let entries = orders
            .iter()
            .filter_map(|order| {
                let decision = order.decision.as_ref()?;
                let leg = Leg {
                    origin: order.origin.clone(),
                    deadline: order.deadline_monotonic_ns,
                    ..Leg::default()
                };
                Some((
                    decision.menu,
                    decision.alternative,
                    order.client_order_id.clone(),
                    leg,
                    future.contains(order.client_order_id.as_str()),
                ))
            })
            .collect();
        let displaced = displaced.into_iter().sum();
        self.send(Event::Qualified { entries, displaced });
    }

    pub(super) fn trigger(&self, request: &OrderRequest, timing: &Timing) {
        self.send(Event::Trigger {
            id: request.client_order_id.clone(),
            deadline: request.deadline_monotonic_ns,
            crossing: timing.crossing_ns,
            input: timing.newest_input_ns,
            at: timing.triggered_ns,
        });
    }
    pub(super) fn read(&self) {
        self.send(Event::Read);
    }
    pub(super) fn stop(&self) {
        self.send(Event::Stop);
    }
    fn send(&self, event: Event) {
        if self.0.send(event).is_err() {
            eprintln!("order transport evidence worker stopped");
        }
    }
}

fn read(
    reader: &mut Option<TapeReader>,
    path: &Path,
    state: &mut Conversion,
) -> Result<(), String> {
    let reader = match reader {
        Some(reader) => reader,
        None => {
            reader.insert(TapeReader::open_with_rolling_limit(path, 0).map_err(|e| e.to_string())?)
        }
    };
    while let Some(env) = reader.read_next().map_err(|e| e.to_string())? {
        state.take(&env)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use tape::store::{TapeConfig, TapeWriter};

    #[test]
    fn only_durable_timely_flushes_convert_a_whole_alternative() {
        let path = std::env::temp_dir().join(format!(
            "wire-grant-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        ));
        let writer = TapeWriter::open(&path, TapeConfig::unbounded()).unwrap();
        writer
            .append_durable(Record::Began {
                run_id: 7,
                monotonic_clock: "test".into(),
                binary_sha256: [0; 32],
            })
            .unwrap();
        let mut state = Conversion {
            run: 7,
            ..Conversion::default()
        };
        let mut reader = None;
        let mut receipts = Vec::new();
        for (column, id, deadline, outcome) in [
            (0, "first", 100, WriteOutcome::Flushed),
            (0, "second", 100, WriteOutcome::Flushed),
            (1, "late", 80, WriteOutcome::Flushed),
            (2, "error", 100, WriteOutcome::Error),
        ] {
            state
                .opportunities
                .entry(([1; 32], column))
                .or_insert_with(|| Opportunity {
                    future: false,
                    ids: vec![],
                })
                .ids
                .push(id.into());
            state.legs.insert(
                id.into(),
                Leg {
                    origin: "test".into(),
                    deadline: 100,
                    trigger: Some((20, 30)),
                    crossing_ns: if column == 0 { 10 } else { 15 },
                    ..Leg::default()
                },
            );
            let intent = writer
                .append_durable(Record::OrderIntent {
                    client_order_id: id.into(),
                    origin: "test".into(),
                    account: "acct".into(),
                    asset: "asset".into(),
                    worst_debit: "1".into(),
                    worst_loss: "1".into(),
                    deadline_monotonic_ns: deadline,
                    payload: vec![],
                })
                .unwrap();
            receipts.push(transport::Receipt {
                schema: 1,
                intent_seq: intent.seq.0,
                run_id: 7,
                origin: "test".into(),
                account: "acct".into(),
                client_order_id: id.into(),
                write_start_monotonic_ns: 40,
                write_end_monotonic_ns: 80,
                write_outcome: outcome,
                response_monotonic_ns: None,
            });
        }
        read(&mut reader, &path, &mut state).unwrap();
        assert_eq!(state.summary()["conversion"], "0/3");
        let mut wrong = receipts[0].clone();
        wrong.intent_seq = receipts[1].intent_seq;
        let env = writer.append_durable(wrong.into_frame().unwrap()).unwrap();
        assert!(read(&mut reader, &path, &mut state).is_err());
        assert_eq!(state.summary()["transport_legs"], 0);
        assert!(env.seq.0 > receipts[1].intent_seq);
        for (i, receipt) in receipts.into_iter().enumerate() {
            writer
                .append_durable(receipt.into_frame().unwrap())
                .unwrap();
            read(&mut reader, &path, &mut state).unwrap();
            assert_eq!(
                state.summary()["all_legs_flushed_in_time"],
                usize::from(i >= 1)
            );
        }
        let summary = state.summary();
        assert_eq!(summary["conversion"], "1/3");
        assert_eq!(summary["all_legs_flushed"], 2);
        assert_eq!(summary["latest_input_to_last_flush_p999_ns"], 60);
        assert_eq!(summary["crossing_to_last_flush_ns"], json!({
            "samples": 2, "p50": 65, "p99": 70, "p999": 70, "max": 70,
        }));
        drop(reader);
        drop(writer);
        std::fs::remove_dir_all(path).unwrap();
    }
}
