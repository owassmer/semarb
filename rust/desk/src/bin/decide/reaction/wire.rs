//! Off the reaction lane, match each exercised order to its durable intent
//! and capture's transport receipt. A socket reply only wakes the reader.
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
    crossing_wall_ns: u64,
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

    fn observe_intent_payload(&mut self, payload: &[u8]) {
        if self.trigger.is_some() || payload.is_empty() {
            return;
        }
        let Ok(meta) = serde_json::from_slice::<Value>(payload) else {
            return;
        };
        let Some(admitted) = meta.get("admitted") else {
            return;
        };
        let Some(trigger_ns) = admitted.get("monotonic_ns").and_then(Value::as_u64) else {
            return;
        };
        let mut crossing_ns = trigger_ns;
        let mut crossing_wall_ns = 0;
        if let Some(ns) = admitted.get("wall_ns").and_then(Value::as_u64) {
            crossing_wall_ns = ns;
        }
        if let Some(raw_auth) = meta.get("authorized_request") {
            if let Ok(bytes) = serde_json::from_value::<Vec<u8>>(raw_auth.clone()) {
                if let Ok(exercise) = view::encoding::decode_all::<view::Exercise>(&bytes) {
                    if let Some(newest) = exercise
                        .reads
                        .iter()
                        .max_by_key(|read| read.stamp.monotonic_ns)
                    {
                        crossing_ns = newest.stamp.monotonic_ns;
                        crossing_wall_ns = newest.stamp.wall_ns;
                    }
                }
            }
        }
        self.trigger = Some((crossing_ns, trigger_ns));
        self.crossing_ns = crossing_ns;
        self.crossing_wall_ns = crossing_wall_ns;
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
                payload,
                ..
            } => {
                if let Some(leg) = self.legs.get_mut(client_order_id) {
                    if leg.origin != *origin || leg.intent.is_some() {
                        return Err("conflicting intent for a qualified order".into());
                    }
                    leg.intent = Some((env.seq.0, account.clone(), *deadline_monotonic_ns));
                    leg.observe_intent_payload(payload);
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
        let mut transmissions = Vec::new();
        for opportunity in self.opportunities.values() {
            let mut newest = None;
            let mut crossing = None;
            let mut last = None;
            let mut last_tx = Some(0u64);
            let mut complete = true;
            let mut timely = true;
            for id in &opportunity.ids {
                let leg = &self.legs[id];
                if leg.trigger.is_some() {
                    complete &= *crossing.get_or_insert(leg.crossing_ns) == leg.crossing_ns;
                }
                // The receipt may use application drain time where ingress
                // stamping is unavailable. Keep this interval distinct from
                // both monotonic flush time and raw hardware clock readings.
                let elapsed = leg.receipt.as_ref()
                    .and_then(|receipt| receipt.transmission.as_ref())
                    .and_then(|tx| tx.software_wall_ns)
                    .and_then(|end| end.checked_sub(leg.crossing_wall_ns))
                    .filter(|_| leg.crossing_wall_ns != 0);
                last_tx = last_tx.zip(elapsed).map(|(old, new)| old.max(new));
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
                    transmissions.extend(last_tx);
                    emitted += usize::from(timely);
                    latencies.push(end - input);
                }
            }
        }
        let distribution = |values: &mut [u64]| {
            values.sort_unstable();
            let rank = |permille: usize| {
                (values.len() * permille).div_ceil(1000).checked_sub(1).map(|i| values[i])
            };
            json!({"samples": values.len(), "p50":rank(500), "p99":rank(990),
                "p999":rank(999), "max":values.last()})
        };
        latencies.sort_unstable();
        let rank = (latencies.len() * 999).div_ceil(1000);
        let p999 = rank.checked_sub(1).map(|i| latencies[i]);
        let receipts = self.legs.values().filter_map(|leg| leg.receipt.as_ref());
        let bytes = receipts.clone().filter_map(|receipt| receipt.transmission.as_ref());
        let software = bytes.clone().filter(|tx| tx.software_wall_ns.is_some()).count();
        let device = bytes.filter(|tx| tx.hardware_raw_ns.is_some()).count();
        let attempted = receipts.count();
        json!({
            "run":self.run,
            "last_accepted_byte": {
                "kernel_software_samples":software, "missing_software":attempted - software,
                "device_raw_samples":device, "missing_device":attempted - device,
            }, "qualified_alternatives":qualified, "dormant_alternatives":dormant,
            "displaced_active":self.displaced,"all_legs_flushed_in_time":emitted,
            "conversion":(qualified>0).then(|| format!("{emitted}/{qualified}")),
            "all_legs_flushed":latencies.len(),
            "intent_legs":self.legs.values().filter(|l| l.intent.is_some()).count(),
            "transport_legs":self.legs.values().filter(|l| l.receipt.is_some()).count(),
            "crossing_to_last_flush_ns":distribution(&mut crossings),
            "crossing_receipt_to_last_kernel_tx_ns":distribution(&mut transmissions),
            "qualified_without_kernel_interval":qualified - transmissions.len(),
            "latest_input_to_last_flush_p999_ns":p999
        })
    }
}

enum Event {
    Qualified {
        entries: Vec<([u8; 32], u64, String, Leg, bool)>,
        displaced: usize,
    },
    Stop,
}

#[derive(Clone)]
pub(super) struct Tracker(Sender<Event>);

impl Tracker {
    #[cfg(test)]
    pub(super) fn inert() -> Self {
        Self(channel().0)
    }

    pub(super) fn start(
        run: u64,
        began_seq: u64,
        tape: &Path,
    ) -> Result<(Self, JoinHandle<()>), String> {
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
                            for (issuance, column, id, leg, future) in entries {
                                let group = state
                                    .opportunities
                                    .entry((issuance, column))
                                    .or_insert_with(|| Opportunity {
                                        future,
                                        ids: Vec::new(),
                                    });
                                group.ids.push(id.clone());
                                state.legs.insert(id, leg);
                            }
                            if !state.legs.is_empty() {
                                if let Err(reason) = read(&mut reader, &path, began_seq, &mut state)
                                {
                                    eprintln!("order transport evidence: {reason}");
                                }
                            }
                        }
                        Event::Stop => {
                            if !state.legs.is_empty() {
                                if let Err(reason) = read(&mut reader, &path, began_seq, &mut state)
                                {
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
        let issuance = tape::blob::sha256_bytes(record["issuance"].to_string().as_bytes());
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
                    issuance,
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
    began_seq: u64,
    state: &mut Conversion,
) -> Result<(), String> {
    let reader = match reader {
        Some(reader) => reader,
        None => reader.insert(
            TapeReader::open_at_custody(path, tape::record::Seq(began_seq))
                .map_err(|e| e.to_string())?,
        ),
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
                transmission: None,
                write_start_monotonic_ns: 40,
                write_end_monotonic_ns: 80,
                write_outcome: outcome,
                response_monotonic_ns: None,
            });
        }
        read(&mut reader, &path, 0, &mut state).unwrap();
        assert_eq!(state.summary()["conversion"], "0/3");
        let mut wrong = receipts[0].clone();
        wrong.intent_seq = receipts[1].intent_seq;
        let env = writer.append_durable(wrong.into_frame().unwrap()).unwrap();
        assert!(read(&mut reader, &path, 0, &mut state).is_err());
        assert_eq!(state.summary()["transport_legs"], 0);
        assert!(env.seq.0 > receipts[1].intent_seq);
        for (i, receipt) in receipts.into_iter().enumerate() {
            writer
                .append_durable(receipt.into_frame().unwrap())
                .unwrap();
            read(&mut reader, &path, 0, &mut state).unwrap();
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

    #[test]
    fn order_transport_reads_custody_lane_only_skipping_ledger_and_rolling_segments() {
        use tape::retention::StorageClass;
        let path = std::env::temp_dir().join(format!(
            "wire-custody-only-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        ));
        let writer = TapeWriter::open(&path, TapeConfig::unbounded()).unwrap();
        writer.activate_custody_lane().unwrap();
        writer
            .append_durable(Record::Began {
                run_id: 9,
                monotonic_clock: "test".into(),
                binary_sha256: [0; 32],
            })
            .unwrap();
        // Write both a permanent catalog frame (`ledger_*.zst`) and a rolling market frame
        // (`seg_*.zst`), then physically delete them on disk after sealing so any reader that
        // touches non-custody stores fails loudly.
        writer
            .append_with_class(
                Record::Frame {
                    origin: "kalshi".into(),
                    channel: "rest/markets".into(),
                    account: String::new(),
                    stream_id: 0,
                    direction: tape::record::Direction::In,
                    kind: 0,
                    payload: b"{}".to_vec(),
                },
                StorageClass::Permanent,
            )
            .unwrap();
        writer
            .append_with_class(
                Record::Frame {
                    origin: "kalshi".into(),
                    channel: "ws/book".into(),
                    account: String::new(),
                    stream_id: 1,
                    direction: tape::record::Direction::In,
                    kind: 0,
                    payload: b"{}".to_vec(),
                },
                StorageClass::Rolling,
            )
            .unwrap();
        let intent = writer
            .append_durable(Record::OrderIntent {
                client_order_id: "ord-custody".into(),
                origin: "kalshi".into(),
                account: "acct".into(),
                asset: "USD".into(),
                worst_debit: "1".into(),
                worst_loss: "1".into(),
                deadline_monotonic_ns: 100,
                payload: vec![],
            })
            .unwrap();
        let receipt = transport::Receipt {
            schema: 1,
            intent_seq: intent.seq.0,
            run_id: 9,
            origin: "kalshi".into(),
            account: "acct".into(),
            client_order_id: "ord-custody".into(),
            transmission: None,
            write_start_monotonic_ns: 40,
            write_end_monotonic_ns: 80,
            write_outcome: WriteOutcome::Flushed,
            response_monotonic_ns: None,
        };
        writer
            .append_durable(receipt.into_frame().unwrap())
            .unwrap();
        drop(writer);

        let mut deleted_non_custody = 0usize;
        for entry in std::fs::read_dir(&path).unwrap() {
            let p = entry.unwrap().path();
            if p.extension().and_then(|e| e.to_str()) == Some("zst") {
                if let Some(name) = p.file_name().and_then(|s| s.to_str()) {
                    if name.split('_').next() != Some("custody") {
                        std::fs::remove_file(&p).unwrap();
                        deleted_non_custody += 1;
                    }
                }
            }
        }
        assert!(
            deleted_non_custody >= 2,
            "test must physically delete both ledger_*.zst and seg_*.zst (deleted={deleted_non_custody})"
        );

        let mut state = Conversion {
            run: 9,
            ..Conversion::default()
        };
        state.opportunities.insert(
            ([2; 32], 0),
            Opportunity {
                future: false,
                ids: vec!["ord-custody".into()],
            },
        );
        state.legs.insert(
            "ord-custody".into(),
            Leg {
                origin: "kalshi".into(),
                deadline: 100,
                trigger: Some((20, 30)),
                crossing_ns: 10,
                ..Leg::default()
            },
        );
        let mut reader = None;
        read(&mut reader, &path, 0, &mut state).unwrap();
        assert_eq!(state.summary()["conversion"], "1/1");
        assert_eq!(state.summary()["intent_legs"], 1);
        assert_eq!(state.summary()["transport_legs"], 1);
        drop(reader);
        std::fs::remove_dir_all(path).unwrap();
    }

    #[test]
    fn order_transport_seeks_directly_to_began_seq_skipping_prior_runs_custody_files() {
        let path = std::env::temp_dir().join(format!(
            "wire-seek-began-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        ));
        // Run 1 seals custody_00000000.zst with an earlier run's Began + intent.
        {
            let writer = TapeWriter::open(&path, TapeConfig::unbounded()).unwrap();
            writer.activate_custody_lane().unwrap();
            writer
                .append_durable(Record::Began {
                    run_id: 1,
                    monotonic_clock: "test".into(),
                    binary_sha256: [0; 32],
                })
                .unwrap();
            writer
                .append_durable(Record::OrderIntent {
                    client_order_id: "ord-run1".into(),
                    origin: "kalshi".into(),
                    account: "acct".into(),
                    asset: "USD".into(),
                    worst_debit: "1".into(),
                    worst_loss: "1".into(),
                    deadline_monotonic_ns: 100,
                    payload: vec![],
                })
                .unwrap();
            writer.close("end run 1").unwrap();
        }
        // Run 2 starts in a fresh sealed custody segment (`custody_00000001.zst`).
        let began2_seq = {
            let writer = TapeWriter::open(&path, TapeConfig::unbounded()).unwrap();
            writer.activate_custody_lane().unwrap();
            let began2 = writer
                .append_durable(Record::Began {
                    run_id: 2,
                    monotonic_clock: "test".into(),
                    binary_sha256: [0; 32],
                })
                .unwrap();
            let intent2 = writer
                .append_durable(Record::OrderIntent {
                    client_order_id: "ord-run2".into(),
                    origin: "kalshi".into(),
                    account: "acct".into(),
                    asset: "USD".into(),
                    worst_debit: "1".into(),
                    worst_loss: "1".into(),
                    deadline_monotonic_ns: 100,
                    payload: vec![],
                })
                .unwrap();
            let receipt2 = transport::Receipt {
                schema: 1,
                intent_seq: intent2.seq.0,
                run_id: 2,
                origin: "kalshi".into(),
                account: "acct".into(),
                client_order_id: "ord-run2".into(),
                transmission: None,
                write_start_monotonic_ns: 40,
                write_end_monotonic_ns: 80,
                write_outcome: WriteOutcome::Flushed,
                response_monotonic_ns: None,
            };
            writer
                .append_durable(receipt2.into_frame().unwrap())
                .unwrap();
            writer.close("end run 2").unwrap();
            began2.seq.0
        };
        assert!(began2_seq > 0, "run 2 Began must follow run 1 records");
        // Physically remove Run 1's sealed custody segment so any O(N) seq-0 scan fails loudly.
        let run1_custody = path.join("custody_00000000.zst");
        assert!(run1_custody.exists(), "expected custody_00000000.zst from run 1");
        std::fs::remove_file(&run1_custody).unwrap();

        let mut state = Conversion {
            run: 2,
            ..Conversion::default()
        };
        state.opportunities.insert(
            ([3; 32], 0),
            Opportunity {
                future: false,
                ids: vec!["ord-run2".into()],
            },
        );
        state.legs.insert(
            "ord-run2".into(),
            Leg {
                origin: "kalshi".into(),
                deadline: 100,
                trigger: Some((20, 30)),
                crossing_ns: 10,
                ..Leg::default()
            },
        );
        let mut reader = None;
        read(&mut reader, &path, began2_seq, &mut state).unwrap();
        assert_eq!(state.summary()["conversion"], "1/1");
        assert_eq!(state.summary()["intent_legs"], 1);
        assert_eq!(state.summary()["transport_legs"], 1);
        drop(reader);
        std::fs::remove_dir_all(path).unwrap();
    }

    #[test]
    fn order_transport_reconstructs_trigger_and_crossing_from_durable_intent_payload() {
        use exact::name::{Agreement, Scoped};
        use exact::num::Q;
        use view::{encoding::Encoded as _, Act, Exercise, GuardSource, MarketRead, Stamp};

        let path = std::env::temp_dir().join(format!(
            "wire-payload-trigger-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        ));
        let writer = TapeWriter::open(&path, TapeConfig::unbounded()).unwrap();
        writer.activate_custody_lane().unwrap();
        let began = writer
            .append_durable(Record::Began {
                run_id: 11,
                monotonic_clock: "test".into(),
                binary_sha256: [0; 32],
            })
            .unwrap();

        let mk_exercise = |id: &str, reads: Vec<MarketRead>| -> Vec<u8> {
            let ex = Exercise {
                request: OrderRequest {
                    client_order_id: id.into(),
                    origin: "polymarket-us".into(),
                    account: Some("acct".into()),
                    act: Act::Enter {
                        listing: Agreement::of(Scoped::of(b"polymarket-us", b"m1")),
                        side: exact::schema::Side::Buy,
                        price: Q::one(),
                        quantity: Q::one(),
                        immediate: false,
                        post_only: true,
                        intent: view::OrderIntent::Open,
                    },
                    deadline_monotonic_ns: 200,
                    decision: None,
                    contingent: None,
                    guards: vec![],
                    semantic_guard: None,
                },
                reads,
            };
            let mut bytes = Vec::new();
            ex.encode(&mut bytes);
            bytes
        };

        // 1. Triggered order with a MarketRead crossing at mono=15, wall=1000, admitted at mono=25.
        let read_auth = mk_exercise(
            "ord-crossed",
            vec![MarketRead {
                source: GuardSource::Book {
                    origin: "polymarket-us".into(),
                    listing: Agreement::of(Scoped::of(b"polymarket-us", b"m1")),
                },
                stream_label: None,
                run: 11,
                slot: 0,
                cell_sequence: 1,
                epoch: None,
                stream_id: Some(1),
                generation: 1,
                version: [0; 32],
                cut: 1,
                stamp: Stamp {
                    wall_ns: 1_000,
                    monotonic_ns: 15,
                },
                valid_ns: None,
                max_age_ns: 5_000,
            }],
        );
        let crossed_payload = serde_json::to_vec(&json!({
            "admitted": { "cut": 1, "wall_ns": 1_010, "monotonic_ns": 25 },
            "authorized_request": read_auth,
        }))
        .unwrap();
        let intent_crossed = writer
            .append_durable(Record::OrderIntent {
                client_order_id: "ord-crossed".into(),
                origin: "polymarket-us".into(),
                account: "acct".into(),
                asset: "USD".into(),
                worst_debit: "1".into(),
                worst_loss: "1".into(),
                deadline_monotonic_ns: 200,
                payload: crossed_payload,
            })
            .unwrap();
        let receipt_crossed = transport::Receipt {
            schema: 1,
            intent_seq: intent_crossed.seq.0,
            run_id: 11,
            origin: "polymarket-us".into(),
            account: "acct".into(),
            client_order_id: "ord-crossed".into(),
            transmission: Some(transport::Transmission {
                connection: 1,
                first: 0,
                last: 100,
                software_wall_ns: Some(1_055),
                hardware_raw_ns: None,
            }),
            write_start_monotonic_ns: 30,
            write_end_monotonic_ns: 65,
            write_outcome: WriteOutcome::Flushed,
            response_monotonic_ns: None,
        };
        writer
            .append_durable(receipt_crossed.into_frame().unwrap())
            .unwrap();

        // 2. Adversarial order whose admitted.monotonic_ns (50) exceeds write_start (30) must
        //    NOT be forged into a timely flush.
        let bad_payload = serde_json::to_vec(&json!({
            "admitted": { "cut": 2, "wall_ns": 2_000, "monotonic_ns": 50 },
            "authorized_request": mk_exercise("ord-bad-clock", vec![]),
        }))
        .unwrap();
        let intent_bad = writer
            .append_durable(Record::OrderIntent {
                client_order_id: "ord-bad-clock".into(),
                origin: "polymarket-us".into(),
                account: "acct".into(),
                asset: "USD".into(),
                worst_debit: "1".into(),
                worst_loss: "1".into(),
                deadline_monotonic_ns: 200,
                payload: bad_payload,
            })
            .unwrap();
        let receipt_bad = transport::Receipt {
            schema: 1,
            intent_seq: intent_bad.seq.0,
            run_id: 11,
            origin: "polymarket-us".into(),
            account: "acct".into(),
            client_order_id: "ord-bad-clock".into(),
            transmission: None,
            write_start_monotonic_ns: 30,
            write_end_monotonic_ns: 65,
            write_outcome: WriteOutcome::Flushed,
            response_monotonic_ns: None,
        };
        writer
            .append_durable(receipt_bad.into_frame().unwrap())
            .unwrap();
        drop(writer);

        let mut state = Conversion {
            run: 11,
            ..Conversion::default()
        };
        for (col, id) in [(0u64, "ord-crossed"), (1u64, "ord-bad-clock")] {
            state.opportunities.insert(
                ([4; 32], col),
                Opportunity {
                    future: false,
                    ids: vec![id.into()],
                },
            );
            // Notice `trigger`, `crossing_ns`, and `crossing_wall_ns` start unset (as in live).
            state.legs.insert(
                id.into(),
                Leg {
                    origin: "polymarket-us".into(),
                    deadline: 200,
                    ..Leg::default()
                },
            );
        }
        let mut reader = None;
        read(&mut reader, &path, began.seq.0, &mut state).unwrap();
        let summary = state.summary();
        assert_eq!(summary["conversion"], "1/2");
        assert_eq!(summary["all_legs_flushed"], 1);
        assert_eq!(summary["all_legs_flushed_in_time"], 1);
        assert_eq!(summary["latest_input_to_last_flush_p999_ns"], 50);
        assert_eq!(
            summary["crossing_to_last_flush_ns"],
            json!({"samples": 1, "p50": 50, "p99": 50, "p999": 50, "max": 50})
        );
        assert_eq!(
            summary["crossing_receipt_to_last_kernel_tx_ns"],
            json!({"samples": 1, "p50": 55, "p99": 55, "p999": 55, "max": 55})
        );
        drop(reader);
        std::fs::remove_dir_all(path).unwrap();
    }
}
