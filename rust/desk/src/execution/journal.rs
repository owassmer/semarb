//! Incremental index of native identities. No inference by time proximity,
//! quantity, price, event window, or free-text bundle tag. Time orders the
//! receipts of an already identified path; it never creates its edges.
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use exact::cumulative::Cumulative;
use exact::schema::Side;
use proposer::q_to_ratio_string as ratio;
use serde::Serialize;
use serde_json::{json, Value};
use tape::blob::sha256_bytes;
use tape::record::{encode_envelope, Record};
use view::{scoped_key, AccountFact, AccountKey, DispatchOutcome, Event, Key, ReserveKey, View};

use super::{DecisionAudit, Reservations};
mod recovery;
use crate::{Desk, DeskError};
pub use recovery::{Boundary, FillReceipt, Recovery};

/// Monotonic readings from different run origins must not be subtracted.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct ReceiptTime {
    pub seq: u64,
    pub run: Option<u64>,
    pub wall_ns: u64,
    pub monotonic_ns: u64,
    /// Maximum across *all* envelopes in this run through this sequence.
    pub prefix_monotonic_ns: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Depth {
    pub leg: usize,
    pub book_seq: Option<u64>,
    pub trading_halted: bool,
    pub determined: bool,
    pub bid: Option<(String, String)>,
    pub ask: Option<(String, String)>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Execution {
    pub receipt: ReceiptTime,
    pub quantity: String,
    pub price: String,
    // Includes the whole sibling menu at this receipt, not a claim that
    // offsetting orders could in fact have executed at the displayed prices.
    pub sibling_depth: Vec<Depth>,
}

/// Model-facing physical observations. No cash, budget, keeper ID, account,
/// prediction target derived from balances, or invented queue position.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Observation {
    pub decision_seq: u64,
    pub origin: String,
    pub listing: Key,
    pub buy: bool,
    pub quantity: String,
    pub limit: String,
    pub depth_at_submission: Vec<Depth>,
    pub fill_receipt_order: Vec<FillReceipt>,
    pub leg: usize,
    pub leg_count: usize,
    pub submitted: Option<ReceiptTime>,
    pub dispatch: Vec<(ReceiptTime, String)>,
    pub fills: Vec<Execution>,
    pub cancellation_requests: Vec<ReceiptTime>,
    pub cancellations: Vec<ReceiptTime>,
    pub terminal: Option<ReceiptTime>,
    /// Some("0") requires an affirmative final zero. Missing is not a loss,
    /// a refusal by the counterparty, or an observed zero-fill trial.
    pub terminal_quantity: Option<String>,
    pub observed_through: u64,
    pub observed_at: Option<ReceiptTime>,
    /// Targets only. Never policy inputs, even when estimated at a later cut.
    pub first_usable: Option<ReceiptTime>,
    pub usable_retracted: Option<ReceiptTime>,
}

type Native = (AccountKey, String);

#[derive(Default)]
struct NativeOrder {
    clients: BTreeSet<String>,
    listing: Option<Key>,
    side: Option<Side>,
    states: Vec<ReceiptTime>,
    fills: BTreeMap<String, Execution>,
    cancels: Vec<ReceiptTime>,
}

#[derive(Default)]
struct Instruction {
    submit: Option<ReceiptTime>,
    dispatch: Vec<(ReceiptTime, DispatchOutcome)>,
    cancels: Vec<ReceiptTime>,
    cancel_targets: Vec<String>,
    closure: Vec<(ReceiptTime, Vec<String>, exact::num::Q)>,
    depth: Vec<Depth>,
    order: Option<Native>,
    wal: Option<[u8; 32]>,
    deadline: Option<u64>,
    transport: Option<(ReceiptTime, intake::transport::Receipt)>,
}

/// Decoded native order and execution occurrences stay in View. This index
/// only retains their lineage, including arrivals before an acknowledgement.
#[derive(Default)]
struct Index {
    clients: BTreeMap<ReserveKey, Instruction>,
    orders: BTreeMap<Native, NativeOrder>,
    trades: BTreeMap<(AccountKey, String), String>,
    stamps: BTreeMap<u64, ReceiptTime>,
    run: Option<u64>,
    run_id: Option<u64>,
    last: Option<ReceiptTime>,
}

impl Index {
    /// The capture stamp identifies an observation, not exchange arrival.
    /// A missing write receipt after a crash is uncertainty, not a refusal.
    fn transport(&mut self, env: &tape::record::Envelope, t: ReceiptTime) -> Result<(), String> {
        let r = intake::transport::decode(env)?;
        let key = (
            r.origin.clone(),
            r.account.clone(),
            r.client_order_id.clone(),
        );
        let i = self
            .clients
            .get_mut(&key)
            .ok_or("transport lacks scoped order")?;
        let submit = i.submit.ok_or("transport lacks durable intent")?;
        if r.intent_seq != submit.seq
            || t.run.is_none()
            || t.run != submit.run
            || Some(r.run_id) != self.run_id
            || r.write_start_monotonic_ns < submit.monotonic_ns
            || i.deadline.is_none_or(|d| r.write_start_monotonic_ns >= d)
            || i.transport.is_some()
            || i.wal.is_none()
        {
            return Err("stale, duplicate or foreign transport receipt".into());
        }
        let [(dispatch, status)] = i.dispatch.as_slice() else {
            return Err("transport needs unique dispatch".into());
        };
        if dispatch.run != t.run
            || dispatch.seq <= submit.seq
            || dispatch.seq >= t.seq
            || dispatch.monotonic_ns < r.write_end_monotonic_ns
            || r.response_monotonic_ns
                .is_some_and(|ns| ns > dispatch.monotonic_ns)
            || *status == DispatchOutcome::PreSendRefused
            || (*status != DispatchOutcome::WireUncertain && r.response_monotonic_ns.is_none())
        {
            return Err("dispatch contradicts transport".into());
        }
        i.transport = Some((t, r));
        Ok(())
    }

    fn requests(&self, instruction: Option<&Instruction>) -> Vec<ReceiptTime> {
        let Some(i) = instruction else {
            return Vec::new();
        };
        let mut rows = i.cancels.clone();
        if let Some(((origin, account, _), keeper)) = &i.order {
            for ((o, a, _), cancel) in &self.clients {
                if o == origin && a == account && cancel.cancel_targets.contains(keeper) {
                    rows.extend(cancel.submit);
                }
            }
        }
        rows.sort_by_key(|t| t.seq);
        rows.dedup();
        rows
    }

    fn bind(&mut self, key: &Native, client: &str) -> Result<(), String> {
        if client.is_empty() {
            return Ok(());
        }
        let ((origin, account, _), _) = key;
        let link = self
            .clients
            .entry((origin.clone(), account.clone(), client.to_owned()))
            .or_default();
        if link.order.as_ref().is_some_and(|order| order != key) {
            return Err("one client ID references distinct native orders".into());
        }
        link.order = Some(key.clone());
        let order = self.orders.entry(key.clone()).or_default();
        order.clients.insert(client.to_owned());
        if order.clients.len() != 1 {
            return Err("conflicting native client mapping".into());
        }
        Ok(())
    }

    fn event(
        &mut self,
        e: &Event,
        t: ReceiptTime,
        view: &View,
        audit: &DecisionAudit,
    ) -> Result<(), String> {
        match e {
            Event::OrderDispatched {
                origin,
                account,
                client_order_id,
                outcome,
            } => {
                self.clients
                    .entry((origin.clone(), account.clone(), client_order_id.clone()))
                    .or_default()
                    .dispatch
                    .push((t, *outcome));
            }
            Event::OrderState {
                origin,
                account,
                asset,
                listing,
                order_id,
                client_order_id,
                side,
                ..
            } => {
                if order_id.is_empty() {
                    return Err("native order without an ID".into());
                }
                let key = (
                    (origin.clone(), account.clone(), scoped_key(asset.id())),
                    order_id.clone(),
                );
                self.bind(&key, client_order_id)?;
                let row = self.orders.entry(key).or_default();
                if !listing.id().code().is_empty() {
                    row.identify(scoped_key(listing.id()), *side)
                        .map_err(|e| format!("{origin} order state at {}: {e}", t.seq))?;
                }
                row.states.push(t);
            }
            Event::Fill {
                origin,
                account,
                asset,
                listing,
                order_id,
                trade_id,
                qty,
                price,
                side,
                ..
            } => {
                if order_id.is_empty() || trade_id.is_empty() {
                    return Err("execution lacks native order or trade identity".into());
                }
                let pool = (origin.clone(), account.clone(), scoped_key(asset.id()));
                let trade = (pool.clone(), trade_id.clone());
                let key = (pool, order_id.clone());
                if self
                    .trades
                    .insert(trade, order_id.clone())
                    .is_some_and(|id| id != *order_id)
                {
                    return Err("trade identity changed native order".into());
                }
                let row = self.orders.entry(key).or_default();
                row.identify(scoped_key(listing.id()), *side)
                    .map_err(|e| format!("{origin} fill at {}: {e}", t.seq))?;
                let fills = &mut row.fills;
                let prior = fills.get(trade_id);
                if let Some(prior) = prior {
                    if ratio(qty) != prior.quantity || ratio(price) != prior.price {
                        return Err("conflicting execution economics".into());
                    }
                } else {
                    let sibling_depth = match row.clients.first() {
                        Some(client) => {
                            audit.depth(view, &(origin.clone(), account.clone(), client.clone()))
                        }
                        None => Vec::new(),
                    };
                    fills.insert(
                        trade_id.clone(),
                        Execution {
                            receipt: t,
                            quantity: ratio(qty),
                            price: ratio(price),
                            sibling_depth,
                        },
                    );
                }
            }
            Event::AccountEvidence {
                origin,
                account,
                asset,
                fact:
                    AccountFact::OrderCancellation {
                        order_id,
                        client_order_id,
                        ..
                    },
            } => {
                let key = (
                    (origin.clone(), account.clone(), scoped_key(asset.id())),
                    order_id.clone(),
                );
                self.bind(&key, client_order_id)?;
                self.orders.entry(key).or_default().cancels.push(t);
            }
            Event::AccountEvidence {
                origin,
                account,
                fact:
                    AccountFact::OrderPostingClosure {
                        client_order_id,
                        posting_ids,
                        remaining_debit,
                    },
                ..
            } => {
                self.clients
                    .entry((origin.clone(), account.clone(), client_order_id.clone()))
                    .or_default()
                    .closure
                    .push((t, posting_ids.clone(), remaining_debit.clone()));
            }
            // Only events which identify an order or carry a keeper clock
            // enter this index; the authoritative fold still consumes all events.
            Event::BalanceAttested { .. }
            | Event::PositionAttested { .. }
            | Event::CashPosting { .. }
            | Event::PositionEvidence { .. }
            | Event::AccountEvidence { .. } => {}
            Event::BookSnapshot { .. }
            | Event::BookUpdates { .. }
            | Event::TradePrint { .. }
            | Event::RfqSignal { .. }
            | Event::ListingDeclared { .. }
            | Event::AgreementTerms { .. }
            | Event::AccountTerms { .. }
            | Event::AccountLifecycle { .. }
            | Event::VenueTermDeclared(_)
            | Event::Determination { .. }
            | Event::SettlementFinalized { .. }
            | Event::StreamTick { .. }
            | Event::OfficialRelease { .. }
            | Event::LifecycleSignal { .. }
            | Event::ClockReading { .. }
            | Event::HistoryWindow { .. }
            | Event::SourceServed { .. }
            | Event::AccountSourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::Maintenance { .. }
            | Event::WordStated { .. }
            | Event::OrderSubmitted { .. }
            | Event::ForecastIssued { .. } => return Ok(()),
        }
        self.stamps.insert(t.seq, t);
        Ok(())
    }
}

impl NativeOrder {
    fn identify(&mut self, listing: Key, side: Side) -> Result<(), String> {
        if self.listing.as_ref().is_some_and(|l| l != &listing)
            || self.side.is_some_and(|s| s != side)
        {
            return Err(format!(
                "native order changed listing={} orientation={} prior_states={} prior_fills={}",
                self.listing.as_ref() != Some(&listing),
                self.side != Some(side),
                self.states.len(),
                self.fills.len()
            ));
        }
        self.listing = Some(listing);
        self.side = Some(side);
        Ok(())
    }
}

impl DecisionAudit {
    fn depth(&self, view: &View, key: &ReserveKey) -> Vec<Depth> {
        if let Some((seq, _)) = self.leg_by_client.get(key) {
            return self.decisions[seq]
                .orders
                .iter()
                .enumerate()
                .map(|(leg, o)| {
                    let b = view.book(&o.origin, &o.listing);
                    let level = |x: &exact::schema::BookLevel| (ratio(&x.price), ratio(&x.qty));
                    Depth {
                        leg,
                        book_seq: b.map(|v| v.cut),
                        trading_halted: view.is_in_maintenance(&o.origin),
                        determined: view.payout_fix(&o.listing).is_some(),
                        bid: b.and_then(|v| v.bids.first()).map(level),
                        ask: b.and_then(|v| v.asks.first()).map(level),
                    }
                })
                .collect();
        }
        Vec::new()
    }
}

/// The caller may append more receipts and ask again. A corrupt prefix cannot
/// continue, and a fresh instance fully checks every previous economic receipt.
pub struct ExecutionJournal {
    desk: Desk,
    audit: DecisionAudit,
    index: Index,
    failed: bool,
}

impl ExecutionJournal {
    pub fn open(tape: &Path, archive: Option<&Path>, blobs: Option<&Path>) -> Result<Self, String> {
        Ok(Self {
            desk: crate::persistence::open_desk(tape, archive, blobs)?,
            audit: DecisionAudit::new(tape, archive, blobs),
            index: Index::default(),
            failed: false,
        })
    }

    /// Only a physical, independently recomputed citation can label a
    /// prospective cohort. An uncited receipt cannot be joined by economics.
    pub fn public_arm(
        &self,
        decision_seq: u64,
    ) -> Result<Option<&crate::settlement::arm::PublicArm>, String> {
        if self.failed {
            return Err("invalid execution cursor".into());
        }
        let selection = self
            .audit
            .decisions
            .get(&decision_seq)
            .ok_or("not an economic decision")?;
        Ok(selection.approval.as_ref().map(|a| &a.arm))
    }

    pub(super) fn verify_request(
        &mut self,
        key: &intake::execution::DecisionKey,
    ) -> Result<Value, String> {
        if self.failed || self.audit.next > key.seq {
            return Err("reused or regressing decision receipt".into());
        }
        while self.audit.next <= key.seq {
            self.step()?.ok_or("decision outside published prefix")?;
        }
        let selected = self
            .audit
            .decisions
            .get(&key.seq)
            .filter(|s| s.key == *key)
            .ok_or("different physical decision")?;
        let refused = || json!({"decision":key,"refused":true});
        let Some(a) = &selected.approval else {
            return Ok(refused());
        };
        if !selected.admitted
            || self.index.run_id != a.certificate["run_id"].as_u64()
            || self.index.run != a.certificate["run_seq"].as_u64()
            || intake::admission::verify(self.desk.view(), key, &a.manifest, &a.certificate, 0)
                .is_err()
        {
            return Ok(refused());
        }
        Ok(json!({"decision":key,"execution":a.manifest,"certificate":a.certificate}))
    }

    pub fn step(&mut self) -> Result<Option<u64>, String> {
        if self.failed {
            return Err("execution cursor invalidated".into());
        }
        self.failed = true;
        let result = self.step_checked();
        self.failed = result.is_err();
        result
    }

    fn step_checked(&mut self) -> Result<Option<u64>, String> {
        let out = self
            .desk
            .step_observed(|e| {
                self.audit.observe(e).map_err(|why| {
                    DeskError::Tape(std::io::Error::new(std::io::ErrorKind::InvalidData, why))
                })?;
                if let Record::Began {run_id,..} = &e.record {
                    self.index.run = Some(e.seq.0);
                    self.index.run_id=Some(*run_id);
                    self.index.last = None;
                }
                let mut prefix_monotonic_ns = e.stamp.monotonic_ns;
                if let Some(last) = self.index.last {
                    prefix_monotonic_ns = prefix_monotonic_ns.max(last.prefix_monotonic_ns);
                }
                let t = ReceiptTime {
                    seq: e.seq.0,
                    run: self.index.run,
                    wall_ns: e.stamp.wall_ns,
                    monotonic_ns: e.stamp.monotonic_ns,
                    prefix_monotonic_ns,
                };
                self.index.last = Some(t);
                if matches!(&e.record,Record::Frame{origin,channel,..} if origin=="capture" && channel==intake::transport::CHANNEL){
                    self.index.transport(e,t).map_err(|why|DeskError::Tape(std::io::Error::new(std::io::ErrorKind::InvalidData,why)))?;
                }
                if let Record::OrderIntent {
                    deadline_monotonic_ns,
                    origin,
                    account,
                    client_order_id,
                    payload,
                    ..
                } = &e.record
                {
                    let client = (origin.clone(), account.clone(), client_order_id.clone());
                    let link = self.index.clients.entry(client).or_default();
                    link.deadline=Some(*deadline_monotonic_ns);
                    if link.submit.replace(t).is_some() || link.order.is_some() || !link.dispatch.is_empty() {
                        return Err(DeskError::Tape(std::io::Error::new(
                            std::io::ErrorKind::InvalidData,
                            "duplicate intent",
                        )));
                    }
                    link.wal = Some(sha256_bytes(&encode_envelope(e).map_err(DeskError::Tape)?));
                    if !payload.is_empty() {
                        let meta: Value = serde_json::from_slice(payload)
                            .map_err(|e| DeskError::Tape(e.into()))?;
                        if let Some(targets) = meta.get("cancel_order_ids") {
                            link.cancel_targets = serde_json::from_value(targets.clone())
                                .map_err(|e| DeskError::Tape(e.into()))?;
                            if link.cancel_targets.iter().any(String::is_empty) {
                                return Err(DeskError::Tape(std::io::Error::new(
                                    std::io::ErrorKind::InvalidData,
                                    "empty native cancellation target",
                                )));
                            }
                        }
                        if let Some(id) = meta.get("cancel_client_order_id") {
                            let id = id
                                .as_str()
                                .filter(|id| !id.is_empty() && *id != client_order_id)
                                .ok_or_else(|| {
                                    DeskError::Tape(std::io::Error::new(
                                        std::io::ErrorKind::InvalidData,
                                        "invalid cancel edge",
                                    ))
                                })?;
                            self.index
                                .clients
                                .entry((origin.clone(), account.clone(), id.to_owned()))
                                .or_default()
                                .cancels
                                .push(t);
                        }
                    }
                }
                Ok(())
            })
            .map_err(|e| e.to_string())?;
        let Some(out) = out else {
            return Ok(None);
        };
        if out.decode_error.is_some() {
            return Err(format!("invalid execution evidence at {}", out.cut));
        }
        let t = self
            .index
            .last
            .filter(|t| t.seq == out.cut)
            .ok_or("missing physical receipt")?;
        if self.desk.view().last_capital_change() == Some(t.seq) {
            self.index.stamps.insert(t.seq, t);
        }
        for event in &out.events {
            if let Event::OrderSubmitted {
                origin,
                account,
                client_order_id,
                ..
            } = event
            {
                let key = (origin.clone(), account.clone(), client_order_id.clone());
                let row = self
                    .index
                    .clients
                    .get_mut(&key)
                    .ok_or("submitted order lacks WAL receipt")?;
                row.depth = self.audit.depth(self.desk.view(), &key);
            }
            self.index.event(event, t, self.desk.view(), &self.audit)?;
        }
        Ok(Some(out.cut))
    }

    pub fn catch_up(&mut self) -> Result<u64, String> {
        while self.step()?.is_some() {}
        Ok(self.audit.next)
    }

    pub fn reservations(
        &mut self,
        seq: u64,
        prefix: &str,
        deadline: u64,
    ) -> Result<Reservations<'_>, String> {
        if self.failed {
            return Err("execution cursor invalidated".into());
        }
        self.audit.prepare(self.desk.view(), seq, prefix, deadline)
    }

    /// Group by actual decision receipt, retaining unsubmitted sibling legs.
    pub fn observations(&self) -> Result<Vec<Observation>, String> {
        if self.failed {
            return Err("execution cursor invalidated".into());
        }
        let mut rows = Vec::new();
        for (&seq, batch) in &self.audit.batches {
            for (leg, order) in self.audit.decisions[&seq].orders.iter().enumerate() {
                let instruction = batch.sent.get(&leg).and_then(|k| self.index.clients.get(k));
                let native = instruction.and_then(|i| i.order.as_ref());
                let execution = native.and_then(|k| self.index.orders.get(k));
                let mut fills = Vec::new();
                let mut cancellations = Vec::new();
                if let Some(row) = execution {
                    if row
                        .listing
                        .as_ref()
                        .is_some_and(|x| *x != scoped_key(order.listing.id()))
                        || row.side.is_some_and(|s| s != order.side)
                    {
                        return Err("keeper order differs from selected leg".into());
                    }
                    fills.extend(row.fills.values().cloned());
                    fills.sort_by_key(|f| f.receipt.seq);
                    cancellations.clone_from(&row.cancels);
                }
                let mut terminal = None;
                let mut terminal_quantity = None;
                if let Some((key, id)) = native {
                    if let Some(ledger) = self.desk.view().accounts().get(key) {
                        if !ledger.conflicts.is_empty() {
                            return Err("conflicting keeper observations".into());
                        }
                        if let Some(final_order) = ledger.orders.get(id).filter(|o| o.terminal) {
                            terminal = self.index.stamps.get(&final_order.cut).copied();
                            if let Some(Cumulative::Agrees { filled, .. }) =
                                ledger.check_order_cumulative(id)
                            {
                                terminal_quantity = Some(ratio(&filled));
                            }
                        }
                    }
                }
                let requests = self.index.requests(instruction);
                let fill_receipt_order = fills
                    .iter()
                    .map(|f| recovery::race(f.receipt.seq, &requests, &cancellations))
                    .collect();
                let mut first_usable = None;
                let mut usable_retracted = None;
                if let Some(key) = batch.sent.get(&leg) {
                    if let Some(r) = self
                        .desk
                        .view()
                        .capital_releases()
                        .iter()
                        .rfind(|r| r.clients.contains(key))
                    {
                        first_usable = Some(
                            *self
                                .index
                                .stamps
                                .get(&r.at)
                                .ok_or("unindexed capital release")?,
                        );
                        if let Some(seq) = r.retracted_at {
                            usable_retracted =
                                Some(*self.index.stamps.get(&seq).ok_or("unindexed correction")?);
                        }
                    } else if let Some(instruction) = instruction {
                        if let Recovery::NoExposure { receipt } = self.recovery(key, instruction) {
                            first_usable = Some(receipt);
                        }
                    }
                }
                rows.push(Observation {
                    decision_seq: seq,
                    origin: order.origin.clone(),
                    listing: scoped_key(order.listing.id()),
                    buy: matches!(order.side, Side::Buy),
                    quantity: ratio(&order.quantity),
                    limit: ratio(&order.limit_price),
                    depth_at_submission: instruction
                        .into_iter()
                        .flat_map(|i| i.depth.iter().cloned())
                        .collect(),
                    fill_receipt_order,
                    leg,
                    leg_count: batch.wires.len(),
                    submitted: instruction.and_then(|i| i.submit),
                    dispatch: instruction
                        .into_iter()
                        .flat_map(|i| {
                            i.dispatch
                                .iter()
                                .map(|(at, status)| (*at, format!("{status:?}")))
                        })
                        .collect(),
                    fills,
                    cancellation_requests: requests,
                    cancellations,
                    terminal,
                    terminal_quantity,
                    observed_through: self.audit.next,
                    observed_at: self.index.last,
                    first_usable,
                    usable_retracted,
                });
            }
        }
        Ok(rows)
    }

    /// Whole-basket observations, never reconstructed as independent fills. The
    /// policy label is supplied by the registering experiment, not a digest of
    /// private keeper terms. Replay is transactional at the exclusive cut.
    pub fn update_continuations(
        &self,
        population: &mut crate::settlement::continuation::Continuations,
        policy: impl Fn(u64) -> Result<[u8; 32], String>,
    ) -> Result<(), String> {
        let tape = self.audit.tape.ok_or("missing intervention tape origin")?;
        population.update_by(tape, &self.observations()?, policy)
    }

    /// Publish to a caller-selected private file only. On restart, verify
    /// original bytes rather than replacing the artifact. Stdout is aggregate.
    pub fn publish(&self, file: Option<&Path>) -> Result<Value, String> {
        let doc = self.receipt()?;
        let digest = crate::persistence::input_identity_digest(&doc)?;
        if let Some(file) = file {
            let path = if file.is_absolute() {
                file.to_owned()
            } else {
                std::env::current_dir()
                    .map_err(|e| e.to_string())?
                    .join(file)
            };
            crate::persistence::comparison_file(&path, false, |w| {
                serde_json::to_writer(w, &doc).map_err(|e| e.to_string())
            })?;
        }
        Ok(
            json!({"cut":self.audit.next,"sha256":tape::blob::digest_hex(&digest),
            "decisions":self.audit.decisions.len(),"baskets":self.audit.batches.len(),"legs":self.audit.leg_by_client.len(),
            "write_attempts":self.index.clients.values().filter(|v|v.transport.is_some()).count(),
            "release_episodes":self.desk.view().capital_releases().len(),
            "retractions":self.desk.view().capital_releases().iter().filter(|r|r.retracted_at.is_some()).count(),
            "intents":self.audit.clients.len(),"native_orders":self.index.orders.len(),"trades":self.index.trades.len(),
            "order_ids_without_state":self.index.orders.values().filter(|o|o.states.is_empty()).count(),
            "accounts_with_conflicts":self.desk.view().accounts().values().filter(|l|!l.conflicts.is_empty()).count()}),
        )
    }

    /// Private replay receipt. Never pass it to a model; observations() is the
    /// independent intervention projection. Settlement is a claim-level edge:
    /// do not allocate one net settlement to every overlapping order.
    pub fn receipt(&self) -> Result<Value, String> {
        if self.failed {
            return Err("execution cursor invalidated".into());
        }
        let mut ledgers = Vec::new();
        for (key, ledger) in self.desk.view().accounts() {
            let mut postings = BTreeMap::new();
            for p in ledger.posting_inputs.values() {
                postings.insert(
                    &p.posting_id,
                    (p.order_id.as_ref(), &p.record_id, p.occurrence_id),
                );
            }
            for p in ledger.order_fee_inputs.values() {
                postings.insert(
                    &p.posting_id,
                    (Some(&p.order_id), &p.record_id, p.occurrence_id),
                );
            }
            let posting_rows:Vec<_>=ledger.postings.values().map(|p|{
                let cause=postings.get(&p.posting_id);
                let execution=ledger.execution_postings.get(&p.posting_id).map(|(order,trade)|(order,trade))
                    .or_else(||cause.and_then(|(order,trade,_)|order.map(|o|(o,*trade))));
                json!({"posting":p.posting_id,"kind":p.kind,"amount":ratio(&p.amount),"seq":p.cut,
                "order_execution":execution,"cause":cause,"claim":ledger.posting_inputs.get(&p.posting_id).map(|post|scoped_key(post.listing.id())),
                "term":ledger.posting_terms.get(&p.posting_id).map(|e|e.term_id)})}).collect();
            let settlements:Vec<_>=ledger.settlement_claims.values().map(|s|json!({"claim":scoped_key(s.listing.id()),"record":s.record_id,"posting":s.posting_id,"occurrence":s.occurrence_id,"seq":s.received_cut,"cash":s.applied_cash.as_ref().map(ratio)})).collect();
            let cycles = match ledger.claim_cash() {
                Ok(groups) => {
                    json!({"groups":groups.iter().map(|(name,g)|json!({"claim":name,"postings":g.postings.keys().collect::<Vec<_>>(),"trades":g.trades,"without_principal":g.without_principal,"without_matching_commission":g.without_matching_commission,"discharges":g.discharges,"net":ratio(&g.net())})).collect::<Vec<_>>()})
                }
                Err(reason) => json!({"refused":reason}),
            };
            let mut orders = Vec::new();
            for ((_, id), row) in self
                .index
                .orders
                .iter()
                .filter(|((pool, _), _)| pool == key)
            {
                let cumulative = ledger.check_order_cumulative(id);
                let terminal_quantity = if let Some(Cumulative::Agrees { filled, .. }) = cumulative
                {
                    Some(ratio(&filled))
                } else {
                    None
                };
                let fills:Vec<_>=row.fills.iter().map(|(trade,f)|json!({"id":trade,"execution":f,"reported_fee":ledger.reported_commission(trade).as_ref().map(ratio)})).collect();
                orders.push(json!({"order":id,"clients":row.clients,"claim":row.listing,"states":row.states,"terminal_quantity":terminal_quantity,"fills":fills,"cancelled":row.cancels}));
            }
            ledgers.push(json!({"pool":key,"claim_cash":cycles,"orders":orders,"postings":posting_rows,"settlements":settlements,"conservation":ledger.conflicts.is_empty() && matches!(self.desk.view().check_account_conservation(&key.0,&key.1),exact::certificate::Verdict::Established{..}),"conflicts":ledger.conflicts.len()}));
        }
        let clients:Vec<_>=self.index.clients.iter().map(|(k,v)|json!({"key":k,"submitted":v.submit,"wal":v.wal,"order":v.order,"transport":v.transport,
            "closures":v.closure.iter().map(|(t,posts,debit)|json!([t,posts,ratio(debit)])).collect::<Vec<_>>(),
            "recovery":self.recovery(k,v),"cancel_requests":self.index.requests(Some(v)),"cancel_targets":v.cancel_targets,"dispatch":v.dispatch.iter().map(|(t,d)|json!([t,format!("{d:?}")])).collect::<Vec<_>>() })).collect();
        let decisions:Vec<_>=self.audit.decisions.iter().map(|(seq,s)|json!({"receipt":s.key,"eligible":s.admitted,"legs":s.orders.len(),"basket":self.audit.batches.get(seq).map(|b|json!({"id":b.id,"sent":b.sent}))})).collect();
        let capital=self.desk.view().capital_releases().iter().map(|r|json!({"clients":r.clients,"at":r.at,"retracted_at":r.retracted_at,"inventory":r.inventory,"available":r.available,"net":ratio(&r.cash.net()),"shortfall":ratio(&r.cash.shortfall()),"postings":r.cash.postings.keys().collect::<Vec<_>>() })).collect::<Vec<_>>();
        Ok(
            json!({"schema":1,"tape":self.audit.tape,"cut":self.audit.next,"decisions":decisions,"clients":clients,"accounts":ledgers,"observed":self.observations()?,"capital_releases":capital}),
        )
    }
}
