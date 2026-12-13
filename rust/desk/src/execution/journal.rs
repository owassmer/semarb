//! Incremental index of native identities. No inference by time proximity,
//! quantity, price, event window, or free-text bundle tag. Time orders the
//! receipts of an already identified path; it never creates its edges.
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use exact::cumulative::Cumulative;
use exact::num::{Cmp, Q};
use exact::schema::Side;
use proposer::q_to_ratio_string as ratio;
use serde::Serialize;
use serde_json::{json, Value};
use tape::blob::sha256_bytes;
use tape::record::{encode_envelope, Record};
use view::{scoped_key, AccountFact, AccountKey, DispatchOutcome, Event, Key, ReserveKey, View};

use super::{DecisionAudit, Preparation, Reservations};
mod capital;
mod claims;
mod recovery;
mod recovery_panel;
use recovery_panel::Recovered;
use crate::{Desk, DeskError};
pub use recovery::{Boundary, FillReceipt, Recovery};

/// Frozen public outcome of the precommitted whole intervention. Not an input
/// to its own prediction. No account, balance, price of money or loss cap.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ReleaseTrial {
    pub decision_seq: u64,
    pub arm: [u8; 32],
    pub treatment: [u8; 32],
    pub horizon_ns: u64,
    pub success: bool,
    pub observed_at: u64,
}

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
    requests: Vec<ReceiptTime>,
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
    feedback: Feedback,
    pending_trials: BTreeSet<(u64, u64)>,
}

#[derive(Default)]
pub(crate) struct Feedback {
    pub(crate) policies: crate::economic::policy::successor::Book,
    capital: capital::Capital,
    // A native book and its mirror in the same issuance offer one
    // intervention. Unrelated books in that issuance remain available.
    committed: BTreeMap<(u64, String, Key), u64>,
    trials: BTreeMap<u64, ReleaseTrial>,
    floors: BTreeMap<u64, (u64, Q)>,
    corrections: BTreeMap<u64, u64>,
    recovered: BTreeMap<u64, Recovered>,
}
impl Feedback {
    fn retracted(&self, id: u64, cut: u64) -> bool {
        self.corrections.get(&id).is_some_and(|&seq| seq < cut)
    }

    fn posted_net(&self, cut: u64) -> BTreeMap<u64, String> {
        self.trials.range(..cut)
            .filter(|&(&id, trial)| trial.observed_at <= cut && !self.retracted(id, cut))
            .filter_map(|(&id, _)| self.recovered.get(&id).map(|path| (id, ratio(&path.net))))
            .collect()
    }

    /// For success Y with conditional probability at least p, (2-Y)/(2-p)
    /// has conditional expectation <= 1. Test nonoverlapping trials only,
    /// ordered by their deciding prefix. Empty history is the identity, not
    /// evidence against a new action. A crossing cannot be undone by a win.
    pub(crate) fn evaluate(&self, arm: [u8; 32], cut: u64, alpha: &Q) -> Result<Value, String> {
        let mut available = 0;
        let mut e = Q::one();
        let mut n = 0;
        let mut hits = 0;
        for (&id, trial) in self.trials.range(..cut).filter(|(_, r)| r.arm == arm) {
            let (start, p) = self
                .floors
                .get(&trial.decision_seq)
                .ok_or("missing decision floor")?;
            if *start < available {
                continue;
            }
            if trial.observed_at > cut {
                break;
            }
            available = trial.observed_at;
            n += 1;
            // A correction removes credit at its own prefix. Keep the
            // original exposure and overlap in the sequential test.
            let hit = trial.success && !self.retracted(id, cut);
            hits += u64::from(hit);
            let two = Q::from_u64(2);
            e = proposer::qmath::q_div(
                &e.mul(&Q::from_u64(if hit { 1 } else { 2 })),
                &two.sub(p),
            )
            .map_err(|x| x.to_string())?;
            if e.mul(alpha).compare(&Q::one()) != Cmp::Less {
                return Err("precommitted transport rejected by observed interventions".into());
            }
        }
        Ok(json!({"completed":n,"hits":hits,"e_value":ratio(&e),"alpha":ratio(alpha)}))
    }
    fn interrupt(&mut self, pending: &mut BTreeSet<(u64, u64)>, cut: u64) -> Result<(), String> {
        for (_, id) in std::mem::take(pending) {
            let trial = self
                .trials
                .get_mut(&id)
                .ok_or("interrupted unregistered arm")?;
            trial.success = false;
            trial.observed_at = cut;
        }
        Ok(())
    }
}

#[cfg(test)]
#[test]
fn paid_feedback_is_not_an_entry_ticket_and_failure_cannot_be_filtered() {
    let mut f = Feedback::default();
    let arm = [2; 32];
    let alpha = intake::forecast::number("1/20").unwrap();
    assert_eq!(f.evaluate(arm, 0, &alpha).unwrap()["completed"], 0);
    for i in 1..=7 {
        let id = i * 4;
        f.trials.insert(
            id,
            ReleaseTrial {
                decision_seq: id,
                arm,
                treatment: [4; 32],
                horizon_ns: 1,
                success: false,
                observed_at: id + 3,
            },
        );
        f.floors.insert(id, (id - 1, Q::one()));
    }
    assert_eq!(f.evaluate(arm, 10, &alpha).unwrap()["completed"], 1);
    assert!(f.evaluate(arm, 32, &alpha).is_err());
    assert!(f.evaluate([3; 32], 32, &alpha).is_ok());
    f.trials.get_mut(&4).unwrap().observed_at = u64::MAX;
    assert_eq!(f.evaluate(arm, 32, &alpha).unwrap()["completed"], 0);
    f.interrupt(&mut BTreeSet::from([(5, 4)]), 7).unwrap();
    assert!(f.evaluate(arm, 32, &alpha).is_err());
    f.trials.get_mut(&4).unwrap().success = true;
    f.corrections.insert(4, 9);
    assert_eq!(f.evaluate(arm, 9, &alpha).unwrap()["hits"], 1);
    let corrected = f.evaluate(arm, 10, &alpha).unwrap();
    assert_eq!(corrected["completed"], 1);
    assert_eq!(corrected["hits"], 0);
    assert_eq!(corrected["e_value"], "2");
    assert!(f.evaluate(arm, 32, &alpha).is_err());
}

impl Index {
    /// The capture stamp identifies an observation, not exchange arrival.
    /// A missing write receipt after a crash is uncertainty, not a refusal.
    fn transport(&mut self, env: &tape::record::Envelope, t: ReceiptTime, audit: &DecisionAudit) -> Result<(), String> {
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
        if let Some(&leg) = audit.leg_by_client.get(&key) {
            self.feedback.capital.report(leg, t.seq, t.seq);
        }
        Ok(())
    }

    fn requests(&self, instruction: Option<&Instruction>) -> Vec<ReceiptTime> {
        let Some(i) = instruction else {
            return Vec::new();
        };
        let mut rows = i.cancels.clone();
        if let Some(order) = i.order.as_ref().and_then(|key| self.orders.get(key)) {
            rows.extend(&order.requests);
        }
        rows.sort_by_key(|t| t.seq);
        rows.dedup();
        rows
    }

    fn bind(&mut self, key: &Native, client: &str, audit: &DecisionAudit, seq: u64) -> Result<(), String> {
        if client.is_empty() {
            return Ok(());
        }
        let ((origin, account, _), _) = key;
        let id = (origin.clone(), account.clone(), client.to_owned());
        let link = self.clients.entry(id.clone()).or_default();
        if link.order.as_ref().is_some_and(|order| order != key) {
            return Err("one client ID references distinct native orders".into());
        }
        let first = link.order.is_none();
        link.order = Some(key.clone());
        let order = self.orders.entry(key.clone()).or_default();
        order.clients.insert(client.to_owned());
        if order.clients.len() != 1 {
            return Err("conflicting native client mapping".into());
        }
        if let Some(&leg) = audit.leg_by_client.get(&id).filter(|_| first) {
            let prior = order.states.iter().chain(&order.cancels).chain(&order.requests)
                .chain(order.fills.values().map(|fill| &fill.receipt));
            for receipt in prior {
                self.feedback.capital.report(leg, receipt.seq, seq);
            }
        }
        Ok(())
    }

    fn native_report(&mut self, key: &Native, audit: &DecisionAudit, seq: u64) {
        let ((origin, account, _), _) = key;
        if let Some(client) = self.orders[key].clients.first() {
            let id = (origin.clone(), account.clone(), client.clone());
            if let Some(&leg) = audit.leg_by_client.get(&id) {
                self.feedback.capital.report(leg, seq, seq);
            }
        }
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
                let client=(origin.clone(),account.clone(),client_order_id.clone());
                if matches!(outcome,DispatchOutcome::Accepted|DispatchOutcome::WireUncertain){
                    self.retract_unexposed(audit,&client,t.seq);
                }
                self.dispatch_evidence(&client, *outcome, t.seq, audit, view);
                self.clients.entry(client).or_default().dispatch.push((t,*outcome));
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
                self.retract_unexposed(audit,&(origin.clone(),account.clone(),client_order_id.clone()),t.seq);
                self.bind(&key, client_order_id, audit, t.seq)?;
                let row = self.orders.entry(key.clone()).or_default();
                if !listing.id().code().is_empty() {
                    row.identify(scoped_key(listing.id()), *side)
                        .map_err(|e| format!("{origin} order state at {}: {e}", t.seq))?;
                }
                row.states.push(t);
                self.native_report(&key, audit, t.seq);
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
                let row = self.orders.entry(key.clone()).or_default();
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
                    self.native_report(&key, audit, t.seq);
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
                self.bind(&key, client_order_id, audit, t.seq)?;
                self.orders.entry(key.clone()).or_default().cancels.push(t);
                self.native_report(&key, audit, t.seq);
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
                let key = (origin.clone(), account.clone(), client_order_id.clone());
                if let Some(&leg) = audit.leg_by_client.get(&key) {
                    self.feedback.capital.report(leg, t.seq, t.seq);
                }
                self.clients
                    .entry(key)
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
    fn retract_unexposed(&mut self,audit:&DecisionAudit,key:&ReserveKey,seq:u64){
        if let Some(&(decision,leg))=audit.leg_by_client.get(key) {
            if self.feedback.recovered.get(&decision).is_some_and(|r|r.unexposed.contains(&leg)) {
                self.feedback.corrections.entry(decision).or_insert(seq);
            }
        }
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
                    let b=view.current_utc().and_then(|at|view.execution_book(&o.origin,&o.listing,&at));
                    let level=|side|b.as_ref().and_then(|v|v.touch(side)).map(|(price,qty)|(ratio(&price),ratio(&qty)));
                    Depth {
                        leg,
                        book_seq: b.as_ref().map(|v|v.authority.cut),
                        trading_halted: view.is_in_maintenance(&o.origin),
                        determined: view.payout_fix(&o.listing).is_some(),
                        bid:level(Side::Buy),
                        ask:level(Side::Sell),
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
    feed: Option<super::scheduler::Feed>,
    production: Option<Box<crate::persistence::PolicyContext>>,
    latest_issue: Option<u64>,
    funding_trigger: Option<u64>,
    archive: Option<std::path::PathBuf>,
    tape_dir: std::path::PathBuf,
    desk: Desk,
    audit: DecisionAudit,
    index: Index,
    failed: bool,
}

impl ExecutionJournal {
    pub fn open(tape: &Path, archive: Option<&Path>, blobs: Option<&Path>) -> Result<Self, String> {
        Ok(Self {
            feed: None,
            production: None,
            latest_issue: None,
            funding_trigger: None,
            archive: archive.map(Path::to_owned),
            tape_dir: tape.to_owned(),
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
        Ok(selection.approval.as_ref().filter(|a|a.opens_trial()).map(|a| &a.arm))
    }

    pub fn desk(&self) -> &Desk {
        &self.desk
    }
    pub(crate) fn report(self) -> crate::persistence::ReplayReport {
        self.audit.report
    }
    /// Select from the same incremental economic cursor used to reconstruct
    /// subsequent durable decisions. No tape reopen at dispatch.
    pub fn select(
        &mut self,
    ) -> Result<(Option<crate::economic::EconomicDecision>, Vec<Value>), String> {
        if self.failed {
            return Err("invalid execution cursor".into());
        }
        if let Some(context) = &mut self.production {
            if !context.publications_ready(self.desk.view())? {
                return Err("live decision preceded source compilation".into());
            }
            context.select(
                &self.desk,
                &self.tape_dir,
                self.archive.as_deref(),
                &self.index.feedback,
            )
        } else {
            self.audit
                .cursor
                .select(self.audit.next, &self.index.feedback)
        }
    }

    /// Only a published, exclusive watermark, never a decision or a waiver.
    pub(super) fn advance_prefix(&mut self, cut: u64) -> Result<(), String> {
        if self.failed || cut < self.audit.next {
            return Err("regressing verifier watermark".into());
        }
        while self.audit.next < cut {
            self.step()?.ok_or("unpublished verifier prefix")?;
        }
        self.audit.cursor.warm(cut)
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
            || self.audit.blocked(self.desk.view(), key.seq)
            || self.audit.current != Some(key.seq)
            || self.index.run_id != a.certificate["run_id"].as_u64()
            || self.index.run != a.certificate["run_seq"].as_u64()
            || intake::admission::verify(self.desk.view(), key, &a.manifest, &a.certificate, 0)
                .is_err()
        {
            return Ok(refused());
        }
        Ok(json!({"decision":key,"execution":a.manifest,"certificate":a.certificate}))
    }

    fn replay_published(&mut self, cut: u64) -> Result<(), String> {
        if self.audit.next > cut {
            return Err("live sequencer regressed during attachment".into());
        }
        while self.audit.next < cut {
            self.step()?.ok_or("published prefix ended before live barrier")?;
        }
        Ok(())
    }

    /// Each attachment covers a fixed, published archive prefix. During
    /// bootstrap only, an overrun can be bridged from that exact position
    /// to a fresh subscription. No queued or unverified bytes are reused.
    pub fn live(tape: &Path, archive: Option<&Path>, blobs: Option<&Path>) -> Result<Self, String> {
        let mut journal = Self::open(tape, archive, blobs)?;
        journal.production = Some(Box::default());
        let cold = tape::live::Client::connect(tape).map_err(|e| e.to_string())?.cut();
        journal.replay_published(cold)?;
        journal.warm_live()?;
        loop {
            let start = journal.audit.next;
            let client = tape::live::Client::connect(tape).map_err(|e| e.to_string())?;
            let attached = client.cut();
            let feed = tape::live::Intake::start(client).map_err(|e| e.to_string())?;
            journal.replay_published(attached)?;
            journal.warm_live()?;
            match feed.received_cut() {
                Ok(_) => {
                    journal.feed = Some(super::scheduler::Feed::new(feed));
                    break;
                }
                Err(_) if attached > start => {
                    eprintln!("selector replayed [{start},{attached}), renewing lost bootstrap subscription");
                }
                Err(error) => return Err(error.to_string()),
            }
        }
        journal.latest_issue = journal.production.as_ref().and_then(|c|c.issue());
        journal.funding_trigger = journal.production.as_ref().and_then(|c| c.last_funding());
        Ok(journal)
    }
    fn warm_live(&mut self) -> Result<(), String> {
        self.production.as_mut().ok_or("missing live context")?
            .warm(&self.desk, &self.tape_dir, self.archive.as_deref())
    }
    /// Coalesce notifications, not their physical evidence. An empty menu is
    /// a real hold at a new funding cut, never an expired issue's authority.
    pub fn next_decision(&mut self) -> Result<(Option<u64>, Option<u64>), String> {
        if self.failed || self.feed.is_none() {
            return Err("not a current live cursor".into());
        }
        // Snapshot the arrival horizon once per wake. The writer rechecks
        // intervening events before dispatch. Later arrivals cannot keep
        // extending the work needed to make this comparison.
        let mut horizon = None;
        loop {
            if self.latest_issue.is_some() || self.funding_trigger.is_some() {
                let feed=self.feed.as_mut().ok_or("missing live feed")?;
                let received = feed.received_cut(self.audit.next).inspect_err(|_| self.failed = true)?;
                let cut = *horizon.get_or_insert(received);
                let classified = feed.prepare_comparison(self.audit.next, cut)
                    .inspect_err(|_| self.failed = true)?;
                let ctx=self.production.as_mut().ok_or("missing live context")?;
                // The only permissible read-ahead is a proven disjoint book
                // mutation. Compare the original committed prefix; never fold
                // queued clocks into its identity. The writer rechecks time.
                let blocked = !classified || feed.through().is_some_and(|through| {
                    self.index.pending_trials.first().is_some_and(|(end,_)|through.monotonic_ns>*end)
                    || self.index.feedback.policies.pending_blocks(through.monotonic_ns)
                    || ctx.pending_blocks(self.desk.view(),through,|id|feed.blocks(id))
                });
                if !blocked && ctx.publications_ready(self.desk.view())? {
                    return Ok((self.latest_issue.take(), self.funding_trigger.take()));
                }
                // Maintain the full receipt window while the immutable input
                // is compiling. Never emit a lesser decision due to CPU timing.
                if self.audit.next >= cut || self.receive_until(false, cut)?.is_none() {
                    std::thread::yield_now();
                }
            } else {
                horizon = None;
                self.receive(true)?.ok_or("live feed ended")?;
            }
        }
    }
    pub fn step(&mut self) -> Result<Option<u64>, String> {
        self.receive(false)
    }
    pub(super) fn receive(&mut self, wait: bool) -> Result<Option<u64>, String> {
        self.receive_until(wait, u64::MAX)
    }
    fn receive_until(&mut self, wait: bool, cut: u64) -> Result<Option<u64>, String> {
        if self.failed {
            return Err("execution cursor invalidated".into());
        }
        self.failed = true;
        let result = self.step_checked(wait, cut);
        self.failed = result.is_err();
        result
    }

    fn step_checked(&mut self, wait: bool, cut: u64) -> Result<Option<u64>, String> {
        let mut ended = false;
        let observe = |e: &tape::record::Envelope| -> Result<(), DeskError> {
            if let Some(context) = &mut self.production {
                ended = context.before(e)?;
                if matches!(e.record, Record::EconomicDecision { .. }) {
                    self.audit.cursor.reuse_publications(context);
                }
            }
            self.audit
                .observe(e, &self.index.feedback)
                .map_err(DeskError::Evidence)?;
            if let Record::Began { run_id, .. } = &e.record {
                self.index.run = Some(e.seq.0);
                self.index.run_id = Some(*run_id);
                self.index.last = None;
            }
            if matches!(e.record, Record::Began { .. } | Record::Stopped { .. }) {
                self.index.feedback.policies.interrupt();
                self.index
                    .feedback
                    .interrupt(&mut self.index.pending_trials, self.audit.next)
                    .map_err(|why| DeskError::Tape(std::io::Error::other(why)))?;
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
            if let Some(approval) = self
                .audit
                .decisions
                .get(&e.seq.0)
                .and_then(|s| s.approval.as_ref())
            {
                let end = approval
                    .start_ns
                    .checked_add(approval.horizon_ns)
                    .ok_or_else(|| {
                        DeskError::Tape(std::io::Error::other("trial horizon overflow"))
                    })?;
                let key=&self.audit.decisions[&e.seq.0].key;
                self.index.feedback.capital.committed(key);
                self.index.feedback.policies.record(&approval.standing,key,&approval.manifest,&approval.commands)
                    .map_err(DeskError::Evidence)?;
                if approval.opens_trial() {
                self.index.feedback.consume(&approval.sources, e.seq.0).map_err(DeskError::Evidence)?;
                self.index.pending_trials.insert((end, e.seq.0));
                self.index.feedback.floors.insert(
                    e.seq.0,
                    (
                        self.audit.decisions[&e.seq.0].key.cut,
                        approval.mass.clone(),
                    ),
                );
                self.index.feedback.trials.insert(
                    e.seq.0,
                    ReleaseTrial {
                        decision_seq: e.seq.0,
                        arm: approval.arm.id(),
                        treatment: approval.treatment,
                        horizon_ns: approval.horizon_ns,
                        success: false,
                        observed_at: u64::MAX,
                    },
                );
                self.index.stamps.insert(t.seq, t);
                }
            }
            if matches!(&e.record,Record::Frame{origin,channel,..} if origin=="capture" && channel==intake::transport::CHANNEL)
            {
                self.index.transport(e, t, &self.audit).map_err(|why| {
                    DeskError::Tape(std::io::Error::new(std::io::ErrorKind::InvalidData, why))
                })?;
            }
            if let Record::OrderIntent {
                deadline_monotonic_ns,
                asset,
                origin,
                account,
                client_order_id,
                payload,
                ..
            } = &e.record
            {
                let client = (origin.clone(), account.clone(), client_order_id.clone());
                let link = self.index.clients.entry(client).or_default();
                link.deadline = Some(*deadline_monotonic_ns);
                if link.submit.replace(t).is_some()
                    || link.order.is_some()
                    || !link.dispatch.is_empty()
                {
                    return Err(DeskError::Tape(std::io::Error::new(
                        std::io::ErrorKind::InvalidData,
                        "duplicate intent",
                    )));
                }
                link.wal = Some(sha256_bytes(&encode_envelope(e).map_err(DeskError::Tape)?));
                if !payload.is_empty() {
                    let meta: Value =
                        serde_json::from_slice(payload).map_err(|e| DeskError::Tape(e.into()))?;
                    if let Some(targets) = meta.get("cancel_order_ids") {
                        link.cancel_targets = serde_json::from_value(targets.clone())
                            .map_err(|e| DeskError::Tape(e.into()))?;
                        if link.cancel_targets.iter().any(String::is_empty) {
                            return Err(DeskError::Tape(std::io::Error::new(
                                std::io::ErrorKind::InvalidData,
                                "empty native cancellation target",
                            )));
                        }
                        let pool = (origin.clone(), account.clone(), (b"asset".to_vec(), asset.as_bytes().to_vec()));
                        for id in link.cancel_targets.clone() {
                            let key = (pool.clone(), id);
                            self.index.orders.entry(key.clone()).or_default().requests.push(t);
                            self.index.native_report(&key, &self.audit, t.seq);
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
                        let target = (origin.clone(), account.clone(), id.to_owned());
                        if let Some(&leg) = self.audit.leg_by_client.get(&target) {
                            self.index.feedback.capital.report(leg, t.seq, t.seq);
                        }
                        self.index.clients.entry(target)
                            .or_default()
                            .cancels
                            .push(t);
                    }
                }
            }
            Ok(())
        };
        let out = if let Some(feed) = &mut self.feed {
            let Some(row)=feed.receive(wait, cut)? else {return Ok(None)};
            self.desk
                .step_scheduled(row.env,row.prepared,observe)
                .map_err(|e| e.to_string())?
        } else {
            let Some(out) = self
                .desk
                .step_observed(observe)
                .map_err(|e| e.to_string())?
            else {
                return Ok(None);
            };
            out
        };
        if let Some(context) = &mut self.production {
            context.after(&self.desk, &out, ended)?;
            if ended {
                self.latest_issue = None;
            }
            if let Some(issue)=context.trigger(){self.latest_issue=Some(issue);}
            if context.last_funding() == Some(out.cut) {
                self.funding_trigger = Some(out.cut);
            }
        }
        if let Some(error) = &out.decode_error {
            return Err(format!(
                "invalid execution evidence at {}: {}",
                out.cut, error.detail
            ));
        }
        let t = self
            .index
            .last
            .filter(|t| t.seq == out.cut)
            .ok_or("missing physical receipt")?;
        if out.events.iter().any(|e| matches!(e, Event::WordStated { .. })) {
            self.index.feedback.policies.interrupt();
        }
        if self.index.feedback.policies.observe(self.desk.view(), t) {
            if let Some(issue) = self.production.as_ref().and_then(|c| c.issue()) {
                self.latest_issue = Some(issue);
            }
        }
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
                self.index.reservation(&key, &self.audit)?;
            }
            self.index.event(event, t, self.desk.view(), &self.audit)?;
        }
        if self.desk.view().last_capital_change() == Some(t.seq) {
            self.index.releases(t.seq, &self.audit, self.desk.view())?;
        }
        while let Some(&(end, id)) = self.index.pending_trials.first() {
            if t.prefix_monotonic_ns <= end {
                break;
            }
            self.index.pending_trials.remove(&(end, id));
            if let Some(issue)=self.production.as_ref().and_then(|c|c.issue()){self.latest_issue=Some(issue);}
            let result=self.realized(id,end)?;
            let success=result.as_ref().is_some_and(|p|p.full);
            if let Some(p)=result {
                self.index.feedback.recovered.insert(id,p);
            }
            let trial = self
                .index
                .feedback
                .trials
                .get_mut(&id)
                .ok_or("missing trial")?;
            trial.success = success;
            trial.observed_at = self.audit.next;
        }
        Ok(Some(out.cut))
    }

    fn realized(&self, id: u64, end: u64, ) -> Result<Option<Recovered>, String> {
        let Some(batch) = self.audit.batches.get(&id) else {
            return Ok(None);
        };
        let selected = self.audit.decisions.get(&id).ok_or("missing approval")?;
        let approval=selected.approval.as_ref().ok_or("missing signed intervention")?;
        if batch.wires.len()!=selected.orders.len() || batch.sent.is_empty() || approval.manifest.legs.len()!=batch.wires.len(){
            return Ok(None);
        }
        let mut unexposed=BTreeSet::new();
        let members: BTreeSet<_> = batch.sent.values().cloned().collect();
        let mut cash = BTreeMap::new();
        let mut quantities=Vec::new();
        let mut full=true;
        let mut usable=0;
        let start = self.index.stamps.get(&id).ok_or("missing issuance time")?;
        let view = self.desk.view();
        for (leg,ticket) in approval.manifest.legs.iter().enumerate(){
            let Some(key)=batch.sent.get(&leg) else {
                // The only write path requires the matching pre-send WAL.
                // An unattempted suffix of a witnessed batch is not a zero
                // fill report. At lease expiry it has no possible debit.
                let client=format!("{}-{leg}",approval.manifest.prefix);
                if leg<batch.sent.len() || approval.manifest.deadline_monotonic_ns>end
                    || view.has_client_order_id(&ticket.origin,&ticket.account,&client)
                    || self.index.clients.contains_key(&(ticket.origin.clone(),ticket.account.clone(),client)) {return Ok(None);}
                full=false;
                usable=usable.max(approval.manifest.deadline_monotonic_ns);
                unexposed.insert(leg);
                quantities.push(Q::zero());
                continue;
            };
            let Some(ins)=self.index.clients.get(key) else{return Ok(None)};
            if let Recovery::NoExposure{receipt}=self.recovery(key,ins){
                if receipt.run!=start.run || receipt.prefix_monotonic_ns>end || ins.wal.is_none() || ins.dispatch.len()!=1 || view.has_unresolved_fill_exposure(key) {return Ok(None);}
                full=false;
                usable=usable.max(receipt.prefix_monotonic_ns);
                unexposed.insert(leg);
                quantities.push(Q::zero());
                continue;
            }
            let Some((written, receipt)) = &ins.transport else {
                return Ok(None);
            };
            if written.run != start.run
                || written.prefix_monotonic_ns > end
                || receipt.write_outcome != intake::transport::WriteOutcome::Flushed
            {
                return Ok(None);
            }
            let Some((acct, order)) = &ins.order else {
                return Ok(None);
            };
            let Some(ledger) = view.accounts().get(acct) else {
                return Ok(None);
            };
            let Some(Cumulative::Agrees{filled,..})=ledger.check_order_cumulative(order) else {return Ok(None);};
            if leg!=quantities.len() || filled.is_negative() || filled.sub(&selected.orders[leg].quantity).is_positive() || !ledger.conflicts.is_empty()
                || !ledger.orders.get(order).is_some_and(|o| o.terminal)
            {
                return Ok(None);
            }
            let Some(release) = view.capital_release(key) else {
                return Ok(None);
            };
            let Some(stamp) = self.index.stamps.get(&release.at) else {
                return Ok(None);
            };
            if release.retracted_at.is_some()
                || !release.clients.is_subset(&members)
                || stamp.run != start.run
                || stamp.prefix_monotonic_ns > end
                || stamp.seq <= start.seq
                || !release.cash.without_principal.is_empty()
                || !release.cash.without_matching_commission.is_empty()
                || (!filled.is_zero() && release.cash.trades.is_empty())
            {
                return Ok(None);
            }
            full &= filled==selected.orders[leg].quantity;
            quantities.push(filled);
            usable=usable.max(stamp.prefix_monotonic_ns);
            for (posting, amount) in &release.cash.postings {
                let k = (&key.0, &key.1, posting);
                if cash
                    .insert(k, amount.clone())
                    .is_some_and(|prior| prior != *amount)
                {
                    return Err("conflicting trial posting".into());
                }
            }
        }
        if quantities.is_empty() || (cash.is_empty() && quantities.iter().any(|q|!q.is_zero())) {
            return Ok(None);
        }
        let net=exact::conservation::sum_postings(&cash.into_values().collect::<Vec<_>>());
        Ok(Some(Recovered{net,full,quantities,unexposed,elapsed_ns:usable.checked_sub(approval.start_ns).ok_or("noncausal capital clock")?}))
    }

    pub fn release_trials(&self) -> Result<Vec<ReleaseTrial>, String> {
        if self.failed {
            return Err("invalid execution cursor".into());
        }
        let feedback = &self.index.feedback;
        Ok(feedback.trials.values().cloned().map(|mut trial| {
            trial.success &= !feedback.retracted(trial.decision_seq, self.audit.next);
            trial
        }).collect())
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
        match self.audit.prepare(self.desk.view(), seq, prefix, deadline)? {
            Preparation::Ready(reserve) => Ok(reserve),
            Preparation::Reprice(reason) => Err(reason),
        }
    }

    fn reprice(&self, seq: u64, reason: &str) -> Value {
        let sent = match self.audit.batches.get(&seq) {
            Some(batch) => batch.sent.len(),
            None => 0,
        };
        json!({"decision":"reprice","decision_seq":seq,"durable_intents":sent,
            "observed_through":self.audit.next,"refused":reason})
    }

    /// Dispatch just the independently reconstructed current decision. Neither a
    /// roster nor any price, account, epoch or deadline comes from the caller.
    /// Wait for each durable intent before offering its successor, not for the
    /// venue's answer. Never retry an uncertain leg or return unspent credits.
    pub fn dispatch(&mut self, seq: u64) -> Result<Value, String> {
        if self.failed {
            return Err("execution cursor invalidated".into());
        }
        while self.audit.next <= seq {
            self.receive(true)?.ok_or("missing durable decision")?;
        }
        let (prefix, deadline) = {
            let m = &self
                .audit
                .decisions
                .get(&seq)
                .and_then(|s| s.approval.as_ref())
                .ok_or("no verified actionable record")?
                .manifest;
            (m.prefix.clone(), m.deadline_monotonic_ns)
        };
        let wires = {
            let reserve = match self.audit.prepare(self.desk.view(), seq, &prefix, deadline)? {
                Preparation::Ready(reserve) => reserve,
                Preparation::Reprice(reason) => return Ok(self.reprice(seq, &reason)),
            };
            crate::decide::build_economic_order_submissions(&reserve, 0)
                .map_err(|e| format!("funded basket refused: {e:?}"))?
                .to_owned()
        };
        let channel = tape::submission::Submitter::new(&self.tape_dir);
        let mut replies = Vec::new();
        for (leg, wire) in wires.iter().enumerate() {
            if self.failed {
                return Err("execution cursor invalidated".into());
            }
            let selection = self
                .audit
                .decisions
                .get(&seq)
                .ok_or("missing verified receipt")?;
            if self.audit.current != Some(seq)
                || self.audit.blocked(self.desk.view(), seq)
                || tape::clock::now().monotonic_ns >= deadline
            {
                return Ok(self.reprice(seq, "expired or superseded basket"));
            }
            if let Err(reason) = (super::Recorded { selection }).check_current(self.desk.view(), leg) {
                return Ok(self.reprice(seq, &reason));
            }
            let mut reply = channel
                .begin(wire)
                .map_err(|e| format!("submission {seq}/{leg} requires tape reconciliation: {e}"))?;
            loop {
                if self
                    .audit
                    .batches
                    .get(&seq)
                    .is_some_and(|b| b.sent.contains_key(&leg))
                {
                    break;
                }
                if self.step()?.is_none() {
                    if reply.ready().map_err(|e| e.to_string())? {
                        let detail = reply.finish().map_err(|e| e.to_string())?;
                        return Err(format!(
                            "reply before local WAL observation; reconcile {seq}/{leg}: {detail}"
                        ));
                    }
                    if tape::clock::now().monotonic_ns >= deadline {
                        return Err(format!(
                            "no timely WAL observation for {seq}/{leg}; do not resubmit"
                        ));
                    }
                    std::thread::yield_now();
                }
            }
            if self.feed.is_none() {
                replies.push(reply);
            }
            // Live answers arrive on the same sequenced stream as the WAL.
            // Do not wait a second time on a venue-bound IPC response.
        }
        if self.feed.is_some() {
            return Ok(
                json!({"decision_seq":seq,"durable_intents":wires.len(),"observed_through":self.audit.next}),
            );
        }
        // Every leg already has a WAL. Consume every reply even on rejection.
        let mut reports = Vec::new();
        for reply in replies {
            reports.push(match reply.finish() {
                Ok(detail) => json!({"reported":detail}),
                Err(e) => json!({"reconcile":e.to_string()}),
            });
        }
        self.catch_up()?;
        Ok(json!({"decision_seq":seq,"legs":reports,"observed_through":self.audit.next}))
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

    /// Reproduce a live decision at exactly its logged exclusive watermark.
    /// Never run the current tail, rewind a verifier, or dispatch this result.
    pub fn publish_policy(&mut self, cut: u64, path: &Path) -> Result<(), String> {
        if self.feed.is_some() || cut == 0 || self.failed || self.audit.next > cut {
            return Err("need a complete read-only decision prefix".into());
        }
        while self.audit.next < cut {
            self.step()?.ok_or("policy cut exceeds retained evidence")?;
        }
        let (choice, comparisons) = self.select()?;
        let path = std::path::absolute(path).map_err(|e| e.to_string())?;
        let report = json!({"tape":self.audit.tape,"cut":cut,"admitted":choice.is_some(),
            "comparisons":comparisons});
        crate::persistence::comparison_file(&path, false, |writer| {
            serde_json::to_writer(writer, &report).map_err(|e| e.to_string())
        })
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
            "release_trials":self.index.feedback.trials.len(),"completed_trials":self.index.feedback.trials.values().filter(|t|t.observed_at!=u64::MAX).count(),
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
        let decisions:Vec<_>=self.audit.decisions.iter().map(|(seq,s)|json!({"receipt":s.key,"eligible":s.admitted,"sources":s.approval.as_ref().map(|a|&a.sources),"legs":s.orders.len(),"basket":self.audit.batches.get(seq).map(|b|json!({"id":b.id,"sent":b.sent}))})).collect();
        let capital=self.desk.view().capital_releases().iter().map(|r|json!({"clients":r.clients,"at":r.at,"retracted_at":r.retracted_at,"inventory":r.inventory,"available":r.available,"net":ratio(&r.cash.net()),"shortfall":ratio(&r.cash.shortfall()),"postings":r.cash.postings.keys().collect::<Vec<_>>() })).collect::<Vec<_>>();
        Ok(
            json!({"schema":1,"tape":self.audit.tape,"cut":self.audit.next,"decisions":decisions,"clients":clients,"accounts":ledgers,"observed":self.observations()?,"release_trials":self.release_trials()?,"completed_posted_net":self.index.feedback.posted_net(self.audit.next),"realized_paths":self.index.feedback.paths(),"treatment_retractions":self.index.feedback.corrections,"capital_releases":capital,"continuation":self.index.feedback.continuation(self.desk.view())?}),
        )
    }
}
