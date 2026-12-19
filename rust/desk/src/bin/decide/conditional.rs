//! Bind conditional entries to the exact market snapshot used to fund them.
//! Replay restores only the physical cell address from the WAL. The price,
//! epoch, source, clock and dependency order come from the replayed market.
use super::{
    reaction, requests_with_sleeves, validity_ns, BankrollState, Column, Fixings, InputTimes, Key,
    Made, Priced, QuoteGuard, Scoped, Sleeve, SleeveLedger, SleeveOrderRecord, Q,
};
use desk::hot_path::market::{Bindings, Dependency, Input, Publication, Source};
use desk::outcome::{
    credal::Law,
    joint::{ComponentQuery, Joint, LawBook, PricingCut, SearchBudget},
    observation::ConditionalLaw,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{
    atomic::{AtomicBool, Ordering},
    Arc, OnceLock,
};
use std::time::{Duration, Instant};
use view::market::MarketClocks;
use view::{Act, DecisionRef, GuardSource, Market, OrderRequest};

pub(super) type Listings = BTreeMap<Key, BTreeSet<String>>;

#[derive(Clone)]
pub(super) struct Pricing<'a> {
    pub listings: &'a Listings,
    pub admissions: &'a Selections,
    pub scoped: &'a Scoped,
    pub funding: &'a desk::outcome::joint::FundingState,
    pub bankroll: &'a BankrollState,
    pub credal: &'a LawBook<'a>,
    pub contingent: &'a [ConditionalLaw],
    pub rates: &'a BTreeMap<view::state::AccountKey, Q>,
    pub sleeves: &'a SleeveLedger,
    pub sleeve_of: &'a (dyn Fn(&Column) -> Sleeve + Sync),
    pub forecast_until: &'a (dyn Fn(&Column) -> Option<u64> + Sync),
    pub change: Option<Arc<Change>>,
    pub expiry: Option<Instant>,
    pub replay_after: Option<usize>,
    pub replay_refined: bool,
    pub selection_limit: Option<usize>,
    pub interrupted_branches: Vec<usize>,
    pub repriced_branches: BTreeMap<usize, usize>,
    pub times: &'a InputTimes,
    pub fixings: &'a Fixings,
    pub dependencies: &'a BTreeMap<(String, Key), Vec<QuoteGuard>>,
    pub semantic_guards: &'a BTreeMap<(String, Key), view::SemanticGuard>,
    pub issued: view::Stamp,
    pub menu: [u8; 32],
    pub chain: [u8; 32],
    pub cut: u64,
    pub deadline_monotonic_ns: u64,
}

pub(super) struct Bundle {
    pub priced: Priced,
    pub requests: Vec<OrderRequest>,
    pub sleeve_orders: Vec<SleeveOrderRecord>,
    pub active: usize,
    pub selection_limit: Option<usize>,
    pub displaced: Option<Value>,
    pub interrupted: Vec<usize>,
    pub repriced: BTreeMap<usize, usize>,
    pub branches: Vec<Value>,
    pub acts: Vec<Value>,
}

// The active law and all contingent laws use identical funding coordinates.
// The cancellation signal ends speculative assembly once selection closes.
struct Auction<'a> {
    cut: PricingCut<'a>,
    stop: Arc<AtomicBool>,
    funded: OnceLock<Joint>,
}

// classified(measured_machine): close speculative conditional branches 250ms before the authority deadline so active publication finishes cleanly
const BRANCH_CLOSE_MARGIN: Duration = Duration::from_millis(250);
// classified(measured_machine): reserve 120ms before the authority deadline to select, encode, and hand off a completed active decision
const ACTIVE_CLOSE_MARGIN: Duration = Duration::from_millis(120);
// classified(measured_machine): cap speculative conditional branch work on live cuts when active is Hold so future cuts are never starved
const LIVE_BRANCH_BUDGET: Duration = Duration::from_secs(2);

fn remaining(end: Instant) -> Duration {
    match end.checked_duration_since(Instant::now()) {
        Some(left) => left,
        None => Duration::ZERO,
    }
}

impl Pricing<'_> {
    fn solve(
        &self,
        credal: &LawBook<'_>,
        index: Option<usize>,
        affected: Option<&BTreeSet<(&String, &Key)>>,
        deadline: Option<Instant>,
        auction: &Auction<'_>,
        mut report: impl FnMut(&Priced),
    ) -> Result<Priced, String> {
        let branch = index.map(|id| &self.contingent[id]);
        let make_budget = || SearchBudget {
            duration: deadline.map(remaining),
            interrupt: Some(Arc::clone(&auction.stop)),
            replay_refined: index.is_none() && self.replay_refined,
            replay_after: match index {
                Some(id) => self.repriced_branches.get(&id).copied(),
                None => self.replay_after,
            },
        };
        let mut priced = match (index, affected) {
            (Some(_), Some(affected)) => {
                match auction.cut.price_component_reporting(
                    ComponentQuery {
                        affected,
                        credal,
                        base: self.rates,
                        goal: proposer::factored::envelope::Goal::Publish,
                        sleeves: self.sleeves,
                        sleeve_of: None,
                    },
                    make_budget(),
                    &mut report,
                )? {
                    Some(component) => component,
                    None => auction.cut.price_reporting(
                        credal,
                        self.rates,
                        proposer::factored::envelope::Goal::Publish,
                        self.sleeves,
                        None,
                        make_budget(),
                        report,
                    )?,
                }
            }
            (None, _) | (Some(_), None) => auction.cut.price_reporting(
                credal,
                self.rates,
                proposer::factored::envelope::Goal::Publish,
                self.sleeves,
                None,
                make_budget(),
                report,
            )?,
        };
        if priced.decision.tier.is_some()
            && priced
                .decision
                .changed
                .iter()
                .any(|&i| self.unavailable(&priced.joint.columns[i], branch))
        {
            let interrupted = priced.decision.interrupted_after;
            priced.decision = self.search_remaining(
                &mut priced.joint,
                &Armed::new(),
                branch,
                deadline,
            )?;
            if priced.decision.timed_out {
                return self.timeout(auction);
            }
            priced.decision.interrupted_after = interrupted;
            priced.searches += 1;
        }
        Ok(priced)
    }

    fn timeout(&self, auction: &Auction<'_>) -> Result<Priced, String> {
        auction.cut.price_until(
            self.credal,
            self.rates,
            proposer::factored::envelope::Goal::Publish,
            self.sleeves,
            None,
            SearchBudget {
                replay_after: Some(0),
                ..SearchBudget::default()
            },
        )
    }

    fn unavailable(&self, column: &Column, branch: Option<&ConditionalLaw>) -> bool {
        if self.times.conditional_only.is_empty() {
            return false;
        }
        column.unit.iter().any(|leg| {
            let immediate = leg.quote.is_some() || leg.mode.immediate();
            let key = (leg.origin.clone(), leg.listing.clone(), immediate);
            self.times.conditional_only.contains(&key)
                && !branch.is_some_and(|law| {
                    let at = self.issued.monotonic_ns;
                    law.claims.contains(&(key.0, key.1))
                        && self
                            .times
                            .oldest(at, &law.guards, at)
                            .and_then(|first| desk::outcome::menu::current_at(first, at, immediate))
                            .is_ok()
                })
        })
    }

    // The unrestricted optimum can repeat an already armed column or
    // exhaust a pool that another crossing can still draw on. Search the
    // remaining rows under the same prices and settlement law. Keep the
    // original problem for the final all-exercised certificate.
    fn search_remaining(
        &self,
        joint: &mut Joint,
        reserved: &Armed,
        branch: Option<&ConditionalLaw>,
        deadline: Option<Instant>,
    ) -> Result<super::Decision, String> {
        let sleeves = joint.classifications();
        desk::outcome::joint::decide_remaining(
            joint,
            reserved,
            self.sleeves,
            &sleeves,
            &|column| self.unavailable(column, branch),
            deadline,
        )
    }

    fn requests(
        &self,
        priced: &Priced,
        branch: Option<&ConditionalLaw>,
    ) -> Result<(Vec<OrderRequest>, Vec<SleeveOrderRecord>), String> {
        let deadline = match (self.deadline_monotonic_ns, branch) {
            (0, Some(law)) => law.valid_until_ns,
            (limit, Some(law)) => limit.min(law.valid_until_ns),
            (limit, None) => limit,
        };
        requests_with_sleeves(
            &priced.joint,
            &priced.decision,
            self.bankroll,
            self.times,
            self.fixings,
            self.dependencies,
            self.semantic_guards,
            self.issued,
            self.menu,
            self.chain,
            self.cut,
            deadline,
            self.sleeve_of,
            self.forecast_until,
            branch,
        )
    }
}

// A repriced leg can move every combination above it, including nested
// combinations. Walk the settlement graph even when the leg has no book.
fn dependents<'a>(laws: impl Iterator<Item = &'a Law>) -> BTreeMap<&'a Key, Vec<&'a Key>> {
    let mut outputs = BTreeMap::<_, Vec<_>>::new();
    for law in laws {
        if let Law::Combination { output, legs, .. } = law {
            for (leg, _) in legs {
                outputs.entry(leg).or_default().push(output);
            }
        }
    }
    outputs
}

fn affected_claims<'a>(
    law: &'a ConditionalLaw,
    outputs: &BTreeMap<&'a Key, Vec<&'a Key>>,
    listings: &'a Listings,
) -> BTreeSet<(&'a String, &'a Key)> {
    let mut affected = BTreeSet::new();
    let mut pending = Vec::new();
    for (origin, key) in &law.claims {
        if listings
            .get(key)
            .is_some_and(|origins| origins.contains(origin))
        {
            affected.insert((origin, key));
        }
        pending.push(key);
    }
    // Combination identities use the listing registry and code. Their
    // tradable outputs may be quoted at another origin than the input.
    let mut visited = BTreeSet::new();
    while let Some(key) = pending.pop() {
        if !visited.insert(key) {
            continue;
        }
        if let Some(next) = outputs.get(key) {
            for &output in next {
                if let Some(origins) = listings.get(output) {
                    affected.extend(origins.iter().map(|origin| (origin, output)));
                }
                pending.push(output);
            }
        }
    }
    affected
}

// Exercise is one-shot per native column. Never spend the proceeds of a
// pending cancellation, nor assume that two disjoint price bands are OCO.
fn coordinates(joint: &Joint, next: &Joint) -> Result<(), String> {
    if !joint.shares_exposure(next) {
        return Err("contingent portfolio changed its funding coordinates".into());
    }
    Ok(())
}

type Armed = BTreeMap<usize, Q>;

// A bid is a complete, independently certified portfolio. Its legs are
// indivisible at admission even when the venue can fill only part of it.
struct Bid {
    index: Option<usize>,
    units: Armed,
    gain: Q,
    key: Vec<u8>,
    orders: Vec<OrderRequest>,
    attribution: Vec<SleeveOrderRecord>,
    acts: Vec<Value>,
    economics: Value,
    rates: BTreeMap<view::state::AccountKey, Q>,
}

impl Pricing<'_> {
    fn bid(
        &self,
        priced: &Priced,
        index: Option<usize>,
        affected: &BTreeSet<(&String, &Key)>,
    ) -> Result<Result<Bid, String>, String> {
        use view::encoding::Encoded;
        let branch = index.map(|i| &self.contingent[i]);
        let (orders, attribution) = self.requests(priced, branch)?;
        if branch.is_some()
            && (orders.is_empty()
                || !attribution
                    .iter()
                    .any(|leg| affected.contains(&(&leg.origin, &leg.listing))))
        {
            return Ok(Err("no affected entry".into()));
        }
        let at = self.issued.monotonic_ns;
        let aged_flags = InputTimes::aged_flags(&orders);
        for order in &orders {
            let immediate = !matches!(
                order.act,
                Act::Enter {
                    immediate: false,
                    ..
                }
            );
            let aged = aged_flags
                .get(&order.client_order_id)
                .copied()
                .is_some_and(|v| v);
            if let Err(reason) = self
                .times
                .observed_with_age(order, at, aged)
                .and_then(|ns| desk::outcome::menu::current_at(ns, at, immediate))
            {
                return Ok(Err(reason));
            }
        }
        let mut key = Vec::new();
        for order in &orders {
            order.encode(&mut key);
        }
        let economics = super::economics(
            &priced.joint,
            &priced.decision,
            self.bankroll,
            &orders,
            &[],
            &BTreeMap::new(),
            &super::amounts::State::default(),
        )?;
        Ok(Ok(Bid {
            index,
            orders,
            attribution,
            economics,
            key,
            rates: priced.rates.clone(),
            gain: priced
                .decision
                .same_law_lower
                .clone()
                .ok_or("missing portfolio gain")?,
            units: priced
                .decision
                .changed
                .iter()
                .filter_map(|&column| {
                    let units = &priced.decision.units[column];
                    if index.is_none()
                        && units.compare(&priced.joint.hold[column]) == exact::num::Cmp::Less
                    {
                        return None;
                    }
                    Some((column, units.clone()))
                })
                .collect(),
            acts: super::decision_acts(&priced.joint, &priced.decision, self.scoped),
        }))
    }
}

// No distribution over crossing histories is implicit in the conditional
// bounds. Maximize coverage of qualified scenarios. Break ties by the
// descending vector of certified gains, never their sum across worlds.
fn rank(a: &Bid, b: &Bid) -> std::cmp::Ordering {
    use exact::num::Cmp;
    match a.gain.compare(&b.gain) {
        Cmp::Less => std::cmp::Ordering::Greater,
        Cmp::Greater => std::cmp::Ordering::Less,
        Cmp::Equal => a
            .index
            .is_some()
            .cmp(&b.index.is_some())
            .then_with(|| a.key.cmp(&b.key)),
    }
}

// Replay stops at the exact completed alternative, independent of worker
// scheduling. Always certify the first feasible incumbent before stopping.
struct Search<'a> {
    change: Option<&'a Change>,
    limit: Option<usize>,
    completed: usize,
}

impl Search<'_> {
    fn stopped(&mut self) -> bool {
        if self.change.is_some_and(Change::changed) {
            self.limit = Some(self.completed);
        }
        self.limit == Some(self.completed)
    }
}

// A frontier proves only feasibility and rank among freshly priced bids.
// Neither guards, grants nor economics cross a valuation boundary.
#[derive(Default)]
pub(super) struct Selections {
    initial: std::sync::Mutex<Option<Frontier>>,
    resized: std::sync::Mutex<Option<Frontier>>,
}

struct Frontier {
    exposure: desk::outcome::joint::ExposureKey,
    base: Armed,
    bids: Vec<Armed>,
    first: Vec<usize>,
    pending: Vec<(usize, usize)>,
    chosen: Vec<usize>,
    best: Vec<usize>,
    steps: usize,
}

impl Frontier {
    fn new(joint: &Joint, base: &Armed, bids: Vec<Armed>) -> Self {
        Self {
            exposure: joint.exposure_key(),
            base: base.clone(),
            bids,
            first: Vec::new(),
            pending: vec![(0, 0)],
            chosen: Vec::new(),
            best: Vec::new(),
            steps: 0,
        }
    }

    // The first descent has no incumbent to prune against. Its acceptance
    // bits depend only on earlier bids and the standing exposure. Keep the
    // common prefix and reopen every excluded alternative before the edit.
    // Later descents used the old suffix for pruning and cannot survive.
    fn revise(&mut self, bids: Vec<Armed>) {
        let prefix = self.bids.iter().zip(&bids)
            .take_while(|(a, b)| a == b).count().min(self.steps);
        self.bids = bids;
        self.first.retain(|&i| i < prefix);
        self.chosen.clone_from(&self.first);
        self.pending.clear();
        self.pending.extend(self.first.iter().enumerate().map(|(n, &i)| (i + 1, n)));
        self.pending.push((prefix, self.chosen.len()));
        self.best.clear();
        self.steps = prefix;
    }

    fn advance(&mut self, joint: &Joint, search: &mut Search<'_>) -> Result<Vec<usize>, String> {
        // The WAL counts the equivalent cold traversal, even after a resume.
        let resumed_at = self.steps;
        search.completed += self.steps;
        if self.pending.is_empty() {
            return Ok(self.best.clone());
        }
        let mut reserved = joint.admissions(&self.base)?;
        for &index in &self.chosen {
            if !reserved.push(&self.bids[index])? {
                return Err("retained exposure no longer admits its search prefix".into());
            }
        }
        let count = self.bids.len();
        while let Some((mut i, prefix)) = self.pending.pop() {
            for _ in self.chosen.drain(prefix..) {
                reserved.pop();
            }
            while i < count && self.chosen.len() + count - i > self.best.len() {
                // A fresh cut can already be waiting when we resume. Move
                // past the old suspension before yielding again. A replay
                // with an explicit stopping point must honor it exactly.
                if !self.best.is_empty()
                    && (self.steps > resumed_at || search.limit.is_some())
                    && search.stopped()
                {
                    self.pending.push((i, self.chosen.len()));
                    return Ok(if self.chosen.len() > self.best.len() {
                        self.chosen.clone()
                    } else {
                        self.best.clone()
                    });
                }
                search.completed += 1;
                self.steps += 1;
                if reserved.push(&self.bids[i])? {
                    self.pending.push((i + 1, self.chosen.len()));
                    self.chosen.push(i);
                    if self.steps <= count {
                        self.first.push(i);
                    }
                }
                i += 1;
            }
            // Include first in economic order. The first solution of each
            // cardinality wins all ties, including after a suspension.
            if self.chosen.len() > self.best.len() {
                self.best.clone_from(&self.chosen);
            }
        }
        Ok(self.best.clone())
    }
}

fn select(
    slot: &std::sync::Mutex<Option<Frontier>>,
    joint: &Joint,
    base: &Armed,
    bids: &[Bid],
    search: &mut Search<'_>,
) -> Result<Vec<usize>, String> {
    if bids.is_empty() {
        return Ok(Vec::new());
    }
    let prior = slot
        .lock()
        .map_err(|_| "admission frontier poisoned")?
        .take();
    let retained = prior.filter(|previous| {
        previous.exposure.matches(joint)
            && previous.base == *base
            && search.limit.is_none_or(|limit| {
                limit
                    .checked_sub(search.completed)
                    .is_some_and(|left| previous.steps <= left)
            })
    });
    let mut frontier = match retained {
        Some(mut frontier) => {
            if !frontier.bids.iter().eq(bids.iter().map(|bid| &bid.units)) {
                frontier.revise(bids.iter().map(|bid| bid.units.clone()).collect());
            }
            frontier
        }
        None => Frontier::new(
            joint,
            base,
            bids.iter().map(|bid| bid.units.clone()).collect(),
        ),
    };
    let chosen = frontier.advance(joint, search)?;
    *slot.lock().map_err(|_| "admission frontier poisoned")? = Some(frontier);
    Ok(chosen)
}

fn hold(priced: &mut Priced) {
    let decision = &mut priced.decision;
    decision.units = priced.joint.hold.clone();
    decision.changed.clear();
    decision.tier = None;
    decision.chosen.clone_from(&decision.holding);
    decision.same_law_lower = None;
    decision.prices = Default::default();
    *decision
        .refusals
        .entry("shared exposure or depth".into())
        .or_default() += 1;
}

// Run each island's valuation directly on its `SearchPool` worker thread with
// zero detached background `Goal::CloseGap` refinement threads competing for live CPUs.
pub(super) fn valuation<T: Send + 'static>(
    run: impl FnOnce(&std::sync::mpsc::Sender<Result<T, String>>) -> Result<(), String>
        + Send
        + 'static,
) -> Box<dyn FnOnce() -> Result<T, String> + Send> {
    Box::new(move || {
        let (tx, rx) = std::sync::mpsc::channel();
        if let Err(reason) = run(&tx) {
            let _ = tx.send(Err(reason));
        }
        rx.recv()
            .map_err(|_| "policy search stopped without a result")?
    })
}

enum Proposal {
    Interrupted,
    Hold,
    Refused(String),
    Qualified(Box<Bid>),
}

type Sender = std::sync::mpsc::Sender<Result<Answer, String>>;

/// A single newer cut is enough. Registering and firing can race, so the
/// collector also reads the flag after installing its weak sender. Neither
/// a quiet tape nor a disconnected worker can leave a sender alive here.
#[derive(Default)]
pub(super) struct Change {
    pub(super) shadow_read: Option<Instant>,
    pending: AtomicBool,
    superseded: AtomicBool,
    sender: OnceLock<std::sync::Weak<Sender>>,
    solo: OnceLock<Arc<AtomicBool>>,
    live_stop: OnceLock<Arc<AtomicBool>>,
}

impl Change {
    pub(super) fn shadow(read: Instant) -> Self {
        Self { shadow_read: Some(read), ..Default::default() }
    }

    pub(super) fn notify(&self) {
        if self.changed() || self.pending.swap(true, Ordering::AcqRel) {
            return;
        }
        if let Some(sender) = self.sender.get().and_then(std::sync::Weak::upgrade) {
            let _ = sender.send(Ok(Answer::Changed));
        }
        if let Some(stop) = self.solo.get() {
            stop.store(true, Ordering::Release);
        }
    }

    /// Immediately interrupt an in-flight search whose exact `scope_key` has been
    /// superseded by a freshly prepared newer cut, preventing obsolete searches
    /// from stacking across search workers.
    pub(super) fn supersede(&self) {
        self.superseded.store(true, Ordering::Release);
        if let Some(stop) = self.live_stop.get() {
            stop.store(true, Ordering::Release);
        }
        self.notify();
    }

    fn attach_stop(&self, stop: &Arc<AtomicBool>) {
        let _ = self.live_stop.set(Arc::clone(stop));
        if self.superseded.load(Ordering::Acquire) {
            stop.store(true, Ordering::Release);
        }
    }

    fn changed(&self) -> bool {
        self.pending.load(Ordering::Acquire)
    }

    // Only stop improving an already certified allocation. Under sustained
    // traffic every new valuation still gets its first comparison.
    fn certified(&self, stop: &Arc<AtomicBool>) {
        self.solo.get_or_init(|| Arc::clone(stop));
        // Publish the registration with an RMW on the same atomic as notify.
        // Either notify sees the stop handle or we observe the pending cut.
        if self.pending.fetch_or(false, Ordering::AcqRel) {
            stop.store(true, Ordering::Release);
        }
    }
}

enum Answer {
    Changed,
    // The worker owns the certified comparison while pricing the next round.
    Repricing(Option<usize>, bool),
    Active(Box<Priced>),
    Future(usize, Proposal, Option<usize>),
}

impl Pricing<'_> {
    fn propose(
        &self,
        index: usize,
        affected: &BTreeSet<(&String, &Key)>,
        deadline: Option<Instant>,
        auction: &Auction<'_>,
        report: impl FnMut(&Priced),
    ) -> Result<Answer, String> {
        let law = &self.contingent[index];
        let credal = self.credal.replace(law)?;
        let priced = self.solve(&credal, Some(index), Some(affected), deadline, auction, report)?;
        let reference = &auction.funded;
        let proposal = self.classify(&priced, index, affected)?;
        // Retain a single funding reference and release every other world
        // graph as soon as its grant has been compiled.
        if matches!(proposal, Proposal::Qualified(_)) {
            if let Some(first) = reference.get() {
                coordinates(first, &priced.joint)?;
            } else if let Err(other) = reference.set(priced.joint) {
                coordinates(reference.get().ok_or("missing funding reference")?, &other)?;
            }
        }
        Ok(Answer::Future(
            index,
            proposal,
            if priced.decision.timed_out {
                Some(0)
            } else {
                priced.decision.interrupted_after
            },
        ))
    }

    fn classify(
        &self,
        priced: &Priced,
        index: usize,
        affected: &BTreeSet<(&String, &Key)>,
    ) -> Result<Proposal, String> {
        if priced.decision.timed_out {
            return Ok(Proposal::Interrupted);
        }
        if priced.decision.tier.is_none() {
            return Ok(Proposal::Hold);
        }
        match self.bid(priced, Some(index), affected)? {
            Ok(bid) => Ok(Proposal::Qualified(Box::new(bid))),
            Err(reason) => Ok(Proposal::Refused(reason)),
        }
    }
}

impl Answer {
    fn qualified(&self) -> bool {
        match self {
            Self::Changed => false,
            Self::Repricing(_, qualified) => *qualified,
            Self::Active(p) => p.decision.tier.is_some(),
            Self::Future(_, result, _) => matches!(result, Proposal::Qualified(_)),
        }
    }
}

struct Answers {
    active: Option<Priced>,
    results: BTreeMap<usize, Proposal>,
    repriced: BTreeMap<usize, usize>,
}

fn collect(
    answers: &std::sync::mpsc::Receiver<Result<Answer, String>>,
    change: Option<&Change>,
    stop: &AtomicBool,
    deadline: Option<Instant>,
    initially_qualified: bool,
) -> Result<Answers, String> {
    let mut repricing = BTreeSet::new();
    let mut active = None;
    let mut results = BTreeMap::new();
    let mut repriced = BTreeMap::new();
    let mut qualified = initially_qualified;
    let mut closed = false;
    loop {
        // Preserve any completed bid and drain every already announced
        // repricing certificate. A book change alone cannot starve pricing.
        if !closed
            && ((qualified && change.is_some_and(Change::changed))
                || deadline.is_some_and(|end| Instant::now() >= end))
        {
            stop.store(true, Ordering::Release);
            closed = true;
        }
        let answer = if closed && repricing.is_empty() {
            let Ok(answer) = answers.try_recv() else { break };
            answer
        } else if !closed {
            match deadline {
                Some(end) => match answers.recv_timeout(remaining(end)) {
                    Ok(answer) => answer,
                    Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
                        stop.store(true, Ordering::Release);
                        closed = true;
                        continue;
                    }
                    Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => break,
                },
                None => {
                    let Ok(answer) = answers.recv() else { break };
                    answer
                }
            }
        } else {
            let Ok(answer) = answers.recv() else { break };
            answer
        }?;
        qualified |= answer.qualified();
        match answer {
            Answer::Changed => {}
            Answer::Repricing(index, _) => {
                repricing.insert(index);
            }
            Answer::Active(priced) => {
                repricing.remove(&None);
                active = Some(*priced);
            }
            Answer::Future(index, proposal, completed) => {
                repricing.remove(&Some(index));
                if let Some(count) = completed {
                    repriced.insert(index, count);
                }
                results.insert(index, proposal);
            }
        }
    }
    if !repricing.is_empty() {
        return Err("missing certified repricing result".into());
    }
    Ok(Answers {
        active,
        results,
        repriced,
    })
}

#[test]
fn newer_evidence_cannot_starve_the_first_comparison() {
    let (sender, answers) = std::sync::mpsc::channel();
    for index in 0..2 {
        assert!(sender.send(Ok(Answer::Future(index, Proposal::Hold, None))).is_ok());
    }
    drop(sender);
    let stop = AtomicBool::new(false);
    let change = Change::default();
    change.notify();
    let ready = collect(&answers, Some(&change), &stop, None, false).unwrap();
    assert!(!stop.load(Ordering::Acquire));
    assert_eq!(ready.results.len(), 2);
}

#[test]
fn a_new_cut_only_interrupts_after_a_completed_comparison() {
    for changes_first in [false, true] {
        let change = Change::default();
        let stop = Arc::new(AtomicBool::new(false));
        if changes_first {
            change.notify();
        } else {
            change.certified(&stop);
        }
        assert!(!stop.load(Ordering::Acquire));
        if changes_first {
            change.certified(&stop);
        } else {
            change.notify();
        }
        assert!(stop.load(Ordering::Acquire));
    }
}

#[cfg(test)]
pub(super) fn assert_ready_before_straggler(priced: Priced) {
    let joint = &priced.joint;
    let added: Armed = priced
        .decision
        .changed
        .iter()
        .map(|&i| (i, priced.decision.units[i].clone()))
        .collect();
    assert!(!added.is_empty());
    for entries in [&Armed::new(), &added] {
        let mut dense = joint.hold.as_ref().clone();
        for (&column, value) in entries {
            dense[column].clone_from(value);
        }
        let point = proposer::factored::hold_point(&joint.problem, &dense).unwrap();
        let funded = matches!(
            exact::sparse::check_sparse_primal(
                &joint.problem.portfolio_a,
                &joint.problem.portfolio_b,
                &point,
            ),
            exact::certificate::Verdict::Established { checked: true }
        );
        assert!(funded && joint.shared_depth_available(&dense).unwrap());
        assert!(joint.can_arm(entries).unwrap());
    }
    let mut search = joint.admissions(&Armed::new()).unwrap();
    assert!(search.push(&added).unwrap());
    assert!(!search.push(&added).unwrap());
    search.pop();
    assert!(search.push(&added).unwrap());
    let bids = vec![added.clone(); 3];
    let mut warm = Frontier::new(joint, &Armed::new(), bids.clone());
    let mut cold = Frontier::new(joint, &Armed::new(), bids);
    let mut interrupted = Search {
        change: None,
        limit: Some(3),
        completed: 0,
    };
    assert_eq!(warm.advance(joint, &mut interrupted).unwrap(), vec![0]);
    assert!(!warm.pending.is_empty());
    let newer = Change::default();
    newer.notify();
    let mut again = Search { change: Some(&newer), limit: None, completed: 0 };
    assert_eq!(warm.advance(joint, &mut again).unwrap(), vec![0]);
    assert!(again.completed > interrupted.completed);
    let mut resumed = Search {
        change: None,
        limit: None,
        completed: 0,
    };
    let mut replay = Search {
        change: None,
        limit: None,
        completed: 0,
    };
    assert_eq!(
        warm.advance(joint, &mut resumed).unwrap(),
        cold.advance(joint, &mut replay).unwrap()
    );
    assert!(warm.pending.is_empty());
    assert_eq!(resumed.completed, replay.completed);
    assert!(resumed.completed > interrupted.completed);
    let column = priced.decision.changed[0];
    let excess = joint.columns[column].units.add(&Q::one());
    let invalid = Armed::from([(column, excess)]);
    assert!(!joint.can_arm(&invalid).unwrap());
    for (prefix, revised) in [
        (2, vec![added.clone(), added.clone(), invalid.clone()]),
        (1, vec![added.clone()]),
        (1, vec![added.clone(), added.clone()]),
        (0, vec![invalid, added.clone()]),
    ] {
        let mut rebuilt = Frontier::new(joint, &Armed::new(), revised.clone());
        warm.revise(revised);
        assert_eq!(warm.steps, prefix);
        let mut resumed = Search { change: None, limit: None, completed: 0 };
        let mut replay = Search { change: None, limit: None, completed: 0 };
        assert_eq!(warm.advance(joint, &mut resumed).unwrap(), rebuilt.advance(joint, &mut replay).unwrap());
        assert_eq!(resumed.completed, replay.completed);
        assert_eq!(warm.first, rebuilt.first);
    }
    assert!(joint
        .can_arm(&Armed::from([(usize::MAX, Q::one())]))
        .is_err());

    let (sender, answers) = std::sync::mpsc::channel();
    assert!(priced.decision.tier.is_some());
    let stop = Arc::new(AtomicBool::new(false));
    let interrupted = Arc::clone(&stop);
    let worker = sender.clone();
    assert!(worker.send(Ok(Answer::Repricing(None, true))).is_ok());
    let change = Change::default();
    change.notify();

    let funded = std::thread::spawn(move || {
        // The owned comparison only returns once the collector interrupts
        // the next round. Another worker has no certificate and stays busy.
        let deadline = Instant::now() + Duration::from_secs(2);
        while !interrupted.load(Ordering::Acquire) {
            assert!(Instant::now() < deadline);
            std::thread::yield_now();
        }
        assert!(worker.send(Ok(Answer::Active(Box::new(priced)))).is_ok());
    });
    // Keep one sender open. A collector that waits for the outstanding
    // scenario cannot deliver the result until that sender goes away.
    let (release, wait) = std::sync::mpsc::channel();
    let slow = std::thread::spawn(move || {
        if wait.recv_timeout(Duration::from_secs(2)).is_err() {
            let _ = sender.send(Err("publication waited for a straggler".into()));
        }
    });
    let ready = collect(&answers, Some(&change), &stop, None, false).unwrap();
    assert!(stop.load(Ordering::Acquire));
    assert!(ready.active.is_some() && ready.results.is_empty());
    release.send(()).unwrap();
    funded.join().unwrap();
    slow.join().unwrap();

    // Deadline liveness control: even with no book change and an open slow
    // branch sender, `collect` closes promptly at `deadline` and flips `stop`.
    let (slow_tx, slow_rx) = std::sync::mpsc::channel::<Result<Answer, String>>();
    let deadline_stop = Arc::new(AtomicBool::new(false));
    let (done_tx, done_rx) = std::sync::mpsc::channel();
    let straggler = std::thread::spawn(move || {
        let _hold = slow_tx;
        let _ = done_rx.recv_timeout(Duration::from_secs(2));
    });
    let started = Instant::now();
    let closed_at_deadline = collect(
        &slow_rx,
        None,
        &deadline_stop,
        Some(started + Duration::from_millis(40)),
        false,
    )
    .unwrap();
    assert!(started.elapsed() < Duration::from_millis(500));
    assert!(deadline_stop.load(Ordering::Acquire));
    assert!(closed_at_deadline.results.is_empty());
    let _ = done_tx.send(());
    straggler.join().unwrap();
}

#[cfg(test)]
pub(super) fn price(input: Pricing<'_>) -> Result<Bundle, String> {
    let mut result = None;
    publish(input, |bundle| {
        result = Some(bundle);
        Ok(())
    })?;
    result.ok_or_else(|| "missing price".into())
}

// Exact checks cannot observe a stop while reducing a rational. Let one
// valuation retire behind its successor, with no unbounded queue of stale
// snapshots. The evidence reader and custody threads never take this lock.
static OCCUPIED: std::sync::Mutex<usize> = std::sync::Mutex::new(0);
static AVAILABLE: std::sync::Condvar = std::sync::Condvar::new();
struct Slot;

impl Slot {
    fn until(end: Instant) -> Result<Option<Self>, String> {
        let mut used = OCCUPIED.lock().map_err(|_| "pricing slots poisoned")?;
        // One current valuation and one retiring predecessor.
        while *used == 2 {
            let Some(left) = end.checked_duration_since(Instant::now()) else { return Ok(None) };
            (used, _) = AVAILABLE.wait_timeout(used, left).map_err(|_| "pricing slots poisoned")?;
        }
        if Instant::now() >= end {
            return Ok(None);
        }
        *used += 1;
        Ok(Some(Self))
    }
}

impl Drop for Slot {
    fn drop(&mut self) {
        let mut used = OCCUPIED.lock().expect("pricing slots poisoned");
        *used -= 1;
        AVAILABLE.notify_one();
    }
}

pub(super) fn publish(
    mut input: Pricing<'_>,
    finish: impl FnOnce(Bundle) -> Result<(), String>,
) -> Result<(), String> {
    let Some(end) = input.expiry else {
        return run(input, Arc::default(), finish);
    };
    // A timed cut has one authority deadline even if assembly, dispatch,
    // or an exact call uses all of it. Only the receiver can publish.
    let slot = Slot::until(end)?;
    std::thread::scope(|scope| {
        if let Some(slot) = slot {
            let (tx, rx) = std::sync::mpsc::channel();
            let stop = Arc::new(AtomicBool::new(false));
            let worker_stop = Arc::clone(&stop);
            let work = input.clone();
            scope.spawn(move || {
                let _slot = slot;
                let output = |answer| tx.send(Ok(answer)).map_err(|_| "expired valuation".to_owned());
                if let Err(why) = run(work, worker_stop, output) {
                    let _ = tx.send(Err(why));
                }
            });
            match rx.recv_timeout(remaining(end)) {
                Ok(Ok(answer)) if Instant::now() < end => return finish(answer),
                Ok(Err(why)) => return Err(why),
                Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => {
                    return Err("pricing stopped without a result".into());
                }
                Ok(Ok(_)) | Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
                    stop.store(true, Ordering::Release);
                }
            }
        }
        // Use the same zero-comparison path as replay. No partial solve or
        // branch from this expired cut can become an apparent hold.
        input.expiry = None;
        input.change = None;
        input.replay_after = Some(0);
        input.interrupted_branches = (0..input.contingent.len()).collect();
        input.repriced_branches.clear();
        run(input, Arc::default(), finish)
    })
}

fn run(
    input: Pricing<'_>,
    stop: Arc<AtomicBool>,
    finish: impl FnOnce(Bundle) -> Result<(), String>,
) -> Result<(), String> {
    let outputs = if input.contingent.is_empty() {
        BTreeMap::new()
    } else {
        dependents(input.credal.base_combinations())
    };
    let mut branches = Vec::new();
    let mut work = Vec::new();
    let mut prev_claims: Option<&[(String, Key)]> = None;
    let mut prev_affected = BTreeSet::new();
    let mut guard_cache = super::GuardCache::default();
    for (index, law) in input.contingent.iter().enumerate() {
        let at = input.issued.monotonic_ns;
        if law.claims.is_empty() || law.guards.is_empty() || law.valid_until_ns <= at {
            return Err("invalid contingent observation horizon or coverage".into());
        }
        let affected = if prev_claims == Some(law.claims.as_slice()) {
            prev_affected.clone()
        } else {
            let computed = affected_claims(law, &outputs, input.listings);
            prev_claims = Some(law.claims.as_slice());
            prev_affected = computed.clone();
            computed
        };
        let status = if input.interrupted_branches.contains(&index) {
            json!({"index":index, "search_budget_hit":true})
        } else if affected.is_empty() {
            json!({"index":index, "refusal":"no executable claim"})
        } else if let Err(reason) = input.times.oldest_cached(at, &law.guards, at, &mut guard_cache) {
            json!({"index":index, "refusal":reason})
        } else {
            work.push((index, affected));
            json!({"index":index, "hold":true})
        };
        branches.push(status);
    }
    let active_expiry = input.expiry.map(|end| match end.checked_sub(ACTIVE_CLOSE_MARGIN) {
        Some(t) => t,
        None => end,
    });
    let branch_expiry = input.expiry.map(|end| match end.checked_sub(BRANCH_CLOSE_MARGIN) {
        Some(t) => t,
        None => end,
    });
    let auction = Auction {
        cut: PricingCut::for_family(input.scoped, input.bankroll, input.credal, input.contingent)
            .maintain(input.funding)
            .with_classifier(input.sleeve_of),
        stop,
        funded: OnceLock::new(),
    };
    if let Some(change) = &input.change {
        change.attach_stop(&auction.stop);
    }
    if work.is_empty() {
        let live = input.expiry.is_some() || input.change.is_some();
        let priced = input.solve(input.credal, None, None, active_expiry, &auction, |priced| {
            if !priced.decision.changed.iter().any(|&i| input.unavailable(&priced.joint.columns[i], None)) {
                if live && !priced.decision.changed.is_empty() {
                    // A certified executable portfolio is sent now. Repricing its binding
                    // capital is the next comparison's work, recorded as interrupted here.
                    auction.stop.store(true, Ordering::Release);
                } else if let Some(change) = &input.change {
                    change.certified(&auction.stop);
                }
            }
        })?;
        let (requests, sleeve_orders) = input.requests(&priced, None)?;
        return finish(Bundle {
            priced,
            active: requests.len(),
            requests,
            sleeve_orders,
            branches,
            acts: vec![],
            selection_limit: None,
            displaced: None,
            interrupted: input.interrupted_branches,
            repriced: BTreeMap::new(),
        });
    }

    // On a live cut (`expiry.is_some() || change.is_some()`), solve the active decision first
    // uncontended so speculative future conditional branches never starve or discard a live
    // executable decision. Spend remaining budget before `branch_expiry` (and before a newer cut
    // supersedes this one) on speculative branches, recording unfinished branches in
    // `interrupted_branches` for exact deterministic replay.
    let (active, results, repriced) = if input.expiry.is_some() || input.change.is_some() {
        let active_stop = Arc::clone(&auction.stop);
        let active_priced = input.solve(input.credal, None, None, active_expiry, &auction, |priced| {
            if !priced
                .decision
                .changed
                .iter()
                .any(|&i| input.unavailable(&priced.joint.columns[i], None))
            {
                if !priced.decision.changed.is_empty() {
                    // A certified executable portfolio is sent now. Repricing its binding
                    // capital is the next comparison's work, recorded as interrupted here.
                    active_stop.store(true, Ordering::Release);
                } else if let Some(change) = &input.change {
                    change.certified(&active_stop);
                }
            }
        })?;
        let active_qualified = active_priced.decision.tier.is_some()
            && !active_priced
                .decision
                .changed
                .iter()
                .any(|&i| input.unavailable(&active_priced.joint.columns[i], None));
        let active_has_orders = active_qualified && !active_priced.decision.changed.is_empty();
        // Never hold back already-certified live executable orders to spend tens of seconds
        // speculating on hundreds of hypothetical future conditional branches. All unrun branch
        // indices are recorded in `interrupted_branches` for exact deterministic replay.
        let live_branch_expiry = match branch_expiry {
            Some(t) => Some(t),
            None => Some(Instant::now() + LIVE_BRANCH_BUDGET),
        };
        let skip_branches = active_priced.decision.timed_out
            || active_has_orders
            || auction.stop.load(Ordering::Acquire)
            || (active_qualified && input.change.as_deref().is_some_and(Change::changed))
            || live_branch_expiry.is_some_and(|t| Instant::now() >= t);
        if skip_branches {
            (Some(active_priced), BTreeMap::new(), BTreeMap::new())
        } else {
            let next = std::sync::atomic::AtomicUsize::new(0);
            let workers = (std::thread::available_parallelism()
                .map_err(|e| e.to_string())?
                .get()
                / 2)
                .max(1)
                .min(work.len());
            let (send, answers) = std::sync::mpsc::channel::<Result<Answer, String>>();
            let send = Arc::new(send);
            if let Some(change) = &input.change {
                let _ = change.sender.set(Arc::downgrade(&send));
                change.pending.fetch_or(false, Ordering::AcqRel);
            }
            let collected = std::thread::scope(|scope| -> Result<Answers, String> {
                let auction = &auction;
                for _ in 0..workers {
                    let input = &input;
                    let work = &work;
                    let next = &next;
                    let sender = send.clone();
                    scope.spawn(move || {
                        while let Some((index, affected)) =
                            work.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
                        {
                            if auction.stop.load(Ordering::Acquire)
                                || live_branch_expiry.is_some_and(|t| Instant::now() >= t)
                            {
                                break;
                            }
                            let proposal = input.propose(
                                *index,
                                affected,
                                live_branch_expiry,
                                auction,
                                |priced| {
                                    if priced.searches == 1 {
                                        let _ = sender
                                            .send(Ok(Answer::Repricing(Some(*index), false)));
                                    }
                                },
                            );
                            if sender.send(proposal).is_err() {
                                break;
                            }
                        }
                    });
                }
                drop(send);
                let out = collect(
                    &answers,
                    input.change.as_deref(),
                    &auction.stop,
                    live_branch_expiry,
                    active_qualified,
                )?;
                auction.stop.store(true, Ordering::Relaxed);
                drop(answers);
                next.store(work.len(), std::sync::atomic::Ordering::Relaxed);
                Ok(out)
            })?;
            (Some(active_priced), collected.results, collected.repriced)
        }
    } else {
        // Replay / unbounded path: run active and branch solves deterministically.
        let next = std::sync::atomic::AtomicUsize::new(0);
        let workers = (std::thread::available_parallelism()
            .map_err(|e| e.to_string())?
            .get()
            - 1)
        .max(1)
        .min(work.len());
        let (send, answers) = std::sync::mpsc::channel::<Result<Answer, String>>();
        let send = Arc::new(send);
        if let Some(change) = &input.change {
            change.sender.set(Arc::downgrade(&send)).map_err(|_| "reused pricing notification")?;
            // Pair registration with notify before the first blocking receive.
            change.pending.fetch_or(false, Ordering::AcqRel);
        }
        let Answers {
            active,
            results,
            repriced,
        } = std::thread::scope(|scope| -> Result<Answers, String> {
            let auction = &auction;
            let active_sender = send.clone();
            let pricing = &input;
            scope.spawn(move || {
                let active = pricing.solve(pricing.credal, None, None, None, auction, |priced| {
                    if priced.searches == 1 {
                        let eligible = !priced.decision.changed.iter()
                            .any(|&i| pricing.unavailable(&priced.joint.columns[i], None));
                        let _ = active_sender.send(Ok(Answer::Repricing(None, eligible)));
                    }
                });
                let _ = active_sender.send(active.map(|p| Answer::Active(Box::new(p))));
            });
            for _ in 0..workers {
                let input = &input;
                let work = &work;
                let next = &next;
                let sender = send.clone();
                scope.spawn(move || {
                    while let Some((index, affected)) =
                        work.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
                    {
                        if auction.stop.load(Ordering::Acquire) {
                            break;
                        }
                        let proposal = input.propose(*index, affected, None, auction, |priced| {
                            if priced.searches == 1 {
                                let _ = sender.send(Ok(Answer::Repricing(Some(*index), false)));
                            }
                        });
                        if sender.send(proposal).is_err() {
                            break;
                        }
                    }
                });
            }
            drop(send);
            let out = collect(&answers, input.change.as_deref(), &auction.stop, None, false)?;
            auction.stop.store(true, Ordering::Relaxed);
            drop(answers);
            next.store(work.len(), std::sync::atomic::Ordering::Relaxed);
            Ok(out)
        })?;
        (active, results, repriced)
    };
    finish_bundle(
        &input,
        branches,
        work,
        &auction,
        branch_expiry,
        active,
        results,
        repriced,
        finish,
    )
}

#[allow(clippy::too_many_arguments)]
fn finish_bundle(
    input: &Pricing<'_>,
    mut branches: Vec<Value>,
    work: Vec<(usize, BTreeSet<(&String, &Key)>)>,
    auction: &Auction<'_>,
    resize_deadline: Option<Instant>,
    active: Option<Priced>,
    mut results: BTreeMap<usize, Proposal>,
    repriced: BTreeMap<usize, usize>,
    finish: impl FnOnce(Bundle) -> Result<(), String>,
) -> Result<(), String> {
        let incomplete = active.is_none() || results.len() < work.len();
        let mut priced = match active {
            Some(priced) => priced,
            None => input.timeout(auction)?,
        };
        for (index, _) in &work {
            results.entry(*index).or_insert(Proposal::Interrupted);
        }
        // A timed-out active assembly has zero evaluated columns. The
        // completed branch still has the full funding and depth certificate.
        let qualified = results
            .values()
            .any(|result| matches!(result, Proposal::Qualified(_)));
        let joint = match auction.funded.get().filter(|_| qualified) {
            Some(funded) if priced.decision.timed_out => funded,
            Some(funded) => {
                coordinates(&priced.joint, funded)?;
                &priced.joint
            }
            None => &priced.joint,
        };
        joint.require_debits()?;
        let mut bids = Vec::new();
        if priced.decision.tier.is_some() {
            bids.push(input.bid(&priced, None, &BTreeSet::new())??);
        }
        let mut interrupted = input.interrupted_branches.clone();
        for (index, proposal) in results {
            match proposal {
                Proposal::Interrupted => {
                    // A returned timeout replays through price_until at zero
                    // rounds. Only absent answers bypass pricing on replay.
                    if !repriced.contains_key(&index) {
                        interrupted.push(index);
                    }
                    branches[index] = json!({"index":index,"search_budget_hit":true});
                }
                Proposal::Qualified(bid) => bids.push(*bid),
                Proposal::Hold => continue,
                Proposal::Refused(reason) => {
                    branches[index] = json!({"index":index,"refusal":reason})
                }
            }
        }
        interrupted.sort_unstable();
        bids.sort_by(rank);
        let mut search = Search {
            change: input.change.as_deref(),
            limit: input.selection_limit,
            completed: 0,
        };
        let mut armed = Armed::new();
        let chosen = select(&input.admissions.initial, joint, &armed, &bids, &mut search)?;
        for &i in &chosen {
            armed.extend(bids[i].units.clone());
        }
        let mut displaced = None;
        let mut selected = Vec::new();
        let mut resize = Vec::new();
        for (i, bid) in bids.into_iter().enumerate() {
            if chosen.binary_search(&i).is_ok() {
                selected.push(bid);
                continue;
            }
            if let Some(index) = bid.index {
                branches[index] = json!({"index":index,"refusal":"shared exposure or depth","qualified":true,"same_law_lower":super::ratio(&bid.gain)});
                resize.push((index, bid.rates));
            } else {
                displaced = Some(json!({
                    "economics":bid.economics,
                    "same_law_lower":super::ratio(&bid.gain),
                    "alternatives":bid.orders.iter().filter(|order| !matches!(order.act,Act::Cancel{..})).filter_map(|order| order.decision.as_ref().map(|d| d.alternative)).collect::<BTreeSet<_>>(),
                    "orders":bid.orders.iter().map(|order| &order.client_order_id).collect::<Vec<_>>()
                }));
            }
        }
        // Price all possible reductions against the SAME certified reserve.
        // A resize cannot claim cash or depth ahead of another resize.
        if incomplete && !resize.is_empty() {
            search.limit = Some(search.completed);
        }
        if !resize.is_empty() && !search.stopped() {
            let mut smaller = Vec::new();
            let workers = std::thread::available_parallelism()
                .map_err(|e| e.to_string())?
                .get();
            for batch in resize.chunks(workers) {
                if search.stopped() {
                    break;
                }
                let remaining = match search.limit {
                    Some(limit) => limit
                        .checked_sub(search.completed)
                        .ok_or("selection evidence out of order")?,
                    None => batch.len(),
                };
                let options = std::thread::scope(|scope| {
                    let mut handles = Vec::new();
                    for (index, rates) in batch.iter().take(remaining) {
                        let law = &input.contingent[*index];
                        let slot = work
                            .binary_search_by_key(index, |(i, _)| *i)
                            .map_err(|_| "resize without a priced branch")?;
                        let affected = &work[slot].1;
                        let input = &input;
                        let reserved = &armed;
                        handles.push(scope.spawn(move || {
                            let credal = input.credal.replace(law)?;
                            let Some(mut residual) =
                                auction.cut.assemble_bounded(&credal, rates, resize_deadline)?
                            else {
                                return Ok(Proposal::Interrupted);
                            };
                            coordinates(joint, &residual)?;
                            let decision = input.search_remaining(
                                &mut residual,
                                reserved,
                                Some(law),
                                resize_deadline,
                            )?;
                            let priced = Priced {
                                refined: false,
                                joint: residual,
                                decision,
                                rates: rates.clone(),
                                searches: 1,
                            };
                            input.classify(&priced, *index, affected)
                        }));
                    }
                    handles
                        .into_iter()
                        .map(|handle| handle.join().map_err(|_| "resize worker panicked")?)
                        .collect::<Result<Vec<_>, String>>()
                })?;
                for option in options {
                    match option {
                        Proposal::Interrupted => {
                            search.limit = Some(search.completed);
                            break;
                        }
                        Proposal::Qualified(bid) => smaller.push(*bid),
                        Proposal::Hold | Proposal::Refused(_) => {}
                    }
                    search.completed += 1;
                }
            }
            smaller.sort_by(rank);
            if !smaller.is_empty() && !search.stopped() {
                let chosen = select(
                    &input.admissions.resized,
                    joint,
                    &armed,
                    &smaller,
                    &mut search,
                )?;
                for (i, bid) in smaller.into_iter().enumerate() {
                    if chosen.binary_search(&i).is_ok() {
                        armed.extend(bid.units.clone());
                        selected.push(bid);
                    }
                }
            }
        }
        if !selected.is_empty() && !joint.can_arm(&armed)? {
            return Err("selected contingent portfolio lost its funding certificate".into());
        }
        selected.sort_by_key(|bid| bid.index);
        if priced.decision.tier.is_some() && !selected.iter().any(|bid| bid.index.is_none()) {
            hold(&mut priced);
        }
        let mut out = Bundle {
            priced,
            selection_limit: search.limit,
            displaced,
            requests: vec![],
            sleeve_orders: vec![],
            active: 0,
            interrupted,
            repriced,
            branches,
            acts: vec![],
        };
        for bid in selected {
            if let Some(index) = bid.index {
                out.branches[index] = json!({
                    "index":index, "valid_until_ns":input.contingent[index].valid_until_ns,
                    "economics":bid.economics,
                    "orders": bid.orders.iter().map(|o| &o.client_order_id).collect::<Vec<_>>(),
                    "same_law_lower":super::ratio(&bid.gain),
                });
                out.acts.extend(bid.acts);
            } else {
                out.active = bid.orders.len();
            }
            out.requests.extend(bid.orders);
            out.sleeve_orders.extend(bid.attribution);
        }
        finish(out)
}

#[derive(Serialize, Deserialize)]
struct Address {
    run: u64,
    slot: u32,
    stream: Option<u64>,
    sequence: u64,
}

impl Address {
    fn from_input(d: &Dependency) -> Self {
        Self {
            run: d.publication.run,
            slot: d.publication.slot,
            stream: d.publication.stream_id,
            sequence: d.sequence,
        }
    }

    fn replay(
        &self,
        market: &Market,
        source: &GuardSource,
        decision: &DecisionRef,
        age: u64,
    ) -> Result<Dependency, String> {
        let (receipt, stamp, input) = match source {
            GuardSource::Book { origin, listing } => {
                let book = market.book(origin, listing).ok_or("missing cited depth")?;
                if (book.stream_id != 0).then_some(book.stream_id) != self.stream {
                    return Err("cited book has a different stream".into());
                }
                (book.cut, book.updated_at, Input::Book { epoch: book.epoch })
            }
            GuardSource::Stream { party, quantity } => {
                let tick = reaction::measurement(market, party, quantity)?;
                (
                    tick.cut,
                    tick.stamp,
                    Input::series(tick.stream_label.clone(), tick.valid_at.as_ref())?,
                )
            }
        };
        Ok(Dependency {
            source: source.clone(),
            publication: Publication {
                run: self.run,
                slot: self.slot,
                stream_id: self.stream,
                generation: decision.cut,
                version: decision.menu,
                cut: receipt.checked_add(1).ok_or("market receipt overflow")?,
                stamp,
            },
            sequence: self.sequence,
            input,
            max_age_ns: age,
        })
    }
}

// Cancellations remain immediately dispatchable. Every entry in the
// conditional portfolio has already competed in the same funding rows.
fn entries(made: &Made) -> impl Iterator<Item = &OrderRequest> {
    made.requests
        .iter()
        .filter(|r| matches!(r.act, Act::Enter { .. } | Act::RfqQuote { .. }))
}

fn dependencies(
    made: &Made,
    clocks: &MarketClocks,
    mut lookup: impl FnMut(&GuardSource, &DecisionRef, u64) -> Result<Dependency, String>,
) -> Result<Vec<Dependency>, String> {
    let mut inputs: Vec<Dependency> = Vec::new();
    let mut positions = BTreeMap::<Source, usize>::new();
    let mut probe_only = Vec::<bool>::new();
    let observed = made.record["evidence"]["market"]["monotonic_ns"].as_u64();
    let contingent_parents: std::collections::BTreeSet<&str> = made
        .requests
        .iter()
        .filter_map(|r| r.contingent.as_ref().map(|p| p.client_order_id.as_str()))
        .collect();
    for request in entries(made) {
        let decision = request.decision.as_ref().ok_or("entry missing decision")?;
        if decision.cut != clocks.cut {
            return Err("entry references a different market clock cut".into());
        }
        let base_age = validity_ns(!matches!(
            request.act,
            Act::Enter {
                immediate: false,
                ..
            }
        ));
        let guarded = !request.guards.is_empty() || request.semantic.is_some();
        let age = if guarded && request.deadline_monotonic_ns == u64::MAX {
            u64::MAX
        } else if guarded {
            match observed {
                Some(obs)
                    if obs
                        .checked_add(base_age)
                        .is_some_and(|lim| request.deadline_monotonic_ns > lim) =>
                {
                    request.deadline_monotonic_ns - obs
                }
                _ => base_age,
            }
        } else {
            base_age
        };
        let is_probe = request.contingent.is_none()
            && contingent_parents.contains(request.client_order_id.as_str());
        let mut require = |source: &GuardSource, unaged_probe: bool| -> Result<(), String> {
            let name = Source::of(source);
            if let Some(&index) = positions.get(&name) {
                let d = &mut inputs[index];
                d.max_age_ns = d.max_age_ns.min(age);
                probe_only[index] &= unaged_probe;
                return Ok(());
            }
            let input = lookup(source, decision, age)?;
            // The decision cut and chain are custody's. Market receipts
            // may run ahead independently but must already have been seen.
            if observed.is_some_and(|end| input.publication.stamp.monotonic_ns > end)
                || (observed.is_none() && input.publication.cut > decision.cut)
            {
                return Err("entry trigger changed during valuation".into());
            }
            positions.insert(name, inputs.len());
            inputs.push(input);
            probe_only.push(unaged_probe);
            Ok(())
        };
        for guard in &request.guards {
            require(&guard.source, false)?;
        }
        if let Act::Enter {
            listing,
            immediate: true,
            ..
        } = &request.act
        {
            require(
                &GuardSource::Book {
                    origin: request.origin.clone(),
                    listing: listing.clone(),
                },
                is_probe,
            )?;
        }
    }
    // Combine the base windows before translating from the stream clock to
    // the raw publication clock. A shared depth/guard must use the tighter one.
    for (input, unaged_probe) in inputs.iter_mut().zip(probe_only) {
        bind_freshness(input, clocks, observed, unaged_probe)?;
    }
    Ok(inputs)
}

fn bind_freshness(
    input: &mut Dependency,
    clocks: &MarketClocks,
    cut_ns: Option<u64>,
    unaged_probe: bool,
) -> Result<(), String> {
    let raw = input.publication.stamp.monotonic_ns;
    let observed = match &input.source {
        GuardSource::Book { origin, listing } => {
            let stream = match input.publication.stream_id {
                Some(0) => return Err("streamless book cited as a socket".into()),
                Some(id) => id,
                None => 0,
            };
            let Input::Book { epoch } = &input.input else {
                return Err("book clock requires a depth publication".into());
            };
            clocks
                .publication(
                    &(origin.clone(), view::scoped_key(listing.id())),
                    stream,
                    raw,
                    *epoch,
                    input.publication.cut,
                )
                .ok_or("book revision differs from the selected market clock")?
        }
        GuardSource::Stream { party, quantity } => {
            let key = (
                view::scoped_key(party.id()),
                view::scoped_key(quantity.id()),
            );
            if clocks.measurement(&key, input.publication.cut) != Some(raw) {
                return Err("measurement differs from the selected market clock".into());
            }
            return Ok(());
        }
    };
    if cut_ns.is_some_and(|cut| observed > cut) {
        return Err("book continuity observed after valuation".into());
    }
    // Keep the original stamp for the cell identity check at exercise.
    // The request's absolute grant still caps every later publication.
    let anchor = if unaged_probe {
        match cut_ns {
            Some(cut) if cut > observed => cut,
            Some(_) | None => observed,
        }
    } else {
        observed
    };
    if input.max_age_ns == u64::MAX {
        return Ok(());
    }
    let deadline = anchor
        .checked_add(input.max_age_ns)
        .ok_or("book deadline overflow")?;
    input.max_age_ns = deadline.checked_sub(raw).ok_or("book clock regressed")?;
    Ok(())
}

fn commit(made: &mut Made, inputs: &[Dependency], grants: &[Value]) -> Result<(), String> {
    let authorizations = made.record["authorizations"]
        .as_array_mut()
        .ok_or("missing grants")?;
    let mut replacement = grants.iter();
    for (request, grant) in made.requests.iter().zip(authorizations) {
        if matches!(request.act, Act::Enter { .. } | Act::RfqQuote { .. }) {
            *grant = replacement
                .next()
                .ok_or("missing conditional grant")?
                .clone();
        }
    }
    if replacement.next().is_some() {
        return Err("unassigned conditional grant".into());
    }
    let addresses: Vec<_> = inputs.iter().map(Address::from_input).collect();
    made.record["market_cells"] = json!(addresses);
    Ok(())
}

pub(super) fn prepare(
    made: &mut Made,
    market: &mut intake::markets::Markets,
    snapshot: &mut reaction::Snapshot,
) -> Result<(), String> {
    let orders: Vec<_> = entries(made).cloned().collect();
    // Public revisions can advance between freezes at one custody cut.
    if !std::sync::Arc::ptr_eq(&made.clocks, &snapshot.clocks) {
        return Err("reaction snapshot differs from the priced clock revision".into());
    }
    snapshot.register(&orders, &made.record);
    if orders.is_empty() {
        return Ok(());
    }
    let inputs = dependencies(made, &made.clocks, |source, decision, age| {
        snapshot
            .priced(source, decision.cut, decision.menu, age)
            .map_err(str::to_owned)
    })?;
    let plan = reaction::Plan::prepare(snapshot, &made.requests, &inputs, market)?;
    commit(made, &inputs, plan.authorizations())?;
    made.plan = Some(plan);
    Ok(())
}

pub(super) fn replay(made: &mut Made, market: &Market, cells: &Value) -> Result<(), String> {
    let addresses: Vec<Address> =
        serde_json::from_value(cells.clone()).map_err(|e| e.to_string())?;
    let mut addresses = addresses.iter();
    let inputs = dependencies(made, &made.clocks, |source, decision, age| {
        addresses
            .next()
            .ok_or("missing market citation")?
            .replay(market, source, decision, age)
    })?;
    if addresses.next().is_some() || inputs.is_empty() {
        return Err("unconsumed conditional citations".into());
    }
    let mut bindings = Bindings::new(&inputs)?;
    let mut grants = Vec::new();
    for order in entries(made) {
        bindings.bind(order)?;
        grants.push(bindings.authorization(&order.client_order_id)?.0);
    }
    commit(made, &inputs, &grants)
}

#[cfg(test)]
mod tests {
    use super::*;
    use desk::outcome::Resolution;

    #[test]
    fn vacuous_replacement_withdraws_joint_bounds_and_keeps_other_origins() {
        let listing = (b"registry".to_vec(), b"claim".to_vec());
        let event = |origin: &str| {
            (
                origin.to_owned(),
                listing.clone(),
                Resolution::Determined(Q::one()),
            )
        };
        let bound = |at: Vec<_>| Law::World {
            at: Arc::from(at),
            lower: Q::one(),
            upper: Q::one(),
        };
        let prior = [
            bound(vec![event("observed")]),
            bound(vec![event("other"), event("observed")]),
            bound(vec![event("other")]),
        ];
        let mut branch = ConditionalLaw {
            claims: vec![("observed".into(), listing.clone())],
            guards: Vec::new(),
            valid_until_ns: 1,
            credal: desk::outcome::credal::CredalSet::vacuous(),
        };
        let book = LawBook::new(&prior, &[]);
        let revised = book.replace(&branch).unwrap();
        assert!(
            matches!(revised.settlement().collect::<Vec<_>>().as_slice(), [Law::World { at, .. }] if at.as_ref() == [event("other")])
        );
        branch.credal.laws.push(bound(vec![event("other")]));
        assert!(book.replace(&branch).is_err());
    }
}
