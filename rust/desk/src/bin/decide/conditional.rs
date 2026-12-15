//! Bind conditional entries to the exact market snapshot used to fund them.
//! Replay restores only the physical cell address from the WAL. The price,
//! epoch, source, clock and dependency order come from the replayed market.
use super::{
    decide_priced_with_sleeves, reaction, requests_with_sleeves, validity_ns, BankrollState,
    Column, CredalSet, Fixings, InputTimes, Key, Made, Priced, QuoteGuard, Scoped, Sleeve,
    SleeveLedger, SleeveOrderRecord, Q,
};
use desk::hot_path::market::{Bindings, Dependency, Input, Publication};
use desk::outcome::menu::{book_liveness_map, book_observed_ns};
use desk::outcome::{credal::Law, joint::Joint, observation::ConditionalLaw};
use exact::{certificate::Verdict, sparse::check_sparse_primal};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::time::{Duration, Instant};
use view::{Act, DecisionRef, GuardSource, Market, OrderRequest};

pub(super) struct Pricing<'a> {
    pub scoped: &'a Scoped,
    pub bankroll: &'a BankrollState,
    pub credal: &'a CredalSet,
    pub contingent: &'a [ConditionalLaw],
    pub branch_base: &'a [Law],
    pub rates: &'a BTreeMap<view::state::AccountKey, Q>,
    pub sleeves: &'a SleeveLedger,
    pub sleeve_of: &'a dyn Fn(&Column) -> Sleeve,
    pub search_budget: Option<Duration>,
    pub force_budget_hit: bool,
    pub interrupted_branch: Option<usize>,
    pub times: &'a InputTimes,
    pub fixings: &'a Fixings,
    pub dependencies: &'a BTreeMap<(String, Key), Vec<QuoteGuard>>,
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
    pub interrupted: Option<usize>,
    pub branches: Vec<Value>,
    pub acts: Vec<Value>,
}

impl Pricing<'_> {
    fn solve(&self, credal: &CredalSet, budget: Option<Duration>) -> Result<Priced, String> {
        decide_priced_with_sleeves(
            self.scoped,
            self.bankroll,
            credal,
            self.rates,
            proposer::factored::envelope::Goal::Publish,
            self.sleeves,
            Some(self.sleeve_of),
            budget,
            self.force_budget_hit,
        )
    }

    // The unrestricted optimum can repeat an already armed column or
    // exhaust a pool that another crossing can still draw on. Search the
    // remaining rows under the same prices and settlement law. Keep the
    // original problem for the final all-exercised certificate.
    fn search_remaining(
        &self,
        priced: &mut Priced,
        reserved: &[Q],
        start: Instant,
    ) -> Result<(), String> {
        let joint = &mut priced.joint;
        let incremental: Vec<_> = reserved.iter().zip(&joint.hold)
            .map(|(used, held)| used.sub(held)).collect();
        let mut point = proposer::factored::hold_point(&joint.problem, &incremental)
            .map_err(|error| error.to_string())?;
        let mut remaining = point.split_off(joint.columns.len());
        let sleeves: Vec<_> = joint.columns.iter().map(self.sleeve_of).collect();
        let mut caps = Vec::new();
        for (index, column) in joint.columns.iter_mut().enumerate() {
            if incremental[index].is_positive() {
                caps.push((index, std::mem::replace(&mut column.units, Q::zero())));
            }
        }
        std::mem::swap(&mut joint.problem.portfolio_b, &mut remaining);
        let decision = desk::outcome::joint::decide_with_sleeves_bounded(
            joint, self.sleeves, &sleeves, self.search_budget.map(|limit| start + limit),
        );
        joint.problem.portfolio_b = remaining;
        for (index, cap) in caps {
            joint.columns[index].units = cap;
        }
        priced.decision = decision?;
        priced.searches += 1;
        Ok(())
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
            self.issued,
            self.menu,
            self.chain,
            self.cut,
            deadline,
            self.sleeve_of,
            branch,
        )
    }
}

// A crossing replaces the old observation, even if the new bound is vacuous.
// A joint event mentioning any replaced claim cannot be kept in part.
fn replace(base: &[Law], branch: &ConditionalLaw) -> Result<CredalSet, String> {
    let affected: BTreeSet<_> = branch.claims.iter().map(|(o, k)| (o, k)).collect();
    let mut priced = BTreeSet::new();
    for replacement in &branch.credal.laws {
        let Law::World { at, .. } = replacement else {
            return Err("conditional observation must price settlement events".into());
        };
        if at.is_empty() {
            return Err("conditional settlement event has no claims".into());
        }
        for (origin, listing, _) in at {
            if !affected.contains(&(origin, listing)) {
                return Err("conditional law prices a claim outside its coverage".into());
            }
            priced.insert((origin, listing));
        }
    }
    let retained = base.iter().filter(|law| match law {
        Law::World { at, .. } => !at.iter().any(|(o, k, _)| affected.contains(&(o, k))),
        Law::ConditionalFill { order, .. } => {
            let claim = (&order.origin, &order.listing);
            !affected.contains(&claim) || priced.contains(&claim)
        }
        // Settlement identities and measured marginal contacts remain
        // binding when an observation changes.
        Law::Rows { .. } | Law::Combination { .. } | Law::Contact { .. }
        | Law::Event { .. } | Law::Accrual(_) => true,
    });
    Ok(CredalSet {
        laws: retained.chain(&branch.credal.laws).cloned().collect(),
    })
}

// A repriced leg can move every combination above it, including nested
// combinations. Walk the settlement graph even when the leg has no book.
fn dependents(laws: &[Law]) -> BTreeMap<&Key, Vec<&Key>> {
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
    listings: &BTreeMap<&'a Key, BTreeSet<&'a String>>,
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
                    affected.extend(origins.iter().map(|&origin| (origin, output)));
                }
                pending.push(output);
            }
        }
    }
    affected
}

// Exercise is one-shot per native column. Never spend the proceeds of a
// pending cancellation, nor assume that two disjoint price bands are OCO.
fn combined(joint: &Joint, reserved: &[Q], next: &Priced) -> Result<Option<Vec<Q>>, String> {
    if joint.hold != next.joint.hold
        || joint.columns.len() != next.joint.columns.len()
        || joint
            .columns
            .iter()
            .zip(&next.joint.columns)
            .any(|(a, b)| a.source != b.source || a.units != b.units)
        || joint.problem.portfolio_a != next.joint.problem.portfolio_a
        || joint.problem.portfolio_b != next.joint.problem.portfolio_b
        || joint.reserved != next.joint.reserved
        || reserved.len() != joint.columns.len()
        || next.decision.units.len() != reserved.len()
    {
        return Err("contingent portfolio changed its funding coordinates".into());
    }
    let mut total = reserved.to_vec();
    for ((used, selected), held) in total.iter_mut().zip(&next.decision.units).zip(&joint.hold) {
        if selected == held {
            continue;
        }
        if used != held || selected.sub(held).is_negative() {
            return Ok(None);
        }
        *used = selected.clone();
    }
    let problem = &joint.problem;
    let Ok(point) = proposer::factored::hold_point(problem, &total) else {
        return Ok(None);
    };
    match check_sparse_primal(&problem.portfolio_a, &problem.portfolio_b, &point) {
        Verdict::Established { checked: true } => {}
        Verdict::Rejected { .. } => return Err("invalid contingent funding certificate".into()),
        Verdict::Refuted { .. } | Verdict::Established { checked: false } => return Ok(None),
    }
    Ok(joint.shared_depth_available(&total)?.then_some(total))
}

pub(super) fn price(input: Pricing<'_>) -> Result<Bundle, String> {
    let start = Instant::now();
    let priced = input.solve(input.credal, input.search_budget)?;
    let (requests, sleeve_orders) = input.requests(&priced, None)?;
    let mut out = Bundle {
        priced,
        active: requests.len(),
        requests,
        sleeve_orders,
        branches: Vec::new(),
        acts: Vec::new(),
        interrupted: None,
    };
    if input.contingent.is_empty() || out.priced.decision.timed_out {
        return Ok(out);
    }
    let joint = &out.priced.joint;
    // Funding every subset by the all-exercised point requires monotone
    // debits. A negative ticket coefficient would let another ticket rely
    // on proceeds that might never arrive.
    if joint
        .problem
        .portfolio_a
        .coefficients
        .iter()
        .any(|entry| entry.column < joint.columns.len() && entry.value.is_negative())
    {
        return Err("a portfolio row credits unexecuted contingent proceeds".into());
    }
    // Only a native column can turn a forecast into an order. Index those
    // coordinates once, before running any additional portfolio searches.
    let outputs = dependents(input.branch_base);
    let mut listings = BTreeMap::<_, BTreeSet<_>>::new();
    for leg in joint.columns.iter().flat_map(|column| &column.unit) {
        listings
            .entry(&leg.listing)
            .or_default()
            .insert(&leg.origin);
    }
    let mut reserved: Vec<_> = joint
        .hold
        .iter()
        .zip(&out.priced.decision.units)
        .map(|(held, chosen)| held.max(chosen))
        .collect();
    for (index, law) in input.contingent.iter().enumerate() {
        if input.interrupted_branch == Some(index) {
            out.interrupted = Some(index);
            break;
        }
        let at = input.issued.monotonic_ns;
        if law.claims.is_empty() || law.guards.is_empty() || law.valid_until_ns <= at {
            return Err("invalid contingent observation horizon or coverage".into());
        }
        let affected = affected_claims(law, &outputs, &listings);
        if affected.is_empty() {
            out.branches
                .push(json!({"index": index, "refusal": "no executable claim"}));
            continue;
        }
        if let Err(reason) = input.times.oldest(at, &law.guards, at) {
            out.branches
                .push(json!({"index": index, "refusal": reason}));
            continue;
        }
        let budget = match input.search_budget {
            Some(limit) => {
                let Some(left) = limit.checked_sub(start.elapsed()) else {
                    out.interrupted = Some(index);
                    break;
                };
                Some(left)
            }
            None => None,
        };
        let mut priced = input.solve(&replace(input.branch_base, law)?, budget)?;
        if priced.decision.timed_out {
            out.interrupted = Some(index);
            break;
        }
        if priced.decision.tier.is_none() {
            out.branches.push(json!({"index": index, "hold": true}));
            continue;
        }
        let mut admission = combined(joint, &reserved, &priced)?;
        if admission.is_none() && reserved != joint.hold {
            input.search_remaining(&mut priced, &reserved, start)?;
            if priced.decision.timed_out {
                out.interrupted = Some(index);
                break;
            }
            if priced.decision.tier.is_some() {
                admission = combined(joint, &reserved, &priced)?;
            }
        }
        let Some(total) = admission else {
            out.branches
                .push(json!({"index": index, "refusal": "shared exposure or depth"}));
            continue;
        };
        let (orders, attribution) = input.requests(&priced, Some(law))?;
        if orders.is_empty()
            || !attribution
                .iter()
                .any(|leg| affected.contains(&(&leg.origin, &leg.listing)))
        {
            out.branches
                .push(json!({"index": index, "refusal": "no affected entry"}));
            continue;
        }
        if let Err(reason) = orders.iter().try_for_each(|order| {
            let immediate = !matches!(
                order.act,
                Act::Enter {
                    immediate: false,
                    ..
                }
            );
            input
                .times
                .observed(order, at)
                .and_then(|ns| desk::outcome::menu::current_at(ns, at, immediate))
        }) {
            out.branches
                .push(json!({"index": index, "refusal": reason}));
            continue;
        }
        let economics = super::economics(
            &priced.joint,
            &priced.decision,
            input.bankroll,
            &orders,
            &[],
            &BTreeMap::new(),
        )?;
        reserved = total;
        out.branches.push(json!({
            "index": index,
            "valid_until_ns": law.valid_until_ns,
            "economics": economics,
            "orders": orders.iter().map(|o| &o.client_order_id).collect::<Vec<_>>(),
            "same_law_lower": priced.decision.same_law_lower.as_ref().map(super::ratio),
        }));
        out.acts.extend(super::decision_acts(
            &priced.joint,
            &priced.decision,
            input.scoped,
        ));
        out.requests.extend(orders);
        out.sleeve_orders.extend(attribution);
    }
    Ok(out)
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
    liveness: &BTreeMap<(String, u64), u64>,
    mut lookup: impl FnMut(&GuardSource, &DecisionRef, u64) -> Result<Dependency, String>,
) -> Result<Vec<Dependency>, String> {
    let mut inputs: Vec<Dependency> = Vec::new();
    let observed = made.record["evidence"]["market"]["monotonic_ns"].as_u64();
    for request in entries(made) {
        let decision = request.decision.as_ref().ok_or("entry missing decision")?;
        let age = validity_ns(!matches!(request.act, Act::Enter { immediate: false, .. }));
        let mut require = |source: &GuardSource| -> Result<(), String> {
            if let Some(d) = inputs.iter_mut().find(|d| d.source == *source) {
                d.max_age_ns = d.max_age_ns.min(age);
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
            inputs.push(input);
            Ok(())
        };
        for guard in &request.guards {
            require(&guard.source)?;
        }
        if let Act::Enter {
            listing,
            immediate: true,
            ..
        } = &request.act
        {
            require(&GuardSource::Book {
                origin: request.origin.clone(),
                listing: listing.clone(),
            })?;
        }
    }
    // Combine the base windows before translating from the stream clock to
    // the raw publication clock. A shared depth/guard must use the tighter one.
    for input in &mut inputs {
        bind_freshness(input, liveness, observed)?;
    }
    Ok(inputs)
}

fn bind_freshness(
    input: &mut Dependency,
    liveness: &BTreeMap<(String, u64), u64>,
    cut_ns: Option<u64>,
) -> Result<(), String> {
    let GuardSource::Book { origin, .. } = &input.source else {
        return Ok(());
    };
    let Some(stream) = input.publication.stream_id else {
        return Ok(());
    };
    let raw = input.publication.stamp.monotonic_ns;
    let observed = book_observed_ns(liveness, origin, stream, raw);
    if cut_ns.is_some_and(|cut| observed > cut) {
        return Err("book continuity observed after valuation".into());
    }
    // Keep the original stamp for the cell identity check at exercise.
    // The request's absolute grant still caps every later publication.
    let deadline = observed.checked_add(input.max_age_ns).ok_or("book deadline overflow")?;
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
    if orders.is_empty() {
        return Ok(());
    }
    let inputs = dependencies(made, &snapshot.liveness, |source, decision, age| {
        snapshot
            .priced(source, decision.cut, decision.menu, age)
            .map_err(str::to_owned)
    })?;
    let plan = reaction::Plan::prepare(snapshot, orders, &inputs, market)?;
    commit(made, &inputs, plan.authorizations())?;
    made.requests
        .retain(|r| !matches!(r.act, Act::Enter { .. } | Act::RfqQuote { .. }));
    made.plan = Some(plan);
    Ok(())
}

pub(super) fn replay(made: &mut Made, market: &Market, cells: &Value) -> Result<(), String> {
    let addresses: Vec<Address> =
        serde_json::from_value(cells.clone()).map_err(|e| e.to_string())?;
    let mut addresses = addresses.iter();
    let inputs = dependencies(made, &book_liveness_map(market), |source, decision, age| {
        addresses
            .next()
            .ok_or("missing market citation")?
            .replay(market, source, decision, age)
    })?;
    if addresses.next().is_some() || inputs.is_empty() {
        return Err("unconsumed conditional citations".into());
    }
    let mut bindings = Bindings::new();
    let mut grants = Vec::new();
    for order in entries(made) {
        bindings.bind(order, &inputs)?;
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
            (origin.to_owned(), listing.clone(), Resolution::Determined(Q::one()))
        };
        let bound = |at| Law::World { at, lower: Q::one(), upper: Q::one() };
        let prior = [
            bound(vec![event("observed")]),
            bound(vec![event("other"), event("observed")]),
            bound(vec![event("other")]),
        ];
        let mut branch = ConditionalLaw {
            claims: vec![("observed".into(), listing.clone())],
            guards: Vec::new(),
            valid_until_ns: 1,
            credal: CredalSet::vacuous(),
        };
        let revised = replace(&prior, &branch).unwrap();
        assert!(matches!(&revised.laws[..], [Law::World { at, .. }] if at == &[event("other")]));
        branch.credal.laws.push(bound(vec![event("other")]));
        assert!(replace(&prior, &branch).is_err());
    }
}
