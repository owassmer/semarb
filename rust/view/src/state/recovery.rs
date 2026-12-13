//! Cash follows the keeper's unit of settlement. A posting is an application
//! to one execution or to the entire claim, never to every order that touched it.
use super::*;
use exact::conservation::{closed_shortfall, remaining_commitment};

/// A partition of recorded cash, independent of funding authority and of
/// whether the desk sent these orders. No inference from receipt proximity.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct ClaimCash {
    pub orders: BTreeMap<String, BTreeSet<String>>,
    pub trades: BTreeSet<String>,
    pub without_principal: BTreeSet<String>,
    pub without_matching_commission: BTreeSet<String>,
    pub discharges: BTreeSet<String>,
    pub postings: BTreeMap<String, Q>,
}

impl ClaimCash {
    pub fn net(&self) -> Q {
        sum_postings(&self.postings.values().cloned().collect::<Vec<_>>())
    }
    pub fn shortfall(&self) -> Q {
        closed_shortfall(&self.postings.values().cloned().collect::<Vec<_>>())
    }
}

fn fill_inside_limit(f: &FillRecord, price: &Q) -> bool {
    let (cap, actual) = match f.side {
        Side::Buy => (price, &f.price),
        Side::Sell => (&f.price, price),
    };
    conservation_admits(&remaining_commitment(cap, actual))
}

impl AccountLedger {
    /// A zero signed position can be two live complementary rights. Match
    /// native acquisitions to disposals and actual discharges separately
    /// for each side. This is a unit partition, not verification of the
    /// payment formula, cash coverage or a release of a reserve.
    fn discharged_units(&self, claim: &ClaimCash) -> bool {
        let mut long = Vec::new();
        let mut short = Vec::new();
        for trade in &claim.trades {
            let Some(fill) = self.fills.get(trade) else {
                return false;
            };
            if !fill.qty.is_positive() || fill.side != fill.intent.yes_side() {
                return false;
            }
            let units = if fill.intent.is_short_leg() {
                &mut short
            } else {
                &mut long
            };
            units.push(if fill.intent.is_buy() {
                fill.qty.clone()
            } else {
                fill.qty.neg()
            });
        }
        let mut receipts = BTreeSet::new();
        for id in claim.postings.keys() {
            let Some(p) = self.posting_inputs.get(id) else {
                continue;
            };
            let (yes, no) = if let Some(r) = self.settlement_claims.get(id) {
                if r.record_id != p.record_id
                    || r.listing != p.listing
                    || !r.after_quantity.is_zero()
                    || r.applied_cash.as_ref() != claim.postings.get(id)
                {
                    return false;
                }
                (r.bound_yes_claim.as_ref(), r.bound_no_claim.as_ref())
            } else if p.kind == "settlement_revenue" {
                let quantity = |name: &str| {
                    let mut fields = p.inputs.iter().filter(|(field, _)| field == name);
                    let (_, value) = fields.next()?;
                    fields.next().is_none().then_some(value)
                };
                (quantity("yes_count"), quantity("no_count"))
            } else {
                continue;
            };
            let (Some(yes), Some(no)) = (yes, no) else {
                return false;
            };
            if !receipts.insert(p.record_id.clone()) {
                return false;
            }
            long.push(yes.neg());
            short.push(no.neg());
        }
        receipts == claim.discharges
            && sum_postings(&long).is_zero()
            && sum_postings(&short).is_zero()
    }

    /// An independent execution report cannot supply a zero commission by
    /// omission. This is the keeper figure, not verification of its formula.
    pub fn reported_commission(&self, trade_id: &str) -> Option<Q> {
        let fill = self.fills.get(trade_id)?;
        match self.separate_commissions.get(trade_id) {
            Some(id) => self.postings.get(id).map(|p| p.amount.neg()),
            None => Some(fill.fee.clone()),
        }
    }
    /// The principal must identify the actual trade. Commission needs its own
    /// posting edge; an execution adapter's zero placeholder is not evidence.
    pub fn claim_cash(&self) -> Result<BTreeMap<Key, ClaimCash>, &'static str> {
        let mut groups = BTreeMap::<Key, ClaimCash>::new();
        let mut memberships = BTreeMap::new();
        for fill in self.fills.values() {
            let key = scoped_key(fill.listing.id());
            let row = groups.entry(key.clone()).or_default();
            if memberships
                .insert(&fill.order_id, key.clone())
                .is_some_and(|k| k != key)
            {
                return Err("order spans distinct settlement claims");
            }
            row.orders.entry(fill.order_id.clone()).or_default();
            row.trades.insert(fill.trade_id.clone());
        }
        let mut principal = BTreeSet::new();
        let mut commissions = BTreeMap::<String, Vec<Q>>::new();
        for (id, post) in &self.postings {
            let input = self.posting_inputs.get(id);
            let fee = self.order_fee_inputs.get(id);
            let mut edges = Vec::new();
            if let Some((o, t)) = self.execution_postings.get(id) {
                edges.push((o, t));
            }
            if let Some(p) = input {
                if let Some(order) = &p.order_id {
                    edges.push((order, &p.record_id));
                }
            }
            if let Some(p) = fee {
                edges.push((&p.order_id, &p.record_id));
            }
            if let Some(&(order, trade)) = edges.first() {
                if edges.iter().any(|e| *e != (order, trade)) {
                    return Err("conflicting order/trade posting edges");
                }
                let Some(fill) = self.fills.get(trade) else {
                    return Err("posting before execution");
                };
                if fill.order_id != *order
                    || input.is_some_and(|p| p.listing != fill.listing)
                    || fee.is_some_and(|p| p.listing != fill.listing)
                    || self
                        .posting_terms
                        .get(id)
                        .and_then(|p| p.order_id.as_ref())
                        .is_some_and(|o| o != order)
                {
                    return Err("execution posting identity mismatch");
                }
                let row = groups
                    .get_mut(&scoped_key(fill.listing.id()))
                    .ok_or("missing claim")?;
                if input.is_some_and(|p| p.kind == "execution_principal") {
                    if !principal.insert(trade.clone()) {
                        return Err("duplicate principal");
                    }
                } else {
                    commissions
                        .entry(trade.clone())
                        .or_default()
                        .push(post.amount.clone());
                }
                row.orders
                    .get_mut(order)
                    .ok_or("missing order")?
                    .insert(id.clone());
                row.postings.insert(id.clone(), post.amount.clone());
            } else if let Some(p) = input {
                if let Some(row) = groups.get_mut(&scoped_key(p.listing.id())) {
                    if self.settlement_claims.contains_key(id) || p.kind == "settlement_revenue" {
                        row.discharges.insert(p.record_id.clone());
                    }
                    row.postings.insert(id.clone(), post.amount.clone());
                }
            } else if self
                .posting_terms
                .get(id)
                .is_some_and(|e| e.order_id.is_some())
            {
                return Err("order posting without an execution edge");
            }
        }
        for row in groups.values_mut() {
            for t in &row.trades {
                if !principal.contains(t) {
                    row.without_principal.insert(t.clone());
                }
                if !commissions.get(t).is_some_and(|amounts| {
                    Some(sum_postings(amounts).neg()) == self.reported_commission(t)
                }) {
                    row.without_matching_commission.insert(t.clone());
                }
            }
        }
        Ok(groups)
    }
}

/// A private, past-tense receipt. A later balance does not move the instant
/// of first use. A correction appends a retraction, never overwrites history.
#[derive(Clone)]
pub struct CapitalRelease {
    pub at: u64,
    pub inventory: u64,
    pub available: u64,
    pub clients: BTreeSet<ReserveKey>,
    pub cash: ClaimCash,
    pub retracted_at: Option<u64>,
    pool: AccountKey,
    listing: Key,
    reserves: Vec<(ReserveKey, Reserve)>,
}

#[derive(Default, Clone)]
pub(super) struct Recoveries {
    // An index by client, not a copy of the payment per client.
    active: BTreeMap<ReserveKey, usize>,
    last_change: Option<u64>,
    history: Vec<CapitalRelease>,
    submitted: BTreeMap<ReserveKey, (u64, Reserve)>,
    entries: BTreeMap<ReserveKey, (ReserveKey, [SourceVersion; 2])>,
    limits: BTreeMap<ReserveKey, (Q, Q)>,
    // Once-only identity and sticky transport evidence survive disposition.
    contradicted: BTreeSet<ReserveKey>,
    // Identity of each loss already accrued from a negative fee/carry posting.
    pub(super) charges: BTreeMap<(AccountKey, String), Q>,
}

/// A settlement can discharge several clients, but a position posting can
/// witness only one execution. Signed net zero alone cannot discharge two
/// complementary prepaid claims.
fn position_partition(
    ledger: &AccountLedger,
    inventory: &AccountPositions,
    listing: &Key,
    trades: &BTreeSet<String>,
    discharges: &BTreeSet<String>,
) -> bool {
    let Some(position) = inventory.positions.get(listing) else {
        return false;
    };
    if !inventory.conflicts.is_empty() {
        return false;
    }
    let mut seen = BTreeSet::new();
    let mut retired = BTreeSet::new();
    for (id, delta) in &position.postings {
        let Some(p) = inventory.posting_inputs.get(id) else {
            return false;
        };
        if p.posting_id != *id || p.listing != position.listing {
            return false;
        }
        if let Some(order) = &p.order_id {
            let Some(f) = ledger.fills.get(&p.record_id) else {
                return false;
            };
            if p.kind != "execution_position"
                || f.order_id != *order
                || f.listing != p.listing
                || !f.qty.is_positive()
                || f.intent.yes_side() != f.side
                || !seen.insert(p.record_id.clone())
            {
                return false;
            }
            let expected = match f.side {
                Side::Buy => f.qty.clone(),
                Side::Sell => f.qty.neg(),
            };
            if *delta != expected {
                return false;
            }
        } else if p.kind != "settlement_position" || !retired.insert(p.record_id.clone()) {
            return false;
        }
    }
    if &seen != trades || &retired != discharges {
        return false;
    }
    let total = sum_postings(&position.postings.values().cloned().collect::<Vec<_>>());
    if !discharges.is_empty() && !total.is_zero() {
        return false;
    }
    match (&position.attestation, &inventory.inventory) {
        (mark, Some(items))
            if !items.contains_key(listing)
                && inventory
                    .inventory_cut
                    .is_some_and(|at| mark.as_ref().is_none_or(|p| p.cut <= at)) =>
        {
            total.is_zero()
        }
        (Some(mark), _) => {
            mark.qty == total && mark.asset.as_ref().is_none_or(|v| v == &ledger.asset)
        }
        (None, _) => false,
    }
}

impl View {
    /// Simultaneous loss and deployed-principal tests against a single word,
    /// across all its keeper pools. Include only *unsent* legs in the proposal.
    /// Neither a realized gain nor tightening the acting set replenishes room.
    /// Pool solvency, exposure in other units, and any withdrawal or transfer
    /// require separate checks. No FX rate or zero opening can be inferred.
    pub fn check_shared_allocation(
        &self,
        origin: &str,
        asset: &Asset,
        additional_debit: &Q,
        additional_loss: &Q,
    ) -> Result<Q, String> {
        let word = self.word().ok_or("missing shared word")?;
        if word.bound_asset != *asset || !word.acting.iter().any(|o| o == origin) {
            return Err("foreign word scope".into());
        }
        if !self.recoveries.contradicted.is_empty() {
            return Err("contradictory custody evidence".into());
        }
        let mut draws = Vec::new();
        let mut covered = BTreeSet::new();
        for (k, r) in &self.open_reserves {
            if r.asset != *asset {
                return Err("unconverted outstanding exposure".into());
            }
            draws.push(r.original_debit.clone());
            covered.insert(k);
        }
        for (k, (unit, _)) in &self.committed_filled_loss {
            if unit != asset || !covered.insert(k) {
                return Err("unconverted or repeated filled exposure".into());
            }
            let (_, r) = self
                .recoveries
                .submitted
                .get(k)
                .ok_or("filled exposure lacks original WAL")?;
            if r.asset != *asset {
                return Err("filled exposure changed currency".into());
            }
            draws.push(r.original_debit.clone());
        }
        // Unknown open interest or an unassigned holding is not a free lot.
        // The operator may narrow the acting set but cannot shrink the set of
        // claims already being funded by this word.
        let mut positions = BTreeMap::<(String, String, Key), BTreeSet<String>>::new();
        for ledger in self.accounts.values().filter(|l| l.asset == *asset) {
            if !ledger.conflicts.is_empty()
                && (self.has_submissions(&ledger.origin, &ledger.account)
                    || !ledger.fills.is_empty()
                    || !ledger.orders.is_empty()
                    || !ledger.order_cancellations.is_empty()
                    || ledger.attested_hold.as_ref().is_some_and(|q| !q.is_zero()))
            {
                return Err("keeper conflict in shared allocation".into());
            }
            // A reconnect can deliver the keeper's entire archive after the
            // word. A dated principal identifies a pre-word execution only
            // through its retained occurrence and independently checked law.
            let mut historical = BTreeSet::new();
            let start = Int::of(Sign::Pos, Mag::from_u64(word.started_stamp.wall_ns));
            let prior_delivery = self.preword_physical_orders(ledger, &start);
            for (id, input) in &ledger.posting_inputs {
                if input.kind != "execution_principal" {
                    continue;
                }
                let Some(fill) = ledger.fills.get(&input.record_id) else {
                    continue;
                };
                if input.order_id.as_ref() == Some(&fill.order_id)
                    && input.listing == fill.listing
                    && input
                        .effective_at
                        .as_ref()
                        .is_some_and(|at| matches!(at.ticks_ns().compare(&start), Cmp::Less))
                    && ledger.postings.get(id).is_some_and(|p| {
                        p.effective_at == input.effective_at
                            && conservation_admits(
                                &self.check_recorded_posting(ledger, id, &p.amount),
                            )
                    })
                {
                    historical.insert(&fill.trade_id);
                }
            }
            let client = |id: &str| {
                self.order_id_to_client
                    .get(&(ledger.origin.clone(), ledger.account.clone(), id.to_owned()))
                    .map(|c| (ledger.origin.clone(), ledger.account.clone(), c.clone()))
            };
            for o in ledger.orders.values() {
                if !o.terminal
                    || o.cut >= word.started_cut
                        && !prior_delivery.contains(o.order_id.as_str())
                        && !matches!(
                            ledger.check_order_cumulative(&o.order_id),
                            Some(Cumulative::Agrees { .. })
                        )
                {
                    let key = client(&o.order_id).ok_or("untracked keeper order")?;
                    if !covered.contains(&key)
                        && !(o.terminal && self.capital_release(&key).is_some())
                    {
                        return Err("order lacks shared reserve".into());
                    }
                }
            }
            let mut prior = BTreeSet::new();
            let mut filled = BTreeMap::<&ReserveKey, Vec<Q>>::new();
            for f in ledger.fills.values() {
                let key = client(&f.order_id);
                if let Some(k) = key.as_ref().and_then(|k| covered.get(k)).copied() {
                    let (sent, r) = self
                        .recoveries
                        .submitted
                        .get(k)
                        .ok_or("fill lacks original WAL")?;
                    let (qty, limit) = self
                        .recoveries
                        .limits
                        .get(k)
                        .ok_or("fill lacks submitted quantity")?;
                    let order = ledger.orders.get(&f.order_id).ok_or("fill lacks order")?;
                    if f.cut <= *sent
                        || order.cut <= *sent
                        || r.listing.as_ref() != Some(&f.listing)
                        || r.asset != *asset
                        || r.order_intent != Some(f.intent)
                        || f.intent != order.intent
                        || f.side != order.side
                        || order.listing != f.listing
                        || self.posting_order(k) != Some(&f.order_id)
                        || order.qty != *qty
                        || order.limit != *limit
                        || !f.qty.is_positive()
                        || !fill_inside_limit(f, limit)
                    {
                        return Err("fill outside original allocation".into());
                    }
                    filled.entry(k).or_default().push(f.qty.clone());
                    positions
                        .entry((
                            ledger.origin.clone(),
                            ledger.account.clone(),
                            scoped_key(f.listing.id()),
                        ))
                        .or_default()
                        .insert(f.trade_id.clone());
                } else if key.as_ref().and_then(|k| self.capital_release(k)).is_none() {
                    if prior_delivery.contains(f.order_id.as_str()) {
                        continue;
                    }
                    if f.cut >= word.started_cut && !historical.contains(&f.trade_id) {
                        return Err("untracked execution since word start".into());
                    }
                    prior.insert(scoped_key(f.listing.id()));
                }
            }
            if !prior.is_empty() {
                let groups = ledger.claim_cash()?;
                for listing in prior {
                    let group = groups.get(&listing).ok_or("missing prior claim")?;
                    if !group.without_principal.is_empty()
                        || !group.without_matching_commission.is_empty()
                        || !ledger.discharged_units(group)
                    {
                        return Err("prior execution lacks complete disposition".into());
                    }
                }
            }
            for (key, fills) in filled {
                if !conservation_admits(&remaining_commitment(
                    &self.recoveries.limits[key].0,
                    &sum_postings(&fills),
                )) {
                    return Err("fills exceed submitted quantity".into());
                }
            }
            if let Some(q) = &ledger.attested_hold {
                let gross = self
                    .open_reserves
                    .values()
                    .filter(|r| {
                        r.origin == ledger.origin
                            && r.account == ledger.account
                            && r.asset == *asset
                    })
                    .map(|r| r.original_debit.clone())
                    .collect::<Vec<_>>();
                if q.is_negative()
                    || !conservation_admits(&remaining_commitment(&sum_postings(&gross), q))
                {
                    return Err("untracked native hold".into());
                }
            }
        }
        for ((o, a), inventory) in self.all_account_positions() {
            for (l, p) in &inventory.positions {
                if let Some(trades) = positions.remove(&(o.clone(), a.clone(), l.clone())) {
                    let ledger = self
                        .account(o, a, asset)
                        .ok_or("missing position funding pool")?;
                    if !position_partition(ledger, inventory, l, &trades, &BTreeSet::new()) {
                        return Err("position is not the partition of reserved fills".into());
                    }
                } else if p.attestation.as_ref().is_some_and(|mark| {
                    !mark.qty.is_zero() && mark.asset.as_ref().is_none_or(|unit| unit == asset)
                }) || !sum_postings(&p.postings.values().cloned().collect::<Vec<_>>())
                    .is_zero()
                {
                    return Err("holding lacks original allocation".into());
                }
            }
        }
        if !positions.is_empty() {
            return Err("reserved execution lacks inventory".into());
        }
        let incurred = match self.realized_losses.get(&scoped_key(asset.id())) {
            Some(q) => q.clone(),
            None => Q::zero(),
        };
        let gross = check_cumulative_loss_admission(
            &word.bound_loss,
            &sum_postings(&draws),
            &Q::zero(),
            &Q::zero(),
            &incurred,
            additional_debit,
        );
        let risk = self
            .check_loss_room(origin, asset, additional_loss)
            .ok_or("no loss authority")?;
        match (gross, risk) {
            (LossRoom::Within { remaining: g }, LossRoom::Within { remaining: r }) => Ok(g.min(&r)),
            (LossRoom::Exceeded { .. } | LossRoom::Invalid { .. }, _) => {
                Err("shared principal bound breached".into())
            }
            (LossRoom::Within { .. }, LossRoom::Exceeded { .. } | LossRoom::Invalid { .. }) => {
                Err("shared loss bound breached".into())
            }
        }
    }

    /// A replayed rejection may not clear a previously uncertain or confirmed
    /// write. Positive knowledge after a refusal restores the original reserve.
    pub(super) fn remember_dispatch(&mut self, key: &ReserveKey, outcome: DispatchOutcome) {
        if !matches!(
            outcome,
            DispatchOutcome::Accepted | DispatchOutcome::WireUncertain
        ) {
            return;
        }
        let Some((_, r)) = self.recoveries.submitted.get_mut(key) else {
            return;
        };
        r.dispatch_status = Some(outcome);
        if !self.open_reserves.contains_key(key)
            && !self.committed_filled_loss.contains_key(key)
            && !self.released_zero_fill_reserves.contains_key(key)
            && !self.recoveries.active.contains_key(key)
        {
            self.recoveries.contradicted.insert(key.clone());
            self.open_reserves.insert(key.clone(), r.clone());
        }
    }
    /// Only the decoded body of this exact WAL event can provide the limit.
    pub fn record_order_limit(
        &mut self,
        key: ReserveKey,
        cut: u64,
        qty: Q,
        price: Q,
    ) -> Result<(), &'static str> {
        if !qty.is_positive()
            || self
                .recoveries
                .submitted
                .get(&key)
                .is_none_or(|(at, r)| *at != cut || r.body_sha256.is_none())
            || self.recoveries.limits.contains_key(&key)
        {
            return Err("duplicate or unbound native order limit");
        }
        self.recoveries.limits.insert(key, (qty, price));
        Ok(())
    }

    /// An engine cancellation is not a lifetime fill report. Even after
    /// matching all trades, the final cumulative and the canceled remainder
    /// must partition the order. Amendments need their own quantity lineage.
    pub(super) fn final_quantity(&self, ledger: &AccountLedger, order: &OrderRecord) -> bool {
        let Some(Cumulative::Agrees { filled, .. }) =
            ledger.check_order_cumulative(&order.order_id)
        else {
            return false;
        };
        if filled.is_negative()
            || !conservation_admits(&remaining_commitment(&order.qty, &filled))
            || order
                .stated_filled_lower_bound
                .as_ref()
                .is_none_or(|(q, _)| q != &filled)
        {
            return false;
        }
        let Some(records) = ledger.order_cancellations.get(&order.order_id) else {
            return true;
        };
        let Some(first) = records.first() else {
            return false;
        };
        records.iter().all(|r| {
            r.effective_at == first.effective_at && r.canceled_quantity == first.canceled_quantity
        }) && matches!(
            cumulative(
                &Opt::Some {
                    value: order.qty.clone()
                },
                true,
                &[filled, first.canceled_quantity.clone()]
            ),
            Cumulative::Agrees { .. }
        )
    }

    fn matches_limit(&self, key: &ReserveKey, ledger: &AccountLedger, id: &str) -> bool {
        let Some(order) = ledger.orders.get(id) else {
            return false;
        };
        let Some((qty, price)) = self.recoveries.limits.get(key) else {
            return false;
        };
        let Some((_, r)) = self.recoveries.submitted.get(key) else {
            return false;
        };
        if order.client_order_id != key.2
            || !self.final_quantity(ledger, order)
            || ledger.order_cancellations.get(id).is_some_and(|rs| {
                rs.iter().any(|r| {
                    !self.has_retained_source(&r.source)
                        || r.client_order_id.as_ref().is_some_and(|c| c != &key.2)
                })
            })
            || order.qty != *qty
            || order.limit != *price
            || r.listing.as_ref() != Some(&order.listing)
            || r.order_intent != Some(order.intent)
        {
            return false;
        }
        ledger.fills.values().filter(|f| f.order_id == id).all(|f| {
            f.side == order.side
                && f.intent == order.intent
                && f.listing == order.listing
                && f.qty.is_positive()
                && fill_inside_limit(f, price)
        })
    }
    /// Sequence of the durable intent itself, not the observation cut of
    /// any liquidity it referenced. Retained through release and restart.
    pub fn submission_cut(&self, key: &ReserveKey) -> Option<u64> {
        self.recoveries.submitted.get(key).map(|(at, _)| *at)
    }
    pub fn entry_intent(&self, key: &ReserveKey) -> Option<(u64, &Reserve)> {
        self.recoveries.submitted.get(key).map(|(seq, r)| (*seq, r))
    }
    /// A native acknowledgement names a ticket, not an execution. Bind
    /// each id in both directions once, even across terminal releases.
    pub fn bind_entry(
        &mut self,
        key: ReserveKey,
        id: &str,
        request: SourceVersion,
        reply: SourceVersion,
        cut: u64,
    ) -> Result<(), &'static str> {
        let native = (key.0.clone(), key.1.clone(), id.to_owned());
        let (_, intent) = self.entry_intent(&key).ok_or("entry without submission")?;
        if let Some((existing, sources)) = self.recoveries.entries.get(&native) {
            if existing == &key && sources[0] == request && sources[1].digest == reply.digest {
                return Ok(());
            }
        }
        if id.is_empty()
            || intent.dispatch_status != Some(DispatchOutcome::Accepted)
            || intent.body_sha256.as_ref() != Some(&request.digest)
            || self.recoveries.entries.contains_key(&native)
            || self
                .order_id_to_client
                .get(&native)
                .is_some_and(|c| c != &key.2)
            || self
                .order_id_to_client
                .iter()
                .any(|((o, a, n), c)| o == &key.0 && a == &key.1 && c == &key.2 && n != id)
        {
            self.recoveries.contradicted.insert(key.clone());
            if let Some((old, _)) = self.recoveries.entries.get(&native) {
                self.recoveries.contradicted.insert(old.clone());
            }
            self.refresh_recovery(&key.0, &key.1, cut);
            return Err("conflicting native order association");
        }
        self.order_id_to_client
            .insert(native.clone(), key.2.clone());
        self.recoveries
            .entries
            .insert(native, (key, [request, reply]));
        Ok(())
    }
    pub(crate) fn api_entry(
        &self,
        origin: &str,
        account: &str,
        fee: &crate::source::OrderFeeInputs,
    ) -> Result<Option<&[SourceVersion; 2]>, RejectReason> {
        let native = (origin.to_owned(), account.to_owned(), fee.order_id.clone());
        let Some((key, sources)) = self.recoveries.entries.get(&native) else {
            return Ok(None);
        };
        let (_, r) = self
            .entry_intent(key)
            .ok_or(RejectReason::AccountConflict)?;
        let (qty, limit) = self
            .recoveries
            .limits
            .get(key)
            .ok_or(RejectReason::AccountConflict)?;
        let fill = self
            .account(origin, account, &r.asset)
            .and_then(|l| l.fills.get(&fee.record_id))
            .ok_or(RejectReason::AccountConflict)?;
        if self.recoveries.contradicted.contains(key)
            || r.listing.as_ref() != Some(&fee.listing)
            || r.order_intent != Some(fill.intent)
            || self.order_id_to_client.get(&native) != Some(&key.2)
            || r.dispatch_status != Some(DispatchOutcome::Accepted)
            || sources
                .iter()
                .any(|s| self.retained_account_evidence(s).is_none())
            || fee
                .cumulative_quantity
                .as_ref()
                .is_none_or(|c| c.sub(qty).is_positive())
            || match fill.side {
                Side::Buy => fee.yes_price.sub(limit).is_positive(),
                Side::Sell => limit.sub(&fee.yes_price).is_positive(),
            }
        {
            return Err(RejectReason::AccountConflict);
        }
        Ok(Some(sources))
    }
    pub fn last_capital_change(&self) -> Option<u64> {
        self.recoveries.last_change
    }
    pub fn capital_releases(&self) -> &[CapitalRelease] {
        &self.recoveries.history
    }
    pub fn capital_release(&self, key: &ReserveKey) -> Option<&CapitalRelease> {
        self.recoveries
            .active
            .get(key)
            .map(|i| &self.recoveries.history[*i])
    }
    pub(super) fn track_submission(&mut self, key: &ReserveKey, at: u64) {
        if let Some(reserve) = self.open_reserves.get(key) {
            self.recoveries
                .submitted
                .entry(key.clone())
                .or_insert((at, reserve.clone()));
        }
    }
    pub(super) fn has_submissions(&self, origin: &str, account: &str) -> bool {
        self.recoveries
            .submitted
            .range((origin.to_owned(), account.to_owned(), String::new())..)
            .next()
            .is_some_and(|((o, a, _), _)| o == origin && a == account)
    }
    /// A cash-only closure can be stated independently by the keeper. Native
    /// order identity is resolved in its own namespace, never by comparing the
    /// literal spelling of the client tag with an exchange order number.
    pub(super) fn posting_order<'a>(&'a self, key: &'a ReserveKey) -> Option<&'a str> {
        let mut ids = self
            .order_id_to_client
            .iter()
            .filter_map(|((o, a, id), cid)| {
                (o == &key.0 && a == &key.1 && cid == &key.2).then_some(id.as_str())
            });
        let id = ids.next();
        if ids.next().is_some() {
            return None;
        }
        if id.is_none() && self.order_id_to_client.contains_key(key) {
            return None;
        }
        // A direct client-scoped instruction has no separate venue namespace.
        id.or_else(|| {
            self.open_reserves
                .get(key)
                .filter(|r| r.listing.is_none())
                .map(|_| key.2.as_str())
        })
    }

    fn closed_group(
        &self,
        ledger: &AccountLedger,
        listing: &Key,
        cash: ClaimCash,
        cut: u64,
        order_ids: &BTreeSet<String>,
    ) -> Option<CapitalRelease> {
        if !cash.without_principal.is_empty() || !cash.without_matching_commission.is_empty() {
            return None;
        }
        let origin = &ledger.origin;
        let account = &ledger.account;
        let coverage = self.keeper_coverage(origin, account, &ledger.asset);
        let available = coverage.available?;
        let total = coverage.total?;
        if coverage.hold != ledger.hold_cut
            || available > cut
            || total > cut
            || !ledger.attestation_sources.contains_key(&available)
            || ledger.attested_available.as_ref()?.is_negative()
            || ledger.attested_available != ledger.attested_total_cash
            || ledger.hold_cut.is_some_and(|at| {
                at != available || ledger.attested_hold.as_ref().is_none_or(|v| !v.is_zero())
            })
        {
            return None;
        }
        let positions = self.account_positions(origin, account)?;
        let inventory = coverage.inventory?;
        if inventory != positions.inventory_cut? {
            return None;
        }
        let mut latest = 0;
        let mut clients = BTreeSet::new();
        let mut reserves = Vec::new();
        for order_id in order_ids {
            let order = ledger.orders.get(order_id)?;
            let key = (
                origin.clone(),
                account.clone(),
                order.client_order_id.clone(),
            );
            let (sent, reserve) = self.recoveries.submitted.get(&key)?;
            if self.recoveries.active.contains_key(&key)
                || self.recoveries.contradicted.contains(&key)
                || !clients.insert(key.clone())
                || !(self.open_reserves.contains_key(&key)
                    || self.committed_filled_loss.contains_key(&key))
                || reserve.asset != ledger.asset
                || reserve.listing.as_ref()? != &order.listing
                || reserve.order_intent.is_some_and(|i| i != order.intent)
                || !self.matches_limit(&key, ledger, order_id)
                || order.cut <= *sent
                || self.posting_order(&key)? != order_id
                || self
                    .order_posting_closures
                    .get(&key)
                    .is_some_and(|c| !c.remaining_debit.is_zero())
            {
                return None;
            }
            if ledger.fills.values().any(|f| {
                &f.order_id == order_id
                    && (f.cut <= *sent || f.intent != order.intent || f.listing != order.listing)
            }) {
                return None;
            }
            let mut signed = Vec::new();
            if let Some(ids) = cash.orders.get(order_id) {
                for id in ids {
                    signed.push(cash.postings.get(id)?.clone());
                }
            } else if !order.filled.as_ref()?.is_zero()
                || ledger
                    .posting_terms
                    .values()
                    .any(|p| p.order_id.as_ref() == Some(order_id))
                || ledger
                    .order_fee_inputs
                    .values()
                    .any(|p| &p.order_id == order_id)
                || ledger
                    .execution_postings
                    .values()
                    .any(|(o, _)| o == order_id)
            {
                return None;
            }
            if !conservation_admits(&releasable_after_reconciliation(
                &reserve.original_debit,
                &sum_postings(&signed).neg(),
                &Q::zero(),
                true,
                true,
            )) {
                return None;
            }
            latest = latest.max(order.cut);
            reserves.push((key, reserve.clone()));
        }
        if !cash.trades.is_empty() {
            // Require a complete disposition of both rights. Closing sales
            // can extinguish the entire position without a settlement row;
            // equal purchases of complementary claims cannot.
            if !ledger.discharged_units(&cash) {
                return None;
            }
            if !position_partition(ledger, positions, listing, &cash.trades, &cash.discharges) {
                return None;
            }
            for id in cash.postings.keys() {
                latest = latest.max(ledger.postings.get(id)?.cut);
            }
            for id in &cash.trades {
                latest = latest.max(ledger.fills.get(id)?.cut);
            }
        }
        if inventory < latest || available < latest || available > cut || inventory > cut {
            return None;
        }
        let reserved = sum_postings(
            &reserves
                .iter()
                .map(|(_, r)| r.worst_loss.clone())
                .collect::<Vec<_>>(),
        );
        if !conservation_admits(&remaining_commitment(&reserved, &cash.shortfall())) {
            return None;
        }
        Some(CapitalRelease {
            at: cut,
            available,
            inventory,
            clients,
            cash,
            retracted_at: None,
            pool: (
                origin.clone(),
                account.clone(),
                scoped_key(ledger.asset.id()),
            ),
            listing: listing.clone(),
            reserves,
        })
    }

    // Replace only matching provisional charges. The profit of another claim
    // is never available to pay a loss, including after a correction or restart.
    fn charge_cycle(&mut self, receipt: &CapitalRelease, revoke: bool) {
        let charges = receipt
            .cash
            .postings
            .keys()
            .filter_map(|id| {
                self.recoveries
                    .charges
                    .get(&(receipt.pool.clone(), id.clone()))
                    .cloned()
            })
            .collect::<Vec<_>>();
        let provisional = sum_postings(&charges);
        let final_loss = receipt.cash.shortfall();
        let (from, to) = if revoke {
            (final_loss, provisional)
        } else {
            (provisional, final_loss)
        };
        let a = receipt.pool.2.clone();
        let current = match self.realized_losses.get(&a) {
            Some(loss) => loss.clone(),
            None => Q::zero(),
        };
        self.realized_losses
            .insert(a, sum_postings(&[current, from.neg(), to]));
    }

    pub(super) fn refresh_recovery(&mut self, origin: &str, account: &str, cut: u64) {
        if !self.has_submissions(origin, account) {
            return;
        }
        let mut new = Vec::new();
        let mut revoked = BTreeSet::new();

        for (pool, ledger) in self
            .accounts
            .iter()
            .filter(|((o, a, _), _)| o == origin && a == account)
        {
            let groups = ledger.claim_cash();
            for (i, r) in self
                .recoveries
                .history
                .iter()
                .enumerate()
                .filter(|(_, r)| &r.pool == pool && r.retracted_at.is_none())
            {
                if !ledger.conflicts.is_empty()
                    || r.clients
                        .iter()
                        .any(|key| self.recoveries.contradicted.contains(key))
                    || (!r.cash.trades.is_empty()
                        && (!ledger.discharged_units(&r.cash)
                            || !matches!(&groups, Ok(g) if g.get(&r.listing)==Some(&r.cash))
                            || self
                                .account_positions(origin, account)
                                .is_none_or(|inventory| {
                                    !position_partition(
                                        ledger,
                                        inventory,
                                        &r.listing,
                                        &r.cash.trades,
                                        &r.cash.discharges,
                                    )
                                })))
                    || r.clients.iter().any(|k| {
                        self.posting_order(k).is_none_or(|o| {
                            !self.matches_limit(k, ledger, o)
                                || self
                                    .order_posting_closures
                                    .get(k)
                                    .is_some_and(|c| !c.remaining_debit.is_zero())
                        })
                    })
                {
                    revoked.insert(i);
                }
            }
            if !conservation_admits(&self.check_pool_conservation(origin, account, &ledger.asset)) {
                continue;
            }
            for order in ledger
                .orders
                .values()
                .filter(|o| o.terminal && o.filled.as_ref().is_some_and(Q::is_zero))
            {
                if let Some(r) = self.closed_group(
                    ledger,
                    &scoped_key(order.listing.id()),
                    ClaimCash::default(),
                    cut,
                    &BTreeSet::from([order.order_id.clone()]),
                ) {
                    new.push(r);
                }
            }
            if let Ok(groups) = groups {
                for (listing, cash) in groups {
                    let ids = cash.orders.keys().cloned().collect();
                    if let Some(r) = self.closed_group(ledger, &listing, cash, cut, &ids) {
                        new.push(r);
                    }
                }
            }
        }
        if !new.is_empty() || !revoked.is_empty() {
            self.recoveries.last_change = Some(cut);
        }
        for i in revoked {
            self.recoveries.history[i].retracted_at = Some(cut);
            let r = self.recoveries.history[i].clone();
            self.charge_cycle(&r, true);
            for (key, mut reserve) in r.reserves {
                self.recoveries.active.remove(&key);
                // The original order was terminal. Reopening the claim is
                // never a return to pre-send, even if the ACK was lost.
                reserve.terminal_filled_cut = Some(r.at);
                if let Some((_, submission)) = self.recoveries.submitted.get(&key) {
                    reserve.dispatch_status = submission.dispatch_status;
                }
                self.open_reserves.insert(key, reserve);
            }
        }
        for r in new {
            self.charge_cycle(&r, false);
            for key in &r.clients {
                self.open_reserves.remove(key);
                self.committed_filled_loss.remove(key);
                self.recoveries
                    .active
                    .insert(key.clone(), self.recoveries.history.len());
            }
            self.recoveries.history.push(r);
        }
    }
}
