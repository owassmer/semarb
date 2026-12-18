//! Cash follows the keeper's unit of settlement. A posting is an application
//! to one execution or to the entire claim, never to every order that touched it.
use super::*;
use exact::conservation::{closed_shortfall, remaining_commitment};

/// One completed solicitation gives one observation for every offered side.
pub struct QuoteContact<'a> {
    pub origin: &'a str,
    pub exercises: &'a [QuoteExercise],
    pub fill: Option<(Side, &'a Q)>,
}

/// One maker exercise permitted by an authenticated quote. Quantity is
/// an upper bound because the requester can pay fees inside a spend cap.
#[derive(Clone, PartialEq, Eq)]
pub struct QuoteExercise {
    pub bid: Q,
    pub side: Side,
    pub quantity: Q,
    pub limit: Q,
    pub lot: exact::num::PosQ,
}

crate::encoding::record!(QuoteExercise { bid, side, quantity, limit, lot });

/// An open order of the desk's as it rests on a book ([`View::resting_orders`]).
#[derive(Clone, PartialEq, Eq)]
pub struct Resting {
    pub key: ReserveKey,
    pub listing: Agreement,
    /// The side of the listing's book it rests on: a buy in its bids, a sell in its asks.
    pub side: Side,
    pub price: Q,
    /// What the venue has not filled of it.
    pub quantity: Q,
}

/// Canonical reserve client key for a held venue order: its stated `client_order_id` when
/// non-empty, or `held:<order_id>` for manual/external orders whose venue record carries no
/// client tag.
pub fn held_order_client_key(order_id: &str, client_order_id: &str) -> String {
    if !client_order_id.is_empty() {
        client_order_id.to_owned()
    } else {
        format!("held:{order_id}")
    }
}

/// The venue's statement of one open order that custody holds (`AccountFact::HeldOrder`).
pub(super) struct Held<'a> {
    pub order_id: &'a str,
    pub asset: &'a Asset,
    pub order_intent: OrderIntent,
    pub listing: &'a Agreement,
    pub qty: &'a Q,
    pub adopted_filled: &'a Q,
    pub limit: &'a Q,
    pub worst_debit: &'a Q,
    pub worst_loss: &'a Q,
}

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
    /// A later round trip may append rows to this listing, but may not
    /// rewrite a settled order or reuse any of its cash or unit identities.
    fn includes(&self, closed: &Self) -> bool {
        closed.orders.iter().all(|(id, rows)| self.orders.get(id) == Some(rows))
            && closed.trades.is_subset(&self.trades)
            && closed.trades.is_disjoint(&self.without_principal)
            && closed.trades.is_disjoint(&self.without_matching_commission)
            && closed.discharges.is_subset(&self.discharges)
            && closed.postings.iter().all(|(id, amount)| self.postings.get(id) == Some(amount))
    }

    fn exclude(&mut self, closed: &Self) -> bool {
        if !self.includes(closed) {
            return false;
        }
        for id in closed.orders.keys() { self.orders.remove(id); }
        for id in &closed.trades { self.trades.remove(id); }
        for id in &closed.discharges { self.discharges.remove(id); }
        for id in closed.postings.keys() { self.postings.remove(id); }
        true
    }

    pub fn net(&self) -> Q {
        sum_postings(&self.postings.values().cloned().collect::<Vec<_>>())
    }
    pub fn shortfall(&self) -> Q {
        closed_shortfall(&self.postings.values().cloned().collect::<Vec<_>>())
    }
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

impl CapitalRelease {
    pub fn pool(&self) -> &AccountKey {
        &self.pool
    }

    pub fn listing(&self) -> &Key {
        &self.listing
    }
}

enum Disposition<'a> {
    Orders(&'a BTreeSet<String>, &'a ClaimCash),
    DeletedTicket(&'a ReserveKey),
}

// A debit can be discharged while execution is still ahead of the
// position journal. Both live and committed orders constrain a close.
// None names a missing submission, which blocks the entire account.
type CloseIndex = BTreeMap<(String, String, Option<Key>), BTreeSet<ReserveKey>>;

fn index_close(index: &mut CloseIndex, key: &ReserveKey, submitted: Option<&(u64, Reserve)>, active: bool) {
    let listing = match submitted {
        Some((_, reserve)) => {
            let Some(listing) = &reserve.listing else { return };
            Some(scoped_key(listing.id()))
        }
        None => None,
    };
    let target = (key.0.clone(), key.1.clone(), listing);
    if active {
        index.entry(target).or_default().insert(key.clone());
    } else if let Some(clients) = index.get_mut(&target) {
        clients.remove(key);
        if clients.is_empty() {
            index.remove(&target);
        }
    }
}

impl Recoveries {
    pub(super) fn close_changed(&mut self, key: &ReserveKey, active: bool) {
        if let Some(index) = self.closes.get_mut() {
            index_close(index, key, self.submitted.get(key), active);
        }
    }
}

#[derive(Default, Clone)]
pub(super) struct Recoveries {
    // An index by client, not a copy of the payment per client.
    active: BTreeMap<ReserveKey, usize>,
    last_change: Option<u64>,
    history: Vec<CapitalRelease>,
    // Derived from the two recorded cuts. The last change of each row
    // indexes the exact correction interval consumed by decision reports.
    changed: std::sync::OnceLock<BTreeSet<(u64, usize)>>,
    closes: std::sync::OnceLock<CloseIndex>,
    submitted: BTreeMap<ReserveKey, (u64, Reserve)>,
    entries: BTreeMap<ReserveKey, (ReserveKey, [SourceVersion; 2])>,
    deleted_tickets: BTreeMap<ReserveKey, u64>,
    disputed_tickets: BTreeSet<ReserveKey>,
    quote_entries: BTreeMap<ReserveKey, (ReserveKey, [SourceVersion; 2])>,
    exercises: BTreeMap<ReserveKey, Vec<QuoteExercise>>,
    limits: BTreeMap<ReserveKey, (Q, Q)>,
    // Once-only identity and sticky transport evidence survive disposition.
    contradicted: BTreeSet<ReserveKey>,
    // Orders custody holds as the venue states them, which no submission on the tape names. They
    // are released by the same closure as a submission, and none is the desk's own.
    held: BTreeSet<ReserveKey>,
    // Quantity already filled on a held order at the moment custody adopted its remaining open
    // commitment (`worst_debit` covers only `qty - held_filled`).
    held_filled: BTreeMap<ReserveKey, Q>,
    // Identity of each loss already accrued from a negative fee/carry posting.
}

/// A settlement can discharge several clients, but a position posting can
/// witness only one execution. Signed net zero alone cannot discharge two
/// complementary prepaid claims.
fn position_partition(
    ledger: &AccountLedger,
    inventory: &AccountPositions,
    listing: &Key,
    cash: &ClaimCash,
    historical: bool,
) -> bool {
    let Some(position) = inventory.positions.get(listing) else {
        return false;
    };
    if !inventory.conflicts.is_empty() {
        return false;
    }
    let mut seen = BTreeSet::new();
    let mut retired = BTreeSet::new();
    let mut amounts = Vec::new();
    for (id, delta) in &position.postings {
        let Some(p) = inventory.posting_inputs.get(id) else {
            return false;
        };
        if p.posting_id != *id || p.listing != position.listing {
            return false;
        }
        if historical {
            let belongs = match &p.order_id {
                Some(_) => cash.trades.contains(&p.record_id),
                None => cash.discharges.contains(&p.record_id),
            };
            if !belongs {
                continue;
            }
        }
        amounts.push(delta.clone());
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
    if seen != cash.trades || retired != cash.discharges {
        return false;
    }
    let total = sum_postings(&amounts);
    if historical {
        return total.is_zero();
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
    /// Every fill the keeper reports on an order this desk still holds a reserve for conforms
    /// to that order's write-ahead intent: its listing, asset, side and intent, the submitted
    /// quantity and limit, a price inside the limit, and no more in total than was submitted.
    /// A fill on any other order in the account is not this desk's instruction and is not
    /// judged here: it reaches the pool's cash through the venue's own balance.
    ///
    /// This is the statement for every account. An order is held to its own account's
    /// ([`View::check_account_fills`]): what one account's keeper reports says nothing of
    /// another's.
    /// The desk sent this venue order: its client order id is one the desk recorded submitting
    /// on this account.
    pub fn desk_submitted(&self, ledger: &AccountLedger, order_id: &str) -> bool {
        ledger.orders.get(order_id).is_some_and(|order| {
            let key = (
                ledger.origin.clone(),
                ledger.account.clone(),
                order.client_order_id.clone(),
            );
            self.recoveries.submitted.contains_key(&key) && !self.recoveries.held.contains(&key)
        })
    }

    /// Every open order of the desk's, entered or held, that rests on a book: where, and how much
    /// of it the venue has not filled. Both desk-entered orders (from their write-ahead record)
    /// and held orders (from the venue's open-order state) state their side and limit on the
    /// listing's own book (`OrderIntent::yes_side()` and YES/listing price).
    pub fn resting_orders(&self) -> Vec<Resting> {
        let mut resting = Vec::new();
        for (key, reserve) in &self.open_reserves {
            let Some(listing) = reserve.listing.as_ref() else {
                continue;
            };
            let stated = self.posting_order(key).and_then(|order_id| {
                self.account(&key.0, &key.1, &reserve.asset)?
                    .orders
                    .get(order_id)
            });
            if stated.is_some_and(|order| order.terminal) {
                continue;
            }
            let (side, price, quantity) = if self.recoveries.held.contains(key) {
                match stated {
                    Some(order) => (order.side, order.limit.clone(), order.qty.clone()),
                    None => continue,
                }
            } else {
                let (Some(intent), Some((quantity, limit))) =
                    (reserve.order_intent, self.recoveries.limits.get(key))
                else {
                    continue;
                };
                (intent.yes_side(), limit.clone(), quantity.clone())
            };
            let remaining = match stated.and_then(|order| order.filled.as_ref()) {
                Some(filled) => quantity.sub(filled),
                None => quantity,
            };
            if remaining.is_positive() {
                resting.push(Resting {
                    key: key.clone(),
                    listing: listing.clone(),
                    side,
                    price,
                    quantity: remaining,
                });
            }
        }
        resting
    }

    pub(super) fn close_index(&self) -> &CloseIndex {
        self.recoveries.closes.get_or_init(|| {
            let mut index = CloseIndex::new();
            for client in self.open_reserves.keys().chain(self.committed_filled_loss.keys()) {
                index_close(&mut index, client, self.recoveries.submitted.get(client), true);
            }
            index
        })
    }

    /// Inventory available to a reduce-only instruction. A sell consumes
    /// positive inventory, a buy consumes negative inventory. Include every
    /// other instruction that can take that side of the same position, even
    /// one whose own terms allow crossing through zero.
    pub fn check_close_inventory(
        &self,
        origin: &str,
        account: &str,
        listing: &Agreement,
        side: Side,
        quantity: &Q,
        pending: impl Iterator<Item = Q>,
    ) -> Funded {
        let missing = Funded::Invalid { reason: FundingInvalid::BalanceMissing };
        let Some(positions) = self.account_positions(origin, account) else {
            return missing;
        };
        let Some(cut) = positions.inventory_cut else {
            return missing;
        };
        if !conservation_admits(&self.check_account_positions(origin, account)) {
            return missing;
        }
        let Some((_, (_, quantities))) = positions.snapshots.range(..=cut).next_back() else {
            return missing;
        };
        let key = scoped_key(listing.id());
        let signed = match quantities.get(&key) {
            Some(value) => value.clone(),
            None => Q::zero(),
        };
        let held = match side {
            Side::Sell => signed,
            Side::Buy => signed.neg(),
        };
        let mut reserved: Vec<_> = pending.map(|value| Opt::Some { value }).collect();
        let closes = self.close_index();
        let mut target = (origin.to_owned(), account.to_owned(), None);
        if closes.contains_key(&target) {
            return missing;
        }
        target.2 = Some(key);
        for client in closes.get(&target).into_iter().flatten() {
            let Some((_, order)) = self.recoveries.submitted.get(client) else {
                return missing;
            };
            if order.listing.as_ref() != Some(listing)
                || order.order_intent.is_some_and(|intent| intent.yes_side() != side)
            {
                continue;
            }
            let Some((total, _)) = self.recoveries.limits.get(client) else {
                return missing;
            };
            let value = match self.covered_remainder(client, order, positions, cut, total) {
                Some(remaining) => remaining,
                None => total.clone(),
            };
            reserved.push(Opt::Some { value });
        }
        funded(&Opt::Some { value: held }, &reserved, &Opt::Some { value: quantity.clone() })
    }

    /// The order stream may lead both the position journal and the next
    /// inventory. Only credit executions represented in all three. Until
    /// then the original quantity remains committed.
    fn covered_remainder(
        &self,
        client: &ReserveKey,
        reserve: &Reserve,
        positions: &AccountPositions,
        cut: u64,
        total: &Q,
    ) -> Option<Q> {
        let ledger = self.account(&client.0, &client.1, &reserve.asset)?;
        let id = self.posting_order(client)?;
        let order = ledger.orders.get(id)?;
        if order.cut > cut || !self.matches_limit(client, ledger, id) {
            return None;
        }
        let listing = scoped_key(order.listing.id());
        let position = positions.positions.get(&listing)?;
        for fill in ledger.order_fills(id) {
            if fill.cut > cut || !position.received.iter().any(|(posting, at)| {
                *at <= cut && positions.posting_inputs.get(posting).is_some_and(|fact| {
                    fact.order_id.as_deref() == Some(id)
                        && fact.record_id == fill.trade_id
                        && fact.kind == "execution_position"
                        && fact.listing == order.listing
                })
            }) {
                return None;
            }
        }
        if order.terminal {
            return Some(Q::zero());
        }
        match remaining_commitment(total, order.filled.as_ref()?) {
            Verdict::Established { checked } => Some(checked),
            Verdict::Rejected { .. } | Verdict::Refuted { .. } => None,
        }
    }

    /// The reserve under `key` is of an order custody holds because the venue states it open
    /// ([`Self::hold_order`]), not of one the desk submitted.
    pub fn held_order(&self, key: &ReserveKey) -> bool {
        self.recoveries.held.contains(key)
    }

    /// Hold an order the venue states open which no submission on the tape names: its reserve
    /// at the gate's bounds, its venue identity, and its stated quantity and limit for the
    /// closure that releases it. It is recorded as held, never as the desk's own.
    pub(super) fn hold_order(&mut self, key: ReserveKey, held: Held<'_>, cut: u64) {
        if key.2.is_empty()
            || held.worst_debit.is_negative()
            || held.worst_loss.is_negative()
            || held.adopted_filled.is_negative()
            || held.adopted_filled.sub(held.qty).is_positive()
            || self.recoveries.submitted.contains_key(&key)
            || self.open_reserves.contains_key(&key)
            || self.recoveries.active.contains_key(&key)
            || self.committed_filled_loss.contains_key(&key)
            || self.released_zero_fill_reserves.contains_key(&key)
        {
            return;
        }
        let expected_empty_key = held_order_client_key(held.order_id, "");
        let live = self.accounts.values().any(|ledger| {
            ledger.origin == key.0
                && ledger.account == key.1
                && ledger.orders.get(held.order_id).is_some_and(|order| {
                    !order.terminal
                        && (order.client_order_id == key.2
                            || (order.client_order_id.is_empty() && key.2 == expected_empty_key))
                })
        });
        if !live {
            return;
        }
        let reserve = Reserve {
            client_order_id: key.2.clone(),
            origin: key.0.clone(),
            account: key.1.clone(),
            asset: held.asset.clone(),
            worst_debit: held.worst_debit.clone(),
            original_debit: held.worst_debit.clone(),
            worst_loss: held.worst_loss.clone(),
            order_intent: Some(held.order_intent),
            listing: Some(held.listing.clone()),
            body_sha256: None,
            body_bytes: 0,
            governing_term_sources: Vec::new(),
            dispatch_status: Some(DispatchOutcome::Accepted),
            terminal_filled_cut: None,
        };
        self.bindings.resting_changed(&key);
        self.order_id_to_client.bind(
            (key.0.clone(), key.1.clone(), held.order_id.to_owned()), key.2.clone(),
        );
        self.recoveries
            .limits
            .insert(key.clone(), (held.qty.clone(), held.limit.clone()));
        self.recoveries
            .held_filled
            .insert(key.clone(), held.adopted_filled.clone());
        self.recoveries.submitted.insert(key.clone(), (cut, reserve.clone()));
        self.recoveries.held.insert(key.clone());
        self.put_reserve(key, reserve);
    }

    pub fn check_own_fills(&self) -> Result<(), String> {
        let mut accounts = BTreeSet::new();
        for key in &self.recoveries.contradicted {
            accounts.insert((key.0.as_str(), key.1.as_str()));
        }
        for ledger in self.accounts.values() {
            accounts.insert((ledger.origin.as_str(), ledger.account.as_str()));
        }
        for (origin, account) in accounts {
            self.check_account_fills(origin, account)?;
        }
        Ok(())
    }

    /// [`View::check_own_fills`] for the orders and fills of one account.
    pub(super) fn verify_account_fills(&self, origin: &str, account: &str) -> Result<(), String> {
        let start = (origin.to_owned(), account.to_owned(), String::new());
        let local = |key: &ReserveKey| key.0 == origin && key.1 == account;
        if self.recoveries.contradicted.range(start.clone()..).next().is_some_and(local) {
            return Err("contradictory custody evidence".into());
        }
        // Every checked fill is incident to a live debit or a committed loss.
        // Resolve that frontier first. A collision cannot pick a convenient id.
        let open = self.open_reserves.range(start.clone()..)
            .map(|(key, _)| key).take_while(|key| local(key));
        let losses = self.committed_filled_loss.range(start..)
            .map(|(key, _)| key).take_while(|key| local(key));
        let first = (origin.to_owned(), account.to_owned(), Key::default());
        for (pool, ledger) in self.accounts.range(first..) {
            if pool.0 != origin || pool.1 != account {
                break;
            }
            for key in open.clone().chain(losses.clone()) {
                for id in self.order_id_to_client.ids(key) {
                    let Some(fills) = ledger.fills.prefix(id) else { continue };
                    let (sent, reserve) = self.recoveries.submitted.get(key)
                        .ok_or("fill lacks original WAL")?;
                    let (qty, limit) = self.recoveries.limits.get(key)
                        .ok_or("fill lacks submitted quantity")?;
                    let order = ledger.orders.get(id).ok_or("fill lacks order")?;
                    if (!self.held_order(key) && (fills.earliest <= *sent || order.cut <= *sent))
                        || reserve.listing.as_ref() != Some(&order.listing)
                        || reserve.asset != ledger.asset
                        || reserve.order_intent != Some(order.intent)
                        || self.posting_order(key) != Some(id)
                        || order.qty != *qty || order.limit != *limit || !fills.within(order)
                    {
                        return Err("fill outside its order".into());
                    }
                    if !conservation_admits(&remaining_commitment(qty, &fills.quantity)) {
                        return Err("fills exceed submitted quantity".into());
                    }
                }
            }
        }
        Ok(())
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
            let restored = r.clone();
            self.put_reserve(key.clone(), restored);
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
        self.funding_index.account_changed(&key.0, &key.1);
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
        self.bindings.resting_changed(&key);
        self.funding_index.order_coverage_changed();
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

    /// A count-only create receipt has no limit or direction of its own.
    /// Read them from the authenticated submission. The venue's average
    /// execution price is never the order's price limit.
    pub(super) fn acknowledged_terms(
        &self,
        key: &ReserveKey,
        asset: &Asset,
        qty: &Q,
    ) -> Option<(Agreement, OrderIntent, Q)> {
        let (_, submitted) = self.entry_intent(key)?;
        let (entered, limit) = self.recoveries.limits.get(key)?;
        if submitted.dispatch_status != Some(DispatchOutcome::Accepted)
            || &submitted.asset != asset
            || entered != qty
        {
            return None;
        }
        Some((submitted.listing.clone()?, submitted.order_intent?, limit.clone()))
    }

    /// The ticket and outstanding quantity must still be covered after a
    /// native update. A client id alone cannot bind an amended limit.
    pub(super) fn reserve_matches_ticket(&self, key: &ReserveKey, order: &OrderRecord) -> bool {
        self.recoveries.limits.get(key).is_some_and(|(qty, limit)| {
            &order.qty == qty && &order.limit == limit
        }) && self.posting_order(key) == Some(order.order_id.as_str())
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
        let quantity_agrees = if order.terminal {
            self.final_quantity(ledger, order)
        } else {
            matches!(ledger.check_order_cumulative(id),
                Some(Cumulative::OrderOpen { summed, .. })
                    if order.filled.as_ref() == Some(&summed)
                        && order.stated_filled_lower_bound.as_ref().is_some_and(|(q, _)| *q == summed)
                        && conservation_admits(&remaining_commitment(qty, &summed)))
        };
        if order.client_order_id != key.2
            || !quantity_agrees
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
        ledger.fills.prefix(id).is_none_or(|fills| fills.within(order))
    }
    /// Sequence of the durable intent itself, not the observation cut of
    /// any liquidity it referenced. Retained through release and restart.
    pub fn submission_cut(&self, key: &ReserveKey) -> Option<u64> {
        self.recoveries.submitted.get(key).map(|(at, _)| *at)
    }
    pub fn entry_intent(&self, key: &ReserveKey) -> Option<(u64, &Reserve)> {
        self.recoveries.submitted.get(key).map(|(seq, r)| (*seq, r))
    }
    pub fn record_submission_rights(
        &mut self,
        key: ReserveKey,
        reservation: crate::liquidity::RecordedLiquidityReservation,
        exercises: Vec<QuoteExercise>,
    ) -> Result<(), &'static str> {
        // Recording the reservation withdraws this owner's proof before any
        // rights or disputes change, including a submission with no depth uses.
        let quote = reservation.solicitation.is_some();
        self.record_liquidity_reservation(key.clone(), reservation)
            .map_err(|_| "conflicting durable liquidity reservation")?;
        if quote == exercises.is_empty() || self.recoveries.exercises.get(&key)
            .is_some_and(|prior| prior != &exercises)
        {
            self.recoveries.contradicted.insert(key);
            return Err("conflicting quotation exercise");
        }
        if quote { self.recoveries.exercises.insert(key, exercises); }
        Ok(())
    }

    /// Closed exercise opportunities, once per acknowledged ticket and
    /// offered side. An accepted ticket or a paired submission alone says
    /// nothing about how much actually filled.
    pub fn quote_contacts(&self) -> impl Iterator<Item = QuoteContact<'_>> {
        self.recoveries.quote_entries.iter().filter_map(|(ticket, (key, _))| {
            if self.recoveries.contradicted.contains(key) {
                return None;
            }
            let row = self.quotes.get(ticket)?;
            let fill = match row.action {
                RfqAction::QuoteDeleted => None,
                RfqAction::QuoteExecuted => {
                    let (_, submitted) = self.entry_intent(key)?;
                    let ledger = self.account(&key.0, &key.1, &submitted.asset)?;
                    let order = ledger.orders.get(row.details.order_id.as_ref()?)?;
                    if !order.terminal || !self.reserve_matches_ticket(key, order)
                        || !self.final_quantity(ledger, order)
                    {
                        return None;
                    }
                    Some((row.side?, order.filled.as_ref()?))
                }
                RfqAction::Created | RfqAction::Deleted | RfqAction::QuoteCreated
                | RfqAction::QuoteAccepted | RfqAction::QuoteConfirmed => return None,
            };
            Some(QuoteContact {
                origin: &key.0,
                exercises: self.recoveries.exercises.get(key)?,
                fill,
            })
        })
    }

    /// A participant ticket is distinct from an executed native order. Only
    /// the custodian's own response can authorize changes to that ticket.
    pub fn quote_client(&self, origin: &str, account: &str, rfq: &str, quote: &str) -> Option<&str> {
        let native = (origin.to_owned(), rfq.to_owned(), quote.to_owned());
        let (key, _) = self.recoveries.quote_entries.get(&native)?;
        let held = self.liquidity_reservations.get(key)?;
        (key.1 == account && held.solicitation.as_deref() == Some(rfq) && !self.recoveries.contradicted.contains(key))
            .then_some(key.2.as_str())
    }

    fn exercise_right<'a>(&'a self, key: &ReserveKey, row: &RfqRecord) -> Option<&'a QuoteExercise> {
        let side = row.side?;
        let (bid, offered) = match side {
            Side::Buy => (&row.details.yes_bid, &row.details.yes_qty),
            Side::Sell => (&row.details.no_bid, &row.details.no_qty),
        };
        let quantity = row.qty.as_ref()?;
        if !quantity.is_positive() || offered.as_ref().is_some_and(|cap| quantity.sub(cap).is_positive()) {
            return None;
        }
        self.recoveries.exercises.get(key)?.iter().find(|right| {
            right.side == side && Some(&right.bid) == bid.as_ref()
                && !quantity.sub(&right.quantity).is_positive()
                && matches!(exact::funding::least_fills(quantity, &right.lot), Opt::Some { .. })
        })
    }

    /// Recheck the exact maker right against the currently accepted native ticket.
    /// Its original reserve remains held through confirmation and execution.
    pub fn accepted_quote(
        &self, origin: &str, account: &str, rfq: &str, ticket: &str, at: &UtcInstant,
    ) -> Option<(&RfqRecord, &QuoteExercise)> {
        let client = self.quote_client(origin, account, rfq, ticket)?;
        let key = (origin.to_owned(), account.to_owned(), client.to_owned());
        let reserve = self.open_reserves.get(&key)?;
        let row = self.quote(origin, rfq, ticket)?;
        if row.action != RfqAction::QuoteAccepted || row.details.order_id.is_some()
            || reserve.dispatch_status != Some(DispatchOutcome::Accepted)
            || reserve.listing.as_ref() != Some(&row.listing) || reserve.order_intent.is_some()
            || [&row.details.confirmation_deadline, &row.details.execution_deadline]
                .into_iter().flatten().any(|end| at.ticks_ns().compare(end.ticks_ns()) != Cmp::Less)
        {
            return None;
        }
        Some((row, self.exercise_right(&key, row)?))
    }

    fn order_ledgers_for(&self, origin: &str, account: &str, id: &str) -> Vec<&AccountLedger> {
        let first = (origin.to_owned(), account.to_owned(), Key::default());
        self.accounts
            .range(first..)
            .take_while(|((o, a, _), _)| o == origin && a == account)
            .filter_map(|(_, ledger)| ledger.orders.contains_key(id).then_some(ledger))
            .collect()
    }

    fn preexisting_fill_conflicts(
        &self,
        key: &ReserveKey,
        submitted_cut: u64,
        intent: &Reserve,
        id: &str,
    ) -> bool {
        let first = (key.0.clone(), key.1.clone(), Key::default());
        self.accounts
            .range(first..)
            .take_while(|((o, a, _), _)| o == &key.0 && a == &key.1)
            .any(|(_, ledger)| {
                ledger.fills.prefix(id).is_some_and(|fills| {
                    ledger.asset != intent.asset || fills.earliest <= submitted_cut
                })
            })
    }

    fn validate_preexisting_order(
        &self,
        key: &ReserveKey,
        submitted_cut: u64,
        intent: &Reserve,
        id: &str,
        allowed_client: Option<&str>,
    ) -> bool {
        let Some((qty, limit)) = self.recoveries.limits.get(key) else {
            return false;
        };
        let ledgers = self.order_ledgers_for(&key.0, &key.1, id);
        if ledgers.len() != 1 {
            return false;
        }
        let ledger = ledgers[0];
        let Some(order) = ledger.orders.get(id) else {
            return false;
        };
        let count_only = allowed_client.is_none() && order.listing.id().code().is_empty();
        if ledger.asset != intent.asset
            || order.cut <= submitted_cut
            || !(order.client_order_id.is_empty()
                || allowed_client.is_some_and(|c| order.client_order_id == c))
            || order.qty != *qty
        {
            return false;
        }
        if count_only {
            if intent.listing.is_none() || intent.order_intent.is_none() {
                return false;
            }
        } else if intent.listing.as_ref() != Some(&order.listing)
            || intent.order_intent != Some(order.intent)
            || order.limit != *limit
        {
            return false;
        }
        if self.preexisting_fill_conflicts(key, submitted_cut, intent, id) {
            return false;
        }
        if let Some(fills) = ledger.fills.prefix(id) {
            let expected_order = if count_only {
                let mut filled_in = order.clone();
                if let (Some(listed), Some(direction)) = (&intent.listing, intent.order_intent) {
                    filled_in.listing = listed.clone();
                    filled_in.intent = direction;
                    filled_in.side = direction.yes_side();
                    filled_in.limit = limit.clone();
                }
                std::borrow::Cow::Owned(filled_in)
            } else {
                std::borrow::Cow::Borrowed(order)
            };
            if fills.earliest <= submitted_cut
                || !fills.within(&expected_order)
                || !conservation_admits(&remaining_commitment(qty, &fills.quantity))
            {
                return false;
            }
        }
        !ledger.order_cancellations.get(id).is_some_and(|records| {
            records.iter().any(|record| {
                record.client_order_id.as_deref().is_some_and(|c| {
                    c != key.2 && allowed_client.is_none_or(|held| c != held)
                })
            })
        })
    }

    fn can_promote_held_entry(
        &self,
        key: &ReserveKey,
        held_key: &ReserveKey,
        id: &str,
        submitted_cut: u64,
        intent: &Reserve,
    ) -> bool {
        if !self.recoveries.held.contains(held_key)
            || self.recoveries.contradicted.contains(held_key)
            || self.order_posting_closures.contains_key(held_key)
            || !self.order_id_to_client.ids(held_key).all(|existing| existing == id)
        {
            return false;
        }
        let Some((held_cut, held_reserve)) = self.recoveries.submitted.get(held_key) else {
            return false;
        };
        if *held_cut <= submitted_cut
            || held_reserve.listing != intent.listing
            || held_reserve.asset != intent.asset
            || held_reserve.order_intent != intent.order_intent
        {
            return false;
        }
        let Some((qty, limit)) = self.recoveries.limits.get(key) else {
            return false;
        };
        if self.recoveries.limits.get(held_key) != Some(&(qty.clone(), limit.clone())) {
            return false;
        }
        let Some(adopted_filled) = self.recoveries.held_filled.get(held_key) else {
            return false;
        };
        if adopted_filled.is_negative()
            || !conservation_admits(&remaining_commitment(qty, adopted_filled))
        {
            return false;
        }
        self.validate_preexisting_order(key, submitted_cut, intent, id, Some(&held_key.2))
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
        self.funding_index.account_changed(&key.0, &key.1);
        let (submitted_cut, intent) = {
            let (at, r) = self.entry_intent(&key).ok_or("entry without submission")?;
            (at, r.clone())
        };
        let solicitation = self
            .liquidity_reservations
            .get(&key)
            .and_then(|r| r.solicitation.as_ref());
        let quote = solicitation.is_some();
        let namespace = match solicitation {
            Some(rfq) => rfq,
            None => &key.1,
        };
        let native = (key.0.clone(), namespace.clone(), id.to_owned());
        let entries = if quote {
            &self.recoveries.quote_entries
        } else {
            &self.recoveries.entries
        };
        if let Some((existing, sources)) = entries.get(&native) {
            if existing == &key && sources[0] == request && sources[1].digest == reply.digest {
                return Ok(());
            }
        }
        let expected_held_client =
            (!quote && !id.is_empty()).then(|| held_order_client_key(id, ""));
        let existing_client = (!quote)
            .then(|| self.order_id_to_client.get(&native).cloned())
            .flatten();
        let promoting_held = match (&expected_held_client, &existing_client) {
            (Some(held_client), Some(current)) if current == held_client && current != &key.2 => {
                let held_key = (key.0.clone(), key.1.clone(), held_client.clone());
                self.can_promote_held_entry(&key, &held_key, id, submitted_cut, &intent)
            }
            _ => false,
        };
        let preexisting_unassigned = !quote
            && existing_client.is_none()
            && !id.is_empty()
            && !self.order_ledgers_for(&key.0, &key.1, id).is_empty();
        let collision = if quote {
            self.recoveries.disputed_tickets.contains(&native)
                || intent.order_intent.is_some()
                || entries.values().any(|(old, _)| *old == key)
        } else {
            let client_conflict =
                existing_client.as_ref().is_some_and(|c| c != &key.2) && !promoting_held;
            let unassigned_conflict = preexisting_unassigned
                && !self.validate_preexisting_order(&key, submitted_cut, &intent, id, None);
            let fill_conflict = existing_client.is_none()
                && !preexisting_unassigned
                && self.preexisting_fill_conflicts(&key, submitted_cut, &intent, id);
            client_conflict
                || unassigned_conflict
                || fill_conflict
                || self.order_id_to_client.ids(&key).any(|native| native != id)
        };
        if id.is_empty()
            || intent.dispatch_status != Some(DispatchOutcome::Accepted)
            || intent.body_sha256.as_ref() != Some(&request.digest)
            || entries.contains_key(&native)
            || collision
        {
            self.recoveries.contradicted.insert(key.clone());
            if let Some((old, _)) = entries.get(&native) {
                // An invitation's ticket namespace can span clearing groups.
                self.funding_index.account_changed(&old.0, &old.1);
                self.recoveries.contradicted.insert(old.clone());
            }
            self.refresh_recovery(&key.0, &key.1, cut);
            return Err("conflicting native order association");
        }
        if quote {
            self.recoveries
                .quote_entries
                .insert(native.clone(), (key, [request, reply]));
            self.apply_exercise(&native, cut);
            return Ok(());
        }
        self.bindings.resting_changed(&key);
        let mut terminal_cut: Option<u64> = None;
        if promoting_held {
            let held_client = expected_held_client
                .as_ref()
                .expect("promoting_held requires non-empty id")
                .clone();
            let held_key = (key.0.clone(), key.1.clone(), held_client);
            if let Some(held_res) = self.open_reserves.get(&held_key) {
                terminal_cut = held_res.terminal_filled_cut;
            }
            if let Some(idx) = self.recoveries.active.remove(&held_key) {
                let release_at = self.recoveries.history[idx].at;
                terminal_cut = terminal_cut.or(Some(release_at));
                if let Some(changes) = self.recoveries.changed.get_mut() {
                    changes.remove(&(release_at, idx));
                    changes.insert((cut, idx));
                }
                self.recoveries.history[idx].retracted_at = Some(cut);
                self.recoveries.last_change = Some(cut);
                let reserves = self.recoveries.history[idx].reserves.clone();
                for (other_key, mut other_reserve) in reserves {
                    if other_key != held_key {
                        self.recoveries.active.remove(&other_key);
                        self.reserve_notices.changed(&other_key);
                        other_reserve.terminal_filled_cut = Some(release_at);
                        if let Some((_, submission)) = self.recoveries.submitted.get(&other_key) {
                            other_reserve.dispatch_status = submission.dispatch_status;
                        }
                        self.put_reserve(other_key, other_reserve);
                    }
                }
            }
            // Clear reserves and committed losses BEFORE deleting recoveries.submitted so
            // close_changed(&held_key, false) clears the close index entry accurately.
            self.remove_reserve(&held_key);
            if self.committed_filled_loss.remove(&held_key).is_some() {
                self.recoveries.close_changed(&held_key, false);
            }
            self.released_zero_fill_reserves.remove(&held_key);
            self.recoveries.held.remove(&held_key);
            self.recoveries.held_filled.remove(&held_key);
            self.recoveries.limits.remove(&held_key);
            self.recoveries.submitted.remove(&held_key);
            self.bindings.resting_changed(&held_key);
            self.order_id_to_client
                .rebind(native.clone(), &held_key.2, key.2.clone());
        } else {
            self.order_id_to_client.bind(native.clone(), key.2.clone());
        }
        self.recoveries
            .entries
            .insert(native, (key.clone(), [request, reply]));
        if promoting_held || preexisting_unassigned {
            let pool = (key.0.clone(), key.1.clone(), scoped_key(intent.asset.id()));
            let mut order_terminal_cut = None;
            let mut backfilled_listing: Option<(Agreement, Agreement)> = None;
            let submitted_limit = self.recoveries.limits.get(&key).map(|(_, l)| l.clone());
            if let Some(ledger) = self.accounts.get_mut(&pool) {
                if let Some(order) = ledger.orders.get_mut(id) {
                    if order.client_order_id.is_empty()
                        || expected_held_client
                            .as_ref()
                            .is_some_and(|held_c| order.client_order_id == *held_c)
                    {
                        order.client_order_id = key.2.clone();
                    }
                    if preexisting_unassigned && order.listing.id().code().is_empty() {
                        if let (Some(listed), Some(direction), Some(limit)) = (
                            &intent.listing,
                            intent.order_intent,
                            submitted_limit.as_ref(),
                        ) {
                            let old_listing = order.listing.clone();
                            order.listing = listed.clone();
                            order.intent = direction;
                            order.side = direction.yes_side();
                            order.limit = limit.clone();
                            backfilled_listing = Some((old_listing, listed.clone()));
                        }
                    }
                    if order.terminal {
                        order_terminal_cut = Some(order.cut);
                    }
                }
                if let Some(records) = ledger.order_cancellations.get_mut(id) {
                    for record in records {
                        if expected_held_client.as_ref().is_some_and(|held_c| {
                            record.client_order_id.as_deref() == Some(held_c.as_str())
                        }) {
                            record.client_order_id = Some(key.2.clone());
                        }
                    }
                }
            }
            if let Some((old_listing, new_listing)) = backfilled_listing {
                self.adoption.add(&self.pinned, &key.0, &new_listing);
                self.adoption.remove(&key.0, &old_listing);
            }
            if let Some(t_cut) = terminal_cut.or(order_terminal_cut) {
                if let Some(res) = self.open_reserves.get_mut(&key) {
                    res.terminal_filled_cut.get_or_insert(t_cut);
                    self.reserve_notices.changed(&key);
                }
            }
            self.funding_index.order_coverage_changed();
            self.refresh_recovery(&key.0, &key.1, cut);
        } else {
            self.funding_index.order_coverage_changed();
        }
        Ok(())
    }

    pub(super) fn ticket_changed(&mut self, ticket: &ReserveKey) {
        if let Some((key, _)) = self.recoveries.quote_entries.get(ticket) {
            self.funding_index.account_changed(&key.0, &key.1);
        }
    }

    pub(super) fn dispute_ticket(&mut self, ticket: ReserveKey, cut: u64) {
        self.ticket_changed(&ticket);
        if let Some((key, _)) = self.recoveries.quote_entries.get(&ticket).cloned() {
            self.recoveries.contradicted.insert(key.clone());
            self.refresh_recovery(&key.0, &key.1, cut);
        }
        self.recoveries.disputed_tickets.insert(ticket);
    }

    /// Either the private ticket or the HTTP acknowledgement may arrive
    /// first. Only an executed ticket grants an order ID. The two account
    /// statements still have to establish fills and posting closure.
    pub(super) fn apply_exercise(&mut self, ticket: &ReserveKey, cut: u64) {
        let Some((key, sources)) = self.recoveries.quote_entries.get(ticket).cloned() else { return };
        let Some(row) = self.quotes.get(ticket) else { return };
        if self.recoveries.contradicted.contains(&key) {
            return;
        }
        if row.action == RfqAction::QuoteDeleted {
            if row.details.order_id.is_some() || self.recoveries.limits.contains_key(&key)
                || !self.open_reserves.get(&key).is_some_and(|reserve| {
                    reserve.listing.as_ref() == Some(&row.listing)
                        && reserve.dispatch_status == Some(DispatchOutcome::Accepted)
                })
            {
                self.dispute_ticket(ticket.clone(), cut);
                return;
            }
            self.recoveries.deleted_tickets.insert(key.clone(), cut);
            self.refresh_recovery(&key.0, &key.1, cut);
            return;
        }
        if row.action != RfqAction::QuoteExecuted {
            return;
        }
        let (Some(order), Some(side)) = (&row.details.order_id, row.side) else { return };
        let intent = match side {
            Side::Buy => OrderIntent::BuyLong,
            Side::Sell => OrderIntent::BuyShort,
        };
        let Some(quantity) = &row.qty else { return };
        let native = (key.0.clone(), key.1.clone(), order.clone());
        let permitted = self.exercise_right(&key, row);
        if let (Some(right), Some((size, limit))) = (permitted, self.recoveries.limits.get(&key)) {
            if quantity == size && *limit == right.limit
                && self.recoveries.entries.get(&native).is_some_and(|(bound, _)| bound == &key)
            {
                return;
            }
        }
        let named = self.entry_intent(&key).is_some_and(|(_, r)| {
            r.listing.as_ref() == Some(&row.listing) && r.dispatch_status == Some(DispatchOutcome::Accepted)
        });
        let Some(right) = permitted.filter(|_| named && !order.is_empty() && quantity.is_positive())
        else {
            self.recoveries.contradicted.insert(key.clone());
            self.refresh_recovery(&key.0, &key.1, cut);
            return;
        };
        let limit = right.limit.clone();
        if row.details.requester_order_id.as_ref() == Some(order)
            || self.order_id_to_client.get(&native).is_some_and(|c| c != &key.2)
            || self.recoveries.entries.get(&native).is_some_and(|(other, _)| other != &key)
            || self.recoveries.limits.contains_key(&key)
        {
            self.recoveries.contradicted.insert(key.clone());
            self.refresh_recovery(&key.0, &key.1, cut);
            return;
        }
        let Some(live) = self.open_reserves.get_mut(&key) else { return };
        live.order_intent = Some(intent);
        if let Some((_, submitted)) = self.recoveries.submitted.get_mut(&key) {
            submitted.order_intent = Some(intent);
        }
        self.recoveries.limits.insert(key.clone(), (quantity.clone(), limit));
        self.bindings.resting_changed(&key);
        self.funding_index.order_coverage_changed();
        self.order_id_to_client.bind(native.clone(), key.2.clone());
        self.recoveries.entries.insert(native, (key.clone(), sources));
        self.refresh_recovery(&key.0, &key.1, cut);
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
    pub(super) fn note_capital_change(&mut self, cut: u64) {
        self.recoveries.last_change = Some(cut);
    }

    pub(super) fn restore_named_reserve(&mut self, key: &ReserveKey) {
        if self.open_reserves.contains_key(key)
            || self.committed_filled_loss.contains_key(key)
            || self.recoveries.active.contains_key(key)
        {
            return;
        }
        if let Some((_, reserve)) = self.recoveries.submitted.get(key) {
            self.released_zero_fill_reserves.remove(key);
            self.put_reserve(key.clone(), reserve.clone());
        }
    }

    pub fn last_capital_change(&self) -> Option<u64> {
        self.recoveries.last_change
    }
    pub fn capital_releases(&self) -> &[CapitalRelease] {
        &self.recoveries.history
    }
    /// The previous decision consumed [0, cut). Its cut is the first unseen receipt.
    /// Before the first decision the entire ordered release history applies.
    pub fn release_changes_from(&self, first: Option<u64>) -> impl Iterator<Item = &CapitalRelease> {
        use std::ops::Bound::{Included, Unbounded};
        let start = match first {
            Some(cut) => Included((cut, 0)),
            None => Unbounded,
        };
        let history = &self.recoveries.history;
        self.recoveries.changed.get_or_init(|| {
            history.iter().enumerate().map(|(index, row)| {
                (match row.retracted_at { Some(cut) => cut, None => row.at }, index)
            }).collect()
        }).range((start, Unbounded)).map(|(_, index)| &history[*index])
    }

    pub fn capital_release(&self, key: &ReserveKey) -> Option<&CapitalRelease> {
        self.recoveries
            .active
            .get(key)
            .map(|i| &self.recoveries.history[*i])
    }
    pub(super) fn track_submission(&mut self, key: ReserveKey, reserve: Reserve, at: u64) {
        self.recoveries.submitted.insert(key.clone(), (at, reserve.clone()));
        self.put_reserve(key, reserve);
    }
    pub(super) fn has_submissions(&self, origin: &str, account: &str) -> bool {
        self.recoveries
            .submitted
            .range((origin.to_owned(), account.to_owned(), String::new())..)
            .next()
            .is_some_and(|((o, a, _), _)| o == origin && a == account)
    }
    pub(super) fn names_any_order(&self, key: &ReserveKey) -> bool {
        self.order_id_to_client.ids(key).next().is_some()
    }

    /// A cash-only closure can be stated independently by the keeper. Native
    /// order identity is resolved in its own namespace, never by comparing the
    /// literal spelling of the client tag with an exchange order number.
    pub(super) fn posting_order<'a>(&'a self, key: &'a ReserveKey) -> Option<&'a str> {
        let mut ids = self.order_id_to_client.ids(key);
        let id = ids.next();
        if ids.next().is_some() {
            return None;
        }
        if id.is_none() && self.order_id_to_client.get(key).is_some() {
            return None;
        }
        // A direct client-scoped instruction has no separate venue namespace.
        id.or_else(|| {
            self.recoveries.submitted
                .get(key)
                .map(|(_, reserve)| reserve)
                .filter(|r| r.listing.is_none())
                .map(|_| key.2.as_str())
        })
    }

    /// Check the native order, every fill and the signed amount it
    /// actually posted against the independently reserved continuation.
    fn covered_order(
        &self,
        ledger: &AccountLedger,
        cash: &ClaimCash,
        order_id: &str,
    ) -> Option<(ReserveKey, &Reserve, u64, Q)> {
        let origin = &ledger.origin;
        let account = &ledger.account;
        let order = ledger.orders.get(order_id)?;
        let mut latest = order.cut;
        let client_id = match self.order_id_to_client.get(&(
            origin.clone(),
            account.clone(),
            order_id.to_owned(),
        )) {
            Some(client) => client.clone(),
            None => order.client_order_id.to_owned(),
        };
        let key = (origin.clone(), account.clone(), client_id);
        let (sent, reserve) = self.recoveries.submitted.get(&key)?;
        let is_held = self.recoveries.held.contains(&key);
        let held_baseline = self.recoveries.held_filled.get(&key);
        if self.recoveries.active.contains_key(&key)
            || self.recoveries.contradicted.contains(&key)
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
        if let Some(fills) = ledger.fills.prefix(order_id) {
            if !is_held && fills.earliest <= *sent {
                return None;
            }
            latest = latest.max(fills.latest);
        }
        let mut signed = Vec::new();
        if let Some(ids) = cash.orders.get(order_id) {
            for id in ids {
                signed.push(cash.postings.get(id)?.clone());
                latest = latest.max(ledger.postings.get(id)?.cut);
            }
        } else {
            let filled_matches_baseline = match held_baseline {
                Some(baseline) => order.filled.as_ref() == Some(baseline),
                None => order.filled.as_ref().is_some_and(Q::is_zero),
            };
            let has_pre_adoption_fills =
                is_held && held_baseline.is_some_and(Q::is_positive);
            let post_adoption = |pid: &str| {
                !has_pre_adoption_fills
                    || ledger.postings.get(pid).is_none_or(|p| p.cut > *sent)
            };
            if !filled_matches_baseline
                || ledger
                    .posting_terms
                    .iter()
                    .any(|(pid, p)| p.order_id.as_deref() == Some(order_id) && post_adoption(pid))
                || ledger
                    .order_fee_inputs
                    .iter()
                    .any(|(pid, p)| p.order_id == order_id && post_adoption(pid))
                || ledger
                    .execution_postings
                    .iter()
                    .any(|(pid, (o, _))| o == order_id && post_adoption(pid))
                || (is_held
                    && ledger.fills.prefix(order_id).is_some_and(|fills| fills.latest > *sent))
            {
                return None;
            }
        }
        // Recompute from the cumulative signed postings, never by subtracting
        // another delivery of a fill from the last observed remainder.
        let debit = sum_postings(&signed).neg();
        let Verdict::Established { checked } = remaining_commitment(&reserve.original_debit, &debit)
        else {
            return None;
        };
        let due = if order.terminal { Q::zero() } else { checked };
        Some((key, reserve, latest, due))
    }

    /// A covered prefix consumes part of the order's cumulative debit cap.
    /// The loss reservation stays until the claim itself is discharged.
    fn covered_debit_remaining(
        &self,
        ledger: &AccountLedger,
        coverage: &KeeperCoverage,
        cash: &ClaimCash,
        key: &ReserveKey,
    ) -> Option<Q> {
        let order_id = self.posting_order(key)?;
        if self.held_order(key)
            || !cash.orders.contains_key(order_id)
            || !cash.without_principal.is_empty()
            || !cash.without_matching_commission.is_empty()
            || !ledger.holds_covered(coverage)
        {
            return None;
        }
        let (client, reserve, latest, due) = self.covered_order(ledger, cash, order_id)?;
        let positions = self.account_positions(&ledger.origin, &ledger.account)?;
        let listing = scoped_key(reserve.listing.as_ref()?.id());
        let inventory = coverage.inventory?;
        if &client != key
            || coverage.total? < latest
            || coverage.available? < latest
            || inventory < latest
            || inventory != positions.inventory_cut?
            || !ledger.attestation_sources.contains_key(&coverage.available?)
            || !position_partition(ledger, positions, &listing, cash, false)
        {
            return None;
        }
        Some(due)
    }

    fn closed_group(
        &self,
        ledger: &AccountLedger,
        listing: &Key,
        cash: ClaimCash,
        cut: u64,
        disposition: Disposition<'_>,
        coverage: &KeeperCoverage,
    ) -> Option<CapitalRelease> {
        if !cash.without_principal.is_empty() || !cash.without_matching_commission.is_empty() {
            return None;
        }
        let origin = &ledger.origin;
        let account = &ledger.account;
        let available = coverage.available?;
        let total = coverage.total?;
        if !ledger.holds_covered(coverage)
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
        match disposition {
            Disposition::Orders(order_ids, complete) => {
                if !cash.trades.is_empty()
                    && (!position_partition(ledger, positions, listing, complete, false)
                        || !position_partition(ledger, positions, listing, &cash, true))
                {
                    return None;
                }
                for order_id in order_ids {
                    if !ledger.orders.get(order_id)?.terminal {
                        return None;
                    }
                    let (key, reserve, through, _) = self.covered_order(ledger, &cash, order_id)?;
                    if !clients.insert(key.clone()) {
                        return None;
                    }
                    latest = latest.max(through);
                    reserves.push((key, reserve.clone()));
                }
            }
            Disposition::DeletedTicket(key) => {
                let reserve = self.open_reserves.get(key)?;
                latest = *self.recoveries.deleted_tickets.get(key)?;
                if self.recoveries.contradicted.contains(key) || self.names_any_order(key)
                    || total < latest || reserve.asset != ledger.asset
                {
                    return None;
                }
                clients.insert(key.clone());
                reserves.push((key.clone(), reserve.clone()));
            }
        }
        if !cash.trades.is_empty() {
            // Require a complete disposition of both rights. Closing sales
            // can extinguish the entire position without a settlement row;
            // equal purchases of complementary claims cannot.
            if !ledger.discharged_units(&cash) {
                return None;
            }
            for id in cash.postings.keys() {
                latest = latest.max(ledger.postings.get(id)?.cut);
            }
            for id in &cash.trades {
                latest = latest.max(ledger.fills.get(id)?.cut);
            }
        }
        if inventory < latest || available < latest || total < latest || inventory > cut {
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

    pub(super) fn refresh_recovery(&mut self, origin: &str, account: &str, cut: u64) {
        if !self.has_submissions(origin, account) {
            return;
        }
        let mut new = Vec::new();
        let mut remaining = BTreeMap::new();
        let mut revoked = BTreeSet::new();

        // A reserve is released only for an order the desk holds one for, and a release is
        // revoked only while it stands: with neither in the account, nothing here can change.
        let start = (origin.to_owned(), account.to_owned(), String::new());
        let local = |key: &ReserveKey| key.0 == origin && key.1 == account;
        let open = || self.open_reserves.range(start.clone()..)
            .take_while(|(key, _)| local(key));
        let outstanding = || open().map(|(key, _)| key).chain(
            self.committed_filled_loss.range(start.clone()..)
                .take_while(|(key, _)| local(key)).map(|(key, _)| key)
        );
        let has_outstanding = outstanding().next().is_some();
        // One disposition may discharge many orders. Recheck each live
        // release once, in history order, even if every reserve has closed.
        let mut active = BTreeMap::<&AccountKey, BTreeSet<usize>>::new();
        for (_, &i) in self.recoveries.active.range(start.clone()..)
            .take_while(|(key, _)| local(key))
        {
            active.entry(&self.recoveries.history[i].pool).or_default().insert(i);
        }
        let first = (origin.to_owned(), account.to_owned(), (Vec::new(), Vec::new()));
        for (pool, ledger) in self.accounts.range(first..)
            .take_while(|((o, a, _), _)| o == origin && a == account)
        {
            let releases = active.get(pool);
            if !has_outstanding && releases.is_none() {
                continue;
            }
            // The partition the fold keeps stepped; where a record it has not read has arrived,
            // the partition over the ledger.
            let over = (!ledger.claims.current(ledger)).then(|| ledger.claim_cash());
            let groups: Option<&BTreeMap<Key, ClaimCash>> = if ledger.claims.current(ledger) {
                ledger.claims.groups()
            } else if let Some(Ok(groups)) = &over {
                Some(groups)
            } else {
                None
            };
            let mut by_listing = BTreeMap::<&Key, Vec<&ClaimCash>>::new();
            for &i in releases.into_iter().flatten() {
                let r = &self.recoveries.history[i];
                by_listing.entry(&r.listing).or_default().push(&r.cash);
                if !ledger.conflicts.is_empty()
                    || r.clients
                        .iter()
                        .any(|key| self.recoveries.contradicted.contains(key))
                    || (!r.cash.trades.is_empty()
                        && (!ledger.discharged_units(&r.cash)
                            || groups.and_then(|g| g.get(&r.listing)).is_none_or(|all| !all.includes(&r.cash))
                            || self
                                .account_positions(origin, account)
                                .is_none_or(|inventory| {
                                    !position_partition(
                                        ledger,
                                        inventory,
                                        &r.listing,
                                        &r.cash,
                                        true,
                                    )
                                })))
                    || r.clients.iter().any(|k| {
                        if self.recoveries.deleted_tickets.contains_key(k) {
                            return self.names_any_order(k);
                        }
                        self.posting_order(k).is_none_or(|o| {
                            !ledger.orders.get(o).is_some_and(|order| order.terminal)
                                || !self.matches_limit(k, ledger, o)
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
            // What the keeper's statements cover is one reading for the ledger, whichever
            // group is asked about.
            let coverage = self.keeper_coverage(origin, account, &ledger.asset);
            // An order closes a reserve only while the desk holds one for it (`closed_group`),
            // so the orders read are those of the account's outstanding reserves, not every
            // order the venue ever stated in it.
            for (key, reserve) in open() {
                if !self.recoveries.deleted_tickets.contains_key(key) {
                    continue;
                }
                let Some(listing) = &reserve.listing else { continue };
                if let Some(r) = self.closed_group(
                    ledger, &scoped_key(listing.id()), ClaimCash::default(), cut,
                    Disposition::DeletedTicket(key), &coverage,
                ) {
                    new.push(r);
                }
            }
            let mut unfilled: Vec<&OrderRecord> = outstanding()
                .filter_map(|key| {
                    let order = ledger.orders.get(self.posting_order(key)?)?;
                    let at_baseline = match self.recoveries.held_filled.get(key) {
                        Some(baseline) => order.filled.as_ref() == Some(baseline),
                        None => order.filled.as_ref().is_some_and(Q::is_zero),
                    };
                    (order.terminal && at_baseline).then_some(order)
                })
                .collect();
            unfilled.sort_by(|a, b| a.order_id.cmp(&b.order_id));
            unfilled.dedup_by(|a, b| a.order_id == b.order_id);
            for order in unfilled {
                if let Some(r) = self.closed_group(
                    ledger,
                    &scoped_key(order.listing.id()),
                    ClaimCash::default(),
                    cut,
                    Disposition::Orders(&BTreeSet::from([order.order_id.clone()]), &ClaimCash::default()),
                    &coverage,
                ) {
                    new.push(r);
                }
            }
            if let Some(groups) = groups {
                // A claim closes only while the desk holds a reserve for each of its orders
                // (`closed_group`), so the claims read are those of the listings the account's
                // outstanding reserves are on, not every claim the account ever had.
                let listings: BTreeSet<Key> = outstanding()
                    .filter_map(|key| ledger.orders.get(self.posting_order(key)?))
                    .map(|order| scoped_key(order.listing.id()))
                    .collect();
                for listing in listings {
                    let Some(cash) = groups.get(&listing) else {
                        continue;
                    };
                    for order_id in cash.orders.keys() {
                        let Some(order) = ledger.orders.get(order_id) else {
                            continue;
                        };
                        let key = (origin.to_owned(), account.to_owned(), order.client_order_id.clone());
                        if self.open_reserves.contains_key(&key) {
                            if let Some(due) = self.covered_debit_remaining(ledger, &coverage, cash, &key) {
                                remaining.insert(key, due);
                            }
                        }
                    }
                    let mut remaining_cash = cash.clone();
                    let mut previous = by_listing.get(&listing).into_iter().flatten();
                    if !previous.all(|cash| remaining_cash.exclude(cash)) || remaining_cash.orders.is_empty() {
                        continue;
                    }
                    let ids = remaining_cash.orders.keys().cloned().collect();
                    if let Some(r) =
                        self.closed_group(ledger, &listing, remaining_cash, cut, Disposition::Orders(&ids, cash), &coverage)
                    {
                        new.push(r);
                    }
                }
            }
        }
        let mut repriced = Vec::new();
        for (key, reserve) in open() {
            if self.order_posting_closures.contains_key(key) {
                continue;
            }
            let due = match remaining.remove(key) {
                Some(covered) => covered,
                None => reserve.original_debit.clone(),
            };
            if reserve.worst_debit != due {
                let mut revised = reserve.clone();
                revised.worst_debit = due;
                repriced.push((key.clone(), revised));
            }
        }
        for (key, reserve) in repriced {
            self.put_reserve(key, reserve);
            self.recoveries.last_change = Some(cut);
        }
        if !new.is_empty() || !revoked.is_empty() {
            self.recoveries.last_change = Some(cut);
        }
        for i in revoked {
            if let Some(changes) = self.recoveries.changed.get_mut() {
                changes.remove(&(self.recoveries.history[i].at, i));
                changes.insert((cut, i));
            }
            self.recoveries.history[i].retracted_at = Some(cut);
            let r = self.recoveries.history[i].clone();
            for (key, mut reserve) in r.reserves {
                self.recoveries.active.remove(&key);
                // The original order was terminal. Reopening the claim is
                // never a return to pre-send, even if the ACK was lost.
                self.reserve_notices.changed(&key);
                reserve.terminal_filled_cut = Some(r.at);
                if let Some((_, submission)) = self.recoveries.submitted.get(&key) {
                    reserve.dispatch_status = submission.dispatch_status;
                }
                self.put_reserve(key, reserve);
            }
        }
        for r in new {
            for key in &r.clients {
                self.remove_reserve(key);
                if self.committed_filled_loss.remove(key).is_some() {
                    self.recoveries.close_changed(key, false);
                }
                self.recoveries
                    .active
                    .insert(key.clone(), self.recoveries.history.len());
                self.classify_reservation(key, Some((r.at, !r.cash.trades.is_empty())));
            }
            if let Some(changes) = self.recoveries.changed.get_mut() {
                changes.insert((r.at, self.recoveries.history.len()));
            }
            self.recoveries.history.push(r);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn subsequent_round_trip_excludes_closed_cash_once_and_preserves_corrections() {
        let first = ClaimCash {
            orders: BTreeMap::from([("a".into(), BTreeSet::from(["principal".into(), "fee".into()]))]),
            trades: BTreeSet::from(["fill-a".into()]),
            discharges: BTreeSet::from(["settle-a".into()]),
            postings: BTreeMap::from([
                ("principal".into(), Q::from_u64(7).neg()),
                ("fee".into(), Q::one().neg()),
                ("payout".into(), Q::from_u64(10)),
            ]),
            ..ClaimCash::default()
        };
        let mut full = first.clone();
        full.orders.insert("b".into(), BTreeSet::from(["buy".into()]));
        full.trades.insert("fill-b".into());
        full.postings.insert("buy".into(), Q::from_u64(5).neg());
        let mut revised = full.clone();
        revised.postings.insert("fee".into(), Q::from_u64(2).neg());
        assert!(!revised.exclude(&first));
        let mut late = full.clone();
        late.orders.get_mut("a").unwrap().insert("late".into());
        assert!(!late.exclude(&first));
        let total = full.net();
        assert!(full.exclude(&first));
        assert!(full.net().add(&first.net()) == total);
        assert!(full.orders.len() == 1 && full.orders.contains_key("b"));
        assert!(full.discharges.is_empty());
        assert!(!full.exclude(&first));
    }
}

// ---- The byte form of this module's state (`view::encoding`), which the fold's snapshot is
// made of. Each statement is checked against its type: a field or variant added and not
// stated here stops the build at the statement that lacks it.
crate::encoding::record!(ClaimCash { orders, trades, without_principal, without_matching_commission, discharges, postings });
crate::encoding::record!(CapitalRelease { at, inventory, available, clients, cash, retracted_at, pool, listing, reserves });
crate::encoding::record!(Recoveries { active, last_change, history, submitted, entries, deleted_tickets, disputed_tickets, quote_entries, exercises, limits, contradicted, held, held_filled; derived changed, closes });
