//! A sparse, single-cut reservation book. The wire compiler, depth sweep, exact
//! fee calculation and alias resolution run before contention for capital. A
//! reservation consumes a whole basket or nothing. A receipt is not permission
//! to send, a fill, a settlement credit, or evidence of a positive return.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Mutex;

use exact::conservation::{remaining_commitment, sum_postings};
use exact::decimal::Exponents;
use exact::funding::{Funded, LossRoom};
use intake::order_wire::{
    decode_order_wire, encode_order_submission, OrderQtyWire, OutboundOrderIntent, TimeInForce,
};
use tape::blob::sha256_bytes;

use super::{checked, compile_view, evaluate_order, EconomicInput, SelectedOrder};
use exact::certificate::Verdict;
use exact::num::Q;
use reading::corpus::Corpus;
use serde_json::Value;
use view::View;

/// An alternative is a complete joint move, not one independent bet per leg.
pub struct Basket<'a> {
    pub orders: &'a [SelectedOrder],
    pub id_prefix: &'a str,
    pub deadline_monotonic_ns: u64,
}

/// Keys are disjoint even when their interned numbers happen to coincide.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Limit {
    Cash(u64),
    Route(u64),
    Resource(u64),
    CumulativeLoss,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Refusal {
    Busy,
    Invalidated,
    UnknownBasket,
    AlreadyReserved,
    Deadline,
    ConflictingSide,
    MissingAuthority,
    Short(Limit),
}

/// Only digests leave a shadow reservation. The account and cut are bound
/// separately: some exchange order bodies intentionally omit the account.
pub struct Receipt {
    pub cut: u64,
    pub basket: usize,
    pub order_sha256: Vec<[u8; 32]>,
    pub debits: Vec<(Limit, Q)>,
}

struct Plan {
    receipt: Receipt,
    wires: Vec<Vec<u8>>,
    deadline: u64,
    directions: Vec<(usize, exact::schema::Side)>,
    draw: Vec<(usize, Q)>,
    // Native amount checks do not establish keeper identity or authorization.
    keeper: bool,
    growth: bool,
}

struct State {
    free: Vec<Q>,
    staged: Vec<Q>,
    sides: Vec<Option<exact::schema::Side>>,
    reserved: Vec<bool>,
}

/// Borrowing the source prevents the owner advancing it between compilation
/// and use. Never clone this budget for concurrent requests at the same cut.
pub struct Reservations<'v> {
    _source: &'v View,
    keys: Vec<Limit>,
    plans: Vec<Plan>,
    state: Mutex<State>,
}

fn capacity(cap: &Q, used: &Q) -> Result<Q, String> {
    if used.is_negative() {
        return Err("negative resource reservation".into());
    }
    checked(remaining_commitment(cap, used))
}

/// Cold check. Use the original native sweep, including all price levels and
/// the keeper's worst partition debit. Hash the serialized submission, not a
/// partial description of what the proposer meant to encode.
pub(crate) fn bind_wire(
    view: &View,
    asset: &exact::name::Asset,
    order: &SelectedOrder,
    id: String,
    deadline: u64,
) -> Result<Vec<u8>, String> {
    let code = std::str::from_utf8(order.listing.id().code())
        .map_err(|_| "invalid native listing code")?;
    if view.has_client_order_id(&order.origin, &order.account, &id) {
        return Err("client order identity already used".into());
    }
    let intent = OutboundOrderIntent {
        origin: order.origin.clone(),
        account: order.account.clone(),
        client_order_id: id,
        listing_code: code.to_owned(),
        intent: view::OrderIntent::from_two_way_side(order.side),
        qty: order.quantity.clone(),
        limit_price: order.limit_price.clone(),
        worst_debit: order.worst_debit.clone(),
        worst_loss: order.worst_debit.clone(),
        time_in_force: TimeInForce::ImmediateOrCancel,
        post_only: false,
        deadline_monotonic_ns: deadline,
    };
    checked_wire(view, asset, &intent)
}

/// The same native encoder round trip is required for contingent programs
/// and static sweeps. Never compare only a limit or a displayed side.
pub(super) fn checked_wire(
    view: &View,
    asset: &exact::name::Asset,
    intent: &OutboundOrderIntent,
) -> Result<Vec<u8>, String> {
    let at = view.current_utc().ok_or("missing decision time")?;
    let raw = encode_order_submission(view, intent, &at)?;
    let envelope: Value = serde_json::from_slice(&raw).map_err(|e| e.to_string())?;
    let wire = decode_order_wire(&intent.origin, &envelope["body"], view)?;
    let amount = |field: &str| {
        envelope[field]
            .as_str()
            .and_then(|n| exact::decimal::read(n.as_bytes(), Exponents::None))
    };
    if wire.listing_code != intent.listing_code
        || wire.side != intent.side()
        || wire.intent != intent.intent
        || wire.immediate != (intent.time_in_force == TimeInForce::ImmediateOrCancel)
        || wire.post_only != intent.post_only
        || !matches!(wire.qty,OrderQtyWire::ContractsAtLimit {qty,limit_price,max_fill_price:None} if qty==intent.qty && limit_price==intent.limit_price)
        || envelope["asset"].as_str().map(str::as_bytes) != Some(asset.id().code())
        || envelope["origin"] != intent.origin
        || envelope["client_order_id"] != intent.client_order_id
        || envelope["deadline_monotonic_ns"].as_u64() != Some(intent.deadline_monotonic_ns)
        || amount("worst_debit").as_ref() != Some(&intent.worst_debit)
        || amount("worst_loss").as_ref() != Some(&intent.worst_loss)
    {
        return Err("wire and native economic exposure disagree".into());
    }
    Ok(raw)
}

impl<'v> Reservations<'v> {
    /// Reconstruct from this cut, not from mutable output fields or a supplied
    /// certificate. The caller cannot name its own capacity, account or fee law.
    pub fn compile(view: &'v View, baskets: &[Basket<'_>]) -> Result<Self, String> {
        let at = view.current_utc().ok_or("missing economic clock")?;
        let input = compile_view(view, &Corpus::from_view(view), &at);
        Self::bind(view, &input, baskets, None)
    }

    pub(crate) fn recorded(
        view: &'v View,
        basket: &Basket<'_>,
        recorded: &crate::execution::Recorded<'_>,
        input: &EconomicInput,
    ) -> Result<Self, String> {
        Self::bind(view, input, std::slice::from_ref(basket), Some(recorded))
    }

    #[cfg(test)]
    pub(super) fn trial(
        view: &'v View,
        input: &EconomicInput,
        baskets: &[Basket<'_>],
    ) -> Result<Self, String> {
        Self::bind(view, input, baskets, None)
    }

    fn bind(
        view: &'v View,
        input: &EconomicInput,
        baskets: &[Basket<'_>],
        recorded: Option<&crate::execution::Recorded<'_>>,
    ) -> Result<Self, String> {
        if baskets.is_empty() || input.cut != view.cut_u64() || !input.reservation_coverage_complete
        {
            return Err("missing joint reservation scope or coverage".into());
        }
        let inventory = |uses: &[_]| {
            checked(view::liquidity::check_inventory_uses(
                &input.resources,
                &input.routes,
                &input.reserved,
                uses,
            ))
        };
        let held = inventory(&[])?;
        let mut existing = BTreeMap::new();
        for (id, q) in held.route_used {
            existing.insert(Limit::Route(id), q);
        }
        for (id, q) in held.resource_used {
            existing.insert(Limit::Resource(id), q);
        }
        // check_inventory_uses projects only nonempty reservation incidence;
        // an absent key has the additive identity in this *complete* projection.
        let zero = Q::zero();
        let prior = |key: &Limit| match existing.get(key) {
            Some(q) => q,
            None => &zero,
        };
        let orders: BTreeMap<_, _> = input.orders.iter().map(|o| (o.id.as_str(), o)).collect();
        let pools: BTreeMap<_, _> = input.pools.iter().map(|p| (p.id, p)).collect();
        if orders.len() != input.orders.len() || pools.len() != input.pools.len() {
            return Err("nonunique native identity".into());
        }
        let mut targets = BTreeMap::new();
        let mut clients = BTreeSet::new();
        let mut slots = BTreeMap::new();
        let mut keys = Vec::new();
        let mut free = Vec::new();
        let mut plans = Vec::new();
        // Recorded can be made only by DecisionAudit after cold byte replay,
        // policy and arm checks, and a live dependency check. Re-solving the
        // static menu here would erase the action law and choose another plan.
        let mut width = 0;
        for (basket, b) in baskets.iter().enumerate() {
            if b.orders.is_empty() || b.id_prefix.is_empty() || b.deadline_monotonic_ns == 0 {
                return Err("empty native basket, identity or deadline".into());
            }
            let mut uses = Vec::new();
            let mut wires = Vec::new();
            let mut claims = BTreeMap::<Limit, Vec<Q>>::new();
            let mut directions = BTreeMap::new();
            let mut keeper = true;
            for (i, order) in b.orders.iter().enumerate() {
                let prior = match recorded {
                    Some(proof) => Some(proof.wire(i,order)?),
                    None => None,
                };
                if let Some(raw) = &prior {
                    let wire:serde_json::Value=serde_json::from_slice(raw).map_err(|e|e.to_string())?;
                    if let Some(c)=wire.get("cancellation") {
                        let command:intake::admission::cancel::Cancellation=serde_json::from_value(c.clone())
                            .map_err(|e|e.to_string())?;
                        let key=(order.origin.clone(),order.account.clone(),command.client_order_id.clone());
                        let target=intake::admission::cancel::Target::at(view,&key,command.predecessor.clone())?;
                        let id=format!("{}-{i}",b.id_prefix);
                        if target.command!=command || target.order.listing!=order.listing
                            || !order.worst_debit.is_zero() || !order.route_uses.is_empty()
                            || target.encode(view,&id,b.deadline_monotonic_ns)?!=wire || !clients.insert(id) {
                            return Err("cancellation is not an incremental zero-debit request".into());
                        }
                        // The original reservation is already in input.reserved.
                        // It remains there through the whole cancellation race.
                        wires.push(raw.clone());
                        continue;
                    }
                }
                let native = orders
                    .get(order.id.as_str())
                    .ok_or("order outside native menu")?;
                let pool = pools.get(&native.pool_id).ok_or("unknown native pool")?;
                if !order.quantity.is_positive()
                    || (recorded.is_none()
                        && evaluate_order(native, &order.quantity)?.as_ref() != Some(order))
                {
                    return Err("proposed order differs from native sweep".into());
                }
                let slot = targets.len();
                let target = *targets
                    .entry((&order.origin, view::scoped_key(order.listing.id())))
                    .or_insert(slot);
                if directions.insert(target, order.side).is_some() {
                    return Err("split or crossed order in one basket".into());
                }
                let id = format!("{}-{i}", b.id_prefix);
                if !clients.insert(id.clone()) {
                    return Err("reused basket order identity".into());
                }
                wires.push(match prior {
                    Some(raw) => raw,
                    None => bind_wire(view, &pool.asset, order, id, b.deadline_monotonic_ns)?,
                });
                claims
                    .entry(Limit::Cash(pool.id))
                    .or_default()
                    .push(order.worst_debit.clone());
                uses.extend(order.route_uses.iter().cloned());
                // A confirmed production environment is necessary but not enough:
                // custody checks every account, the permitted origins and currency,
                // and the one cumulative loss bound across the entire word.
                keeper &= matches!(
                    view.check_pool_conservation(&pool.origin, &pool.account, &pool.asset),
                    Verdict::Established { .. }
                ) && pool.evidence["capital_environment"] == "production"
                    && matches!(
                        view.check_funded(
                            &pool.origin,
                            &pool.account,
                            &pool.asset,
                            &order.worst_debit
                        ),
                        Funded::Admits { .. }
                    );
                match view.check_loss_room(&pool.origin, &pool.asset, &Q::zero()) {
                    Some(LossRoom::Within { remaining })
                        if Some(&remaining) == input.authorized_loss_room.as_ref() =>
                    {
                        claims
                            .entry(Limit::CumulativeLoss)
                            .or_default()
                            .push(order.worst_debit.clone());
                    }
                    _ => keeper = false,
                }
            }
            // Individually verify each alternative against prior reservations;
            // combining alternatives happens only at the atomic debit below.
            let combined = inventory(&uses)?;
            for (key, total) in combined
                .route_used
                .into_iter()
                .map(|(id, q)| (Limit::Route(id), q))
                .chain(
                    combined
                        .resource_used
                        .into_iter()
                        .map(|(id, q)| (Limit::Resource(id), q)),
                )
            {
                let amount = capacity(&total, prior(&key))?;
                if !amount.is_zero() {
                    claims.insert(key, vec![amount]);
                }
            }
            let mut draw = Vec::new();
            let mut debits = Vec::new();
            for (key, amounts) in claims {
                let amount = sum_postings(&amounts);
                if amount.is_negative() {
                    return Err("negative reservation".into());
                }
                let slot = match slots.get(&key) {
                    Some(&i) => i,
                    None => {
                        let available = match key {
                            Limit::Cash(id) => capacity(&pools[&id].cash, &pools[&id].encumbrance)?,
                            Limit::CumulativeLoss => {
                                input.authorized_loss_room.clone().ok_or("missing word")?
                            }
                            Limit::Route(id) => capacity(
                                &input
                                    .routes
                                    .iter()
                                    .find(|r| r.id == id)
                                    .ok_or("missing route")?
                                    .capacity,
                                prior(&key),
                            )?,
                            Limit::Resource(id) => capacity(
                                &input
                                    .resources
                                    .iter()
                                    .find(|r| r.id == id)
                                    .ok_or("missing resource")?
                                    .capacity,
                                prior(&key),
                            )?,
                        };
                        let i = keys.len();
                        slots.insert(key, i);
                        keys.push(key);
                        free.push(available);
                        i
                    }
                };
                debits.push((key, amount.clone()));
                draw.push((slot, amount));
            }
            let growth = match recorded {
                Some(proof) => proof.bind(b, &mut wires)? && view.word().is_some(),
                None => false,
            };
            width = width.max(draw.len());
            let receipt = Receipt {
                cut: input.cut,
                basket,
                order_sha256: wires.iter().map(|bytes| sha256_bytes(bytes)).collect(),
                debits,
            };
            plans.push(Plan {
                receipt,
                wires,
                deadline: b.deadline_monotonic_ns,
                directions: directions.into_iter().collect(),
                draw,
                keeper,
                growth,
            });
        }
        let state = Mutex::new(State {
            free,
            staged: Vec::with_capacity(width),
            sides: vec![None; targets.len()],
            reserved: vec![false; plans.len()],
        });
        Ok(Self {
            _source: view,
            keys,
            plans,
            state,
        })
    }

    /// No waiting for another caller, no cross-pool transfers, no release on a
    /// cancel request or dropped receipt. Roll forward only from the keeper fold.
    fn take(&self, index: usize, now: u64) -> Result<&Plan, Refusal> {
        let plan = self.plans.get(index).ok_or(Refusal::UnknownBasket)?;
        let mut state = self.state.try_lock().map_err(|e| match e {
            std::sync::TryLockError::WouldBlock => Refusal::Busy,
            std::sync::TryLockError::Poisoned(_) => Refusal::Invalidated,
        })?;
        if now >= plan.deadline {
            return Err(Refusal::Deadline);
        }
        if state.reserved[index] {
            return Err(Refusal::AlreadyReserved);
        }
        if plan
            .directions
            .iter()
            .any(|&(slot, side)| state.sides[slot].is_some_and(|prior| prior != side))
        {
            return Err(Refusal::ConflictingSide);
        }
        state.staged.clear();
        for (slot, amount) in &plan.draw {
            match remaining_commitment(&state.free[*slot], amount) {
                Verdict::Established { checked } => state.staged.push(checked),
                Verdict::Refuted { .. } => return Err(Refusal::Short(self.keys[*slot])),
                Verdict::Rejected { .. } => return Err(Refusal::Invalidated),
            }
        }
        let State {
            free,
            staged,
            sides,
            reserved,
        } = &mut *state;
        for ((slot, _), next) in plan.draw.iter().zip(staged.drain(..)) {
            free[*slot] = next;
        }
        for &(slot, side) in &plan.directions {
            sides[slot] = Some(side);
        }
        reserved[index] = true;
        Ok(plan)
    }

    #[cfg(test)]
    pub(super) fn remaining(&self) -> Vec<Q> {
        self.state.lock().expect("reservation state").free.clone()
    }

    /// A conditional debit of displayed depth and attested cash, never wire bytes.
    pub fn reserve_shadow(&self, index: usize, now: u64) -> Result<&Receipt, Refusal> {
        Ok(&self.take(index, now)?.receipt)
    }

    pub(crate) fn funded_wires(&self, index: usize, now: u64) -> Result<&[Vec<u8>], Refusal> {
        let plan = self.plans.get(index).ok_or(Refusal::UnknownBasket)?;
        if !plan.keeper || !plan.growth {
            return Err(Refusal::MissingAuthority);
        }
        Ok(&self.take(index, now)?.wires)
    }
}
