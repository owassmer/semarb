//! Rebuild secondary indexes from the canonical checkpoint maps. A new
//! execution touches one order. A second native id for a client remains
//! visible as ambiguity even after a restart.
use super::{AccountLedger, FillRecord, OrderRecord, ReserveKey};
use crate::encoding::{Encoded, Form, Input, Malformed};
use exact::conservation::{conservation_admits, remaining_commitment, sum_postings};
use exact::cumulative::{cumulative_from_total, Cumulative};
use exact::num::{Cmp, Q};
use exact::opt::Opt;
use exact::schema::Side;
use std::collections::{BTreeMap, BTreeSet};

type Names = BTreeMap<ReserveKey, String>;

#[derive(Default, Clone)]
pub(super) struct NativeOrders {
    clients: Names,
    orders: BTreeMap<ReserveKey, BTreeSet<String>>,
}

impl NativeOrders {
    pub(super) fn get(&self, key: &ReserveKey) -> Option<&String> {
        self.clients.get(key)
    }

    pub(super) fn ids(&self, key: &ReserveKey) -> impl Iterator<Item = &str> {
        self.orders
            .get(key)
            .into_iter()
            .flatten()
            .map(String::as_str)
    }

    pub(super) fn bind(&mut self, native: ReserveKey, client: String) {
        use std::collections::btree_map::Entry;
        if let Entry::Vacant(entry) = self.clients.entry(native) {
            let (origin, account, id) = entry.key();
            self.orders
                .entry((origin.clone(), account.clone(), client.clone()))
                .or_default()
                .insert(id.clone());
            entry.insert(client);
        }
    }

    pub(super) fn rebind(&mut self, native: ReserveKey, from_client: &str, to_client: String) {
        if self.clients.get(&native).map(String::as_str) != Some(from_client) {
            return;
        }
        let (origin, account, id) = &native;
        let old_key = (origin.clone(), account.clone(), from_client.to_owned());
        if let Some(ids) = self.orders.get_mut(&old_key) {
            ids.remove(id);
            if ids.is_empty() {
                self.orders.remove(&old_key);
            }
        }
        self.orders
            .entry((origin.clone(), account.clone(), to_client.clone()))
            .or_default()
            .insert(id.clone());
        self.clients.insert(native, to_client);
    }
}

impl Encoded for NativeOrders {
    fn encode(&self, out: &mut Vec<u8>) {
        self.clients.encode(out);
    }

    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let mut result = Self::default();
        for (key, client) in Names::decode(input)? {
            result.bind(key, client);
        }
        Ok(result)
    }

    fn form(form: &mut Form) {
        Names::form(form);
    }
}

type Trades = BTreeMap<String, FillRecord>;

#[derive(Clone)]
pub(super) struct OrderFills {
    trades: BTreeSet<String>,
    pub(super) quantity: Q,
    pub(super) earliest: u64,
    pub(super) latest: u64,
    coherent: bool,
    listing: exact::name::Agreement,
    intent: super::OrderIntent,
    side: Side,
    highest: Q,
    lowest: Q,
}

impl OrderFills {
    // For a buy, the highest execution is the strongest lower bound on
    // the submitted limit. For a sell the lowest execution is binding.
    pub(super) fn within(&self, order: &OrderRecord) -> bool {
        let (cap, debit) = match self.side {
            Side::Buy => (&order.limit, &self.highest),
            Side::Sell => (&self.lowest, &order.limit),
        };
        self.coherent
            && self.listing == order.listing
            && self.intent == order.intent
            && self.side == order.side
            && conservation_admits(&remaining_commitment(cap, debit))
    }
}

/// Immutable trade-id lookup with the inverse incidence of each order.
/// Only the fold can add a trade after checking its native id for conflicts.
#[derive(Default, Clone)]
pub struct Executions {
    trades: Trades,
    by_order: BTreeMap<String, OrderFills>,
}

impl std::ops::Deref for Executions {
    type Target = Trades;

    fn deref(&self) -> &Trades {
        &self.trades
    }
}

impl Executions {
    pub(super) fn record(&mut self, id: String, fill: FillRecord) {
        let order = self
            .by_order
            .entry(fill.order_id.clone())
            .or_insert_with(|| OrderFills {
                trades: BTreeSet::new(),
                quantity: Q::zero(),
                earliest: fill.cut,
                latest: fill.cut,
                coherent: true,
                listing: fill.listing.clone(),
                intent: fill.intent,
                side: fill.side,
                highest: fill.price.clone(),
                lowest: fill.price.clone(),
            });
        assert!(
            order.trades.insert(id.clone()),
            "duplicate execution after identity check"
        );
        order.coherent &= fill.qty.is_positive()
            && fill.listing == order.listing
            && fill.intent == order.intent
            && fill.side == order.side;
        order.earliest = order.earliest.min(fill.cut);
        order.latest = order.latest.max(fill.cut);
        if matches!(fill.price.compare(&order.highest), Cmp::Greater) {
            order.highest = fill.price.clone();
        }
        if matches!(fill.price.compare(&order.lowest), Cmp::Less) {
            order.lowest = fill.price.clone();
        }
        order.quantity = sum_postings(&[order.quantity.clone(), fill.qty.clone()]);
        self.trades.insert(id, fill);
    }

    pub(super) fn prefix(&self, id: &str) -> Option<&OrderFills> {
        self.by_order.get(id)
    }

    pub(super) fn compare(&self, id: &str, stated: &Opt<Q>, terminal: bool) -> Cumulative {
        let (quantity, count) = match self.by_order.get(id) {
            Some(order) => (order.quantity.clone(), order.trades.len()),
            None => (Q::zero(), 0),
        };
        cumulative_from_total(stated, terminal, quantity, count)
    }
}

impl Encoded for Executions {
    fn encode(&self, out: &mut Vec<u8>) {
        self.trades.encode(out);
    }

    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let mut result = Self::default();
        for (id, fill) in Trades::decode(input)? {
            result.record(id, fill);
        }
        Ok(result)
    }

    fn form(form: &mut Form) {
        Trades::form(form);
    }
}

impl AccountLedger {
    pub fn order_fills(&self, id: &str) -> impl Iterator<Item = &FillRecord> {
        self.fills
            .by_order
            .get(id)
            .into_iter()
            .flat_map(|order| &order.trades)
            .map(|trade| &self.fills[trade])
    }
}
