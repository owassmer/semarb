//! Rebuild secondary indexes from the canonical checkpoint maps. A new
//! execution touches one order. A second native id for a client remains
//! visible as ambiguity even after a restart.
use super::{AccountLedger, FillRecord, ReserveKey};
use crate::encoding::{Encoded, Form, Input, Malformed};
use exact::conservation::sum_postings;
use exact::cumulative::{cumulative_from_total, Cumulative};
use exact::num::Q;
use exact::opt::Opt;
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
struct OrderFills {
    trades: BTreeSet<String>,
    quantity: Q,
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
            });
        assert!(
            order.trades.insert(id.clone()),
            "duplicate execution after identity check"
        );
        order.quantity = sum_postings(&[order.quantity.clone(), fill.qty.clone()]);
        self.trades.insert(id, fill);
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
