//! A native physical trade exchanges wallet units. The two transfer
//! records and the order's cumulative base quantity are independent of
//! the commission calculation.
use super::*;
use crate::event::WalletLeg;
use exact::funding::spot_exchange;

fn matches_fill(leg: &WalletLeg, fill: &FillRecord) -> bool {
    leg.order_id == fill.order_id
        && leg.listing == fill.listing
        && leg.side == fill.side
        && leg.price == fill.price
        && leg.commission == fill.fee
}

type Legs = BTreeMap<Key, BTreeSet<String>>;
type Receipts = BTreeMap<String, (u64, u64)>;

#[derive(Default, Clone)]
struct Delivery {
    by_order: BTreeMap<String, BTreeSet<String>>,
    missing: BTreeSet<String>,
    bases: BTreeSet<Key>,
    errors: BTreeMap<String, &'static str>,
    receipts: Receipts,
}

/// Legs can arrive before the physical fill declaration, after a cash
/// posting, or in a different wallet. Keep each under its native order.
#[derive(Default, Clone)]
pub(super) struct Deliveries {
    legs: BTreeMap<ReserveKey, Legs>,
    reports: BTreeMap<AccountKey, Delivery>,
}

impl Deliveries {
    fn restore(accounts: &BTreeMap<AccountKey, AccountLedger>) -> Self {
        let mut index = Self::default();
        for (pool, wallet) in accounts {
            for (posting, leg) in &wallet.wallet_legs {
                index.leg(pool, posting, leg);
            }
            for trade in wallet.physical_fills.keys() {
                index.trade(pool, wallet, trade);
            }
        }
        for (pool, report) in &mut index.reports {
            let quote = &accounts[pool];
            for (id, trades) in &report.by_order {
                let key = (pool.0.clone(), pool.1.clone(), id.clone());
                match check_order(accounts, quote, trades, index.legs.get(&key)) {
                    Ok(rows) => report.receipts.extend(rows),
                    Err(reason) => {
                        report.errors.insert(id.clone(), reason);
                    }
                }
            }
        }
        index
    }

    fn leg(&mut self, pool: &AccountKey, posting: &str, leg: &WalletLeg) {
        let key = (pool.0.clone(), pool.1.clone(), leg.order_id.clone());
        self.legs
            .entry(key)
            .or_default()
            .entry(pool.2.clone())
            .or_default()
            .insert(posting.to_owned());
    }

    fn trade(&mut self, pool: &AccountKey, quote: &AccountLedger, trade: &str) {
        let report = self.reports.entry(pool.clone()).or_default();
        let (base, _) = &quote.physical_fills[trade];
        report.bases.insert(scoped_key(base.id()));
        if let Some(fill) = quote.fills.get(trade) {
            report.missing.remove(trade);
            report
                .by_order
                .entry(fill.order_id.clone())
                .or_default()
                .insert(trade.to_owned());
        } else {
            report.missing.insert(trade.to_owned());
        }
    }

    fn refresh(
        &mut self,
        accounts: &BTreeMap<AccountKey, AccountLedger>,
        pool: &AccountKey,
        id: &str,
    ) {
        let start = (pool.0.clone(), pool.1.clone(), Key::default());
        let legs = self
            .legs
            .get(&(pool.0.clone(), pool.1.clone(), id.to_owned()));
        for (key, report) in self.reports.range_mut(start..) {
            if key.0 != pool.0 || key.1 != pool.1 {
                break;
            }
            let Some(trades) = report.by_order.get(id) else {
                continue;
            };
            match check_order(accounts, &accounts[key], trades, legs) {
                Ok(rows) => {
                    report.receipts.extend(rows);
                    report.errors.remove(id);
                }
                Err(reason) => {
                    report.errors.insert(id.to_owned(), reason);
                }
            }
        }
    }
}

pub(super) enum Change<'a> {
    Trade(&'a str),
    Posting(&'a str),
    Order(&'a str),
}

impl View {
    pub(super) fn update_delivery(
        &mut self,
        origin: &str,
        account: &str,
        asset: &Asset,
        change: Change<'_>,
    ) {
        let Some(index) = self.deliveries.get_mut() else {
            return;
        };
        let pool = (
            origin.to_owned(),
            account.to_owned(),
            scoped_key(asset.id()),
        );
        let wallet = &self.accounts[&pool];
        let id = match change {
            Change::Trade(trade) => {
                if !wallet.physical_fills.contains_key(trade) {
                    return;
                }
                index.trade(&pool, wallet, trade);
                let Some(fill) = wallet.fills.get(trade) else {
                    return;
                };
                &fill.order_id
            }
            Change::Posting(posting) => {
                let Some(leg) = wallet.wallet_legs.get(posting) else {
                    return;
                };
                index.leg(&pool, posting, leg);
                &leg.order_id
            }
            Change::Order(id) => id,
        };
        index.refresh(&self.accounts, &pool, id);
    }

    pub(super) fn delivery_receipts(
        &self,
        quote: &AccountLedger,
    ) -> Result<Option<&Receipts>, &'static str> {
        if quote.physical_fills.is_empty() {
            return Ok(None);
        }
        let pool = (
            quote.origin.clone(),
            quote.account.clone(),
            scoped_key(quote.asset.id()),
        );
        if !self
            .accounts
            .get(&pool)
            .is_some_and(|stored| std::ptr::eq(stored, quote))
        {
            return Err("physical ledger belongs to a different view");
        }
        let index = self
            .deliveries
            .get_or_init(|| Deliveries::restore(&self.accounts));
        let report = index.reports.get(&pool).ok_or("missing physical fill")?;
        if !report.missing.is_empty() {
            return Err("missing physical fill");
        }
        if !quote.conflicts.is_empty() {
            return Err("conflicting wallet records");
        }
        for asset in &report.bases {
            let key = (pool.0.clone(), pool.1.clone(), asset.clone());
            let base = self.accounts.get(&key).ok_or("missing delivery wallet")?;
            if !base.conflicts.is_empty() {
                return Err("conflicting wallet records");
            }
        }
        if let Some((_, reason)) = report.errors.first_key_value() {
            return Err(reason);
        }
        Ok(Some(&report.receipts))
    }

    pub fn physical_delivery(
        &self,
        quote: &AccountLedger,
    ) -> Result<Vec<(u64, u64)>, &'static str> {
        Ok(self
            .delivery_receipts(quote)?
            .into_iter()
            .flat_map(|rows| rows.values().copied())
            .collect())
    }
}

// Matching is disjoint across order ids. A transfer cannot witness two
// fills, and no wallet can contain an unassigned leg of this order.
fn check_order(
    accounts: &BTreeMap<AccountKey, AccountLedger>,
    quote: &AccountLedger,
    trades: &BTreeSet<String>,
    legs: Option<&Legs>,
) -> Result<Receipts, &'static str> {
    let legs = legs.ok_or("missing physical transfer")?;
    let mut used = BTreeSet::new();
    let mut quantities = Vec::new();
    let mut receipts = Receipts::new();
    for trade in trades {
        let (asset, quote_sized) = &quote.physical_fills[trade];
        let base = accounts
            .get(&(
                quote.origin.clone(),
                quote.account.clone(),
                scoped_key(asset.id()),
            ))
            .ok_or("missing delivery wallet")?;
        let fill = quote.fills.get(trade).ok_or("missing physical fill")?;
        let order = quote
            .orders
            .get(&fill.order_id)
            .ok_or("missing physical order")?;
        if order.side != fill.side || order.listing != fill.listing {
            return Err("inconsistent physical order");
        }
        let Opt::Some { value } = spot_exchange(fill.side, &fill.qty, &Q::one(), &fill.price)
        else {
            return Err("invalid physical quantity");
        };
        let mut leg = |wallet: &AccountLedger, expected: Option<&Q>| {
            let mut candidates = legs
                .get(&scoped_key(wallet.asset.id()))
                .into_iter()
                .flatten()
                .filter(|id| matches_fill(&wallet.wallet_legs[*id], fill))
                .filter_map(|id| wallet.postings.get(id).map(|p| (id, p)))
                .filter(|(_, p)| expected.is_none_or(|amount| amount == &p.amount));
            let (id, posting) = candidates.next().ok_or("missing physical transfer")?;
            if candidates.next().is_some()
                || !used.insert((scoped_key(wallet.asset.id()), id.clone()))
            {
                return Err("ambiguous physical transfer");
            }
            Ok((posting.cut, posting.amount.clone()))
        };
        let (quote_cut, _) = leg(quote, Some(&value.quote))?;
        // A quote-sized execution reports the quote amount exactly.
        // Dividing it by price does not recover the last printed base
        // digit. Bind the actual delivery to the independent order total.
        let (base_cut, delivered) = leg(base, (!quote_sized).then_some(&value.base))?;
        if delivered.is_zero() || delivered.is_negative() != value.base.is_negative() {
            return Err("physical delivery direction");
        }
        quantities.push(match fill.side {
            Side::Buy => delivered,
            Side::Sell => delivered.neg(),
        });
        receipts.insert(trade.clone(), (quote_cut, base_cut));
    }
    let trade = trades.first().ok_or("missing physical fill")?;
    let order = &quote.orders[&quote.fills[trade].order_id];
    if order.filled.as_ref() != Some(&sum_postings(&quantities)) {
        return Err("physical delivery differs from order cumulative");
    }
    if used.len() != legs.values().map(BTreeSet::len).sum::<usize>() {
        return Err("unassigned physical transfer");
    }
    Ok(receipts)
}
