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

impl View {
    /// Check both wallet postings against the execution and the final
    /// order. Return only native receipt coordinates. No spend authority
    /// follows from this match alone.
    pub fn physical_delivery(
        &self,
        quote: &AccountLedger,
    ) -> Result<Vec<(u64, u64)>, &'static str> {
        if quote.physical_fills.is_empty() {
            return Ok(Vec::new());
        }
        let mut used = BTreeSet::new();
        let mut orders = BTreeMap::<&str, Vec<Q>>::new();
        let mut receipts = Vec::new();
        for (trade, (asset, quote_sized)) in &quote.physical_fills {
            let base = self
                .account(&quote.origin, &quote.account, asset)
                .ok_or("missing delivery wallet")?;
            if !base.conflicts.is_empty() || !quote.conflicts.is_empty() {
                return Err("conflicting wallet records");
            }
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
                let mut candidates = wallet
                    .wallet_legs
                    .iter()
                    .filter(|(_, leg)| matches_fill(leg, fill))
                    .filter_map(|(id, _)| wallet.postings.get(id).map(|p| (id, p)))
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
            orders
                .entry(&fill.order_id)
                .or_default()
                .push(match fill.side {
                    Side::Buy => delivered,
                    Side::Sell => delivered.neg(),
                });
            receipts.push((quote_cut, base_cut));
        }
        for (id, delivered) in &orders {
            let order = &quote.orders[*id];
            if order.filled.as_ref() != Some(&sum_postings(delivered)) {
                return Err("physical delivery differs from order cumulative");
            }
        }
        for wallet in self
            .accounts
            .values()
            .filter(|l| l.origin == quote.origin && l.account == quote.account)
        {
            for (id, leg) in &wallet.wallet_legs {
                if orders.contains_key(leg.order_id.as_str())
                    && !used.contains(&(scoped_key(wallet.asset.id()), id.clone()))
                {
                    return Err("unassigned physical transfer");
                }
            }
        }
        Ok(receipts)
    }

    /// History can arrive after the word. An earlier, paid spot purchase
    /// can leave positive inventory. Keep it in its native wallet. It is
    /// neither a new draw nor a credit against the shared loss bound.
    pub(super) fn preword_physical_orders<'a>(
        &self,
        quote: &'a AccountLedger,
        start: &Int,
    ) -> BTreeSet<&'a str> {
        let mut prior = BTreeSet::new();
        if quote.physical_fills.is_empty()
            || self.physical_delivery(quote).is_err()
            || !conservation_admits(&self.check_inception_cash(quote))
        {
            return prior;
        }
        let before = |wallet: &AccountLedger, order: &str| {
            wallet
                .wallet_legs
                .iter()
                .filter(|(_, leg)| leg.order_id == order)
                .all(|(id, _)| {
                    wallet.postings.get(id).is_some_and(|post| {
                        post.effective_at
                            .as_ref()
                            .is_some_and(|t| matches!(t.ticks_ns().compare(start), Cmp::Less))
                            && conservation_admits(&self.check_recorded_posting(
                                wallet,
                                id,
                                &post.amount,
                            ))
                    })
                })
        };
        for (id, order) in &quote.orders {
            if !order.terminal || !before(quote, id) {
                continue;
            }
            let mut fills = quote
                .fills
                .values()
                .filter(|f| &f.order_id == id)
                .peekable();
            if fills.peek().is_some()
                && fills.all(|fill| {
                    let Some((asset, _)) = quote.physical_fills.get(&fill.trade_id) else {
                        return false;
                    };
                    let Some(wallet) = self.account(&quote.origin, &quote.account, asset) else {
                        return false;
                    };
                    let mut commissions = quote.posting_inputs.iter().filter(|(_, input)| {
                        input.order_id.as_ref() == Some(id) && input.record_id == fill.trade_id
                    });
                    let Some((fee, input)) = commissions.next() else {
                        return false;
                    };
                    commissions.next().is_none()
                        && quote.postings.get(fee).is_some_and(|p| {
                            p.kind == "commission"
                                && p.amount == fill.fee.neg()
                                && p.effective_at == input.effective_at
                                && p.effective_at.as_ref().is_some_and(|t| {
                                    matches!(t.ticks_ns().compare(start), Cmp::Less)
                                })
                        })
                        && wallet
                            .attested_total_cash
                            .as_ref()
                            .is_some_and(|q| !q.is_negative())
                        && wallet.attested_available == wallet.attested_total_cash
                        && wallet.attested_hold.as_ref().is_some_and(Q::is_zero)
                        && self
                            .keeper_coverage(&quote.origin, &quote.account, asset)
                            .available
                            .is_some()
                        && before(wallet, id)
                        && conservation_admits(&self.check_pool_conservation(
                            &quote.origin,
                            &quote.account,
                            asset,
                        ))
                })
            {
                prior.insert(id.as_str());
            }
        }
        prior
    }
}
