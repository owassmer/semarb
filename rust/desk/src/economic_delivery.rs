//! A signed exchange fixes the principal and ownership coordinates at
//! every depth level. Its account rate and any subsequent disposal are
//! separate inputs. The sealed lot and price never change to fit a wallet.
use super::*;
use crate::economic::{delivery_partition, order_spec, physical_threshold, shadow::Delivery};
use exact::amount::Rounding;
use exact::funding::spot_exchange;
use intake::admission::funding_basis;
use intake::forecast::{PublicDelivery, PublicOrder};

pub(in crate::economic) struct Exchange<'a> {
    view: &'a View,
    listing: view::Listing,
    pub(super) source: Delivery,
    opportunity: &'a Q,
    mode: LimitMode,
}

impl<'a> Exchange<'a> {
    pub fn bind(
        view: &'a View,
        id: &Agreement,
        public: &PublicDelivery,
        opportunity: &'a Q,
        mode: LimitMode,
    ) -> Result<Self, String> {
        let listing = view.listing(id).ok_or("retired physical listing")?;
        let source = crate::economic::shadow::delivery(view, &listing)?
            .ok_or("absent delivery agreement")?;
        if &source.public(&scoped_key(id.id())) != public
            || quote_asset(&listing).as_ref() != Some(&source.exchange.quote)
        {
            return Err("physical issuance and governing terms disagree".into());
        }
        Ok(Self {
            view,
            listing,
            source,
            opportunity,
            mode,
        })
    }

    fn threshold(
        &self,
        terms: &ResolvedVenueTerms,
        side: Side,
        qty: &Q,
        limit: &Q,
    ) -> Result<Value, String> {
        let d = &self.source;
        if !terms.term_ids_used.contains(&d.term_id)
            || terms.origin != d.origin
            || terms.least_fill != d.lot
            || terms.price_tick != d.tick
        {
            return Err("account terms disagree with registered delivery".into());
        }
        physical_threshold(terms, &d.exchange, side, qty, limit, self.opportunity, self.mode)
    }

    pub(super) fn minimum(&self, order: &PublicOrder) -> Result<Q, String> {
        let conditions =
            view::terms::OrderConditions::read(&self.listing, &self.source.exchange.units)?;
        let lot = &self.source.lot;
        let range = conditions.lots(lot, &number(&order.limit)?, &number(&order.quantity)?)?;
        if !range.contains(&range.last) {
            return Err("no admissible delivery size at this limit".into());
        }
        Ok(range.first.mul(&lot.to_q()))
    }

    fn account(
        &self,
        ledger: &view::AccountLedger,
        side: Side,
        qty: &Q,
        limit: &Q,
    ) -> Result<Value, String> {
        let d = &self.source;
        let at = self.view.current_utc().ok_or("missing delivery time")?;
        let terms = crate::decide::venue_terms_at(
            self.view,
            &d.origin,
            &ledger.account,
            &self.listing,
            &at,
        )?;
        let mut row = self.threshold(&terms, side, qty, limit)?;
        let cash = spendable(self.view, ledger)?;
        let partition = delivery_partition(
            &terms,
            &d.exchange,
            &order_spec(&terms, side, qty, limit),
            self.mode,
        )?;
        row["available_quote"] = json!(qs(&cash));
        row["quote_shortfall"] = json!(qs(&partition.reserve.quote.sub(&cash).max(&Q::zero())));
        row["quote_attestation"] = json!(ledger.attested_cut);
        row["terms"] = json!(crate::economic::funding_terms(&terms, self.mode)?);
        let wallet = funding_basis(self.view, &d.exchange.base).and_then(|ledgers| {
            let base = ledgers
                .into_iter()
                .find(|l| l.origin == d.origin && l.account == ledger.account)
                .ok_or("missing independently covered delivery wallet")?;
            spendable(self.view, base)
        });
        match wallet {
            Ok(amount) => {
                row["available_base"] = json!(qs(&amount));
                row["base_shortfall"] =
                    json!(qs(&partition.reserve.base.sub(&amount).max(&Q::zero())));
            }
            Err(e) => row["base_requirement"] = json!(e),
        }
        Ok(row)
    }

    pub fn point(&self, order: &PublicOrder, qty: &Q) -> Result<Value, String> {
        let d = &self.source;
        let x = &d.exchange;
        let limit = number(&order.limit)?;
        let side = if order.buy { Side::Buy } else { Side::Sell };
        if order.origin != d.origin
            || (!order.buy && !d.admits_sell)
            || Rounding::Down.apply(&d.tick, &limit) != limit
            || !limit.is_positive()
            || !qty.is_positive()
            || number(&order.quantity)?.sub(qty).is_negative()
        {
            return Err("foreign or inadmissible physical ticket".into());
        }
        let conditions = view::terms::OrderConditions::read(&self.listing, &x.units)?;
        conditions.limit_mode(self.mode.post_only, self.mode.immediate())?;
        conditions.check_limit(&d.lot, &limit, qty)?;
        let lots = opt(least_fills(qty, &d.lot), "off-grid exchange quantity")?;
        let movement = opt(
            spot_exchange(side, qty, &x.units, &limit),
            "invalid physical principal",
        )?;
        let raw = self.opportunity.sub(&movement.quote);
        let boundary = if order.buy {
            json!({"returned_quote_net_of_all_charges_strictly_above":qs(&raw),
                "net_quote_per_delivered_unit_strictly_above":qs(
                    &proposer::qmath::q_div(&raw, &movement.base).map_err(|e| e.to_string())?)})
        } else {
            json!({"forgone_holding_plus_all_charges_strictly_below":qs(&raw.neg()),
                "requires":"owned lot, cost basis and a bound on the value of keeping it"})
        };
        let mut row = json!({"quantity":qs(qty),"lot":qs(&d.lot.to_q()),"lots":qs(&lots),
            "book":order.book_seq,"buy":order.buy,"limit":qs(&limit),"tick":qs(&d.tick.to_q()),
            "base":scoped_key(x.base.id()),"quote":scoped_key(x.quote.id()),
            "charge_asset":scoped_key(x.fee_asset.id()),"base_change":qs(&movement.base),
            "gross_quote_change":qs(&movement.quote),"at_limit_full_recovery":boundary});
        let at = self.view.current_utc().ok_or("missing delivery time")?;
        let public = crate::decide::venue_terms_at(self.view, &d.origin, "", &self.listing, &at)
            .map_err(str::to_owned)
            .and_then(|t| self.threshold(&t, side, qty, &limit));
        match public {
            Ok(value) => row["public_reserve"] = value,
            Err(reason) => row["public_rate_requirement"] = json!(reason),
        }
        let mut rates = Vec::new();
        match funding_basis(self.view, &x.quote) {
            Err(reason) => row["funding_requirement"] = json!(reason),
            Ok(ledgers) => {
                for ledger in ledgers.into_iter().filter(|l| l.origin == d.origin) {
                    rates.push(match self.account(ledger, side, qty, &limit) {
                        Ok(price) => price,
                        Err(error) => {
                            json!({"quote_attestation":ledger.attested_cut,"requires":error})
                        }
                    });
                }
                if rates.is_empty() {
                    row["funding_requirement"] =
                        json!("independently funded native account at this venue");
                }
            }
        }
        row["account_reserves"] = json!(rates);
        Ok(row)
    }
}
