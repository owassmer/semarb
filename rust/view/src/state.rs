//! The canonical idiomatic `std` `View` folded deterministically from `Event`s.
//!
//! Live and replay run the identical `View::apply` transition, producing identical state to the
//! bit. All exact-rational financial checks delegate to `#![no_std]` `exact::{cumulative, fees,
//! funding}`.

use std::collections::BTreeMap;

use exact::cumulative::{cumulative, Cumulative};
use exact::fees::{reconcile_cash, CashCheck};
use exact::funding::{check_loss_room, funded, Funded, LossRoom};
use exact::instant::UtcInstant;
use exact::name::{Agreement, Asset, Party, Quantity, Source};
use exact::num::{Mag, Q};
use exact::opt::Opt;
use exact::schema::{BookExtent, BookLevel, FixBasis, Leg, Param, ParamValue, Side, SourceVersion};
use exact::unit::UnitSpec;

use crate::event::{scoped_key, Event, Stamp};

/// Canonical `BTreeMap` key for any `exact::name::Scoped` identifier `(registry, code)`.
pub type Key = (Vec<u8>, Vec<u8>);

/// Canonical account-asset key `(origin, account_id, asset_key)`.
pub type AccountKey = (String, String, Key);

/// Missing obligation tracked explicitly on a listing or source (never defaulted away).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Wanted {
    Terms,
    SourceVersion,
    Book,
    Balance,
}

/// One declared listing in the world view.
#[derive(Clone)]
pub struct Listing {
    pub agreement: Agreement,
    pub constituting_source: Source,
    pub params: Vec<Param>,
    pub legs: Vec<Leg>,
    pub records: Vec<Mag>,
    pub owed: Vec<Wanted>,
}

/// Current resting order book for one listing (deduplicated across redundant venue sockets by
/// sequence number and invalidated on operator maintenance).
#[derive(Clone)]
pub struct Book {
    pub origin: String,
    pub listing: Agreement,
    pub extent: BookExtent,
    /// Bids keyed by exact price bytes (`Vec<u8>` key → `(price, qty)`), keeping only positive qty.
    pub bids: Vec<BookLevel>,
    pub asks: Vec<BookLevel>,
    pub last_sequence: Option<u64>,
    pub epoch: u64,
    pub updated_at: Stamp,
    pub cut: u64,
}

impl Book {
    fn apply_delta(&mut self, side: Side, price: &Q, delta_qty: &Q) {
        let levels = match side {
            Side::Buy => &mut self.bids,
            Side::Sell => &mut self.asks,
        };
        if let Some(pos) = levels.iter().position(|lvl| &lvl.price == price) {
            let next = levels[pos].qty.add(delta_qty);
            if next.is_zero() || next.is_negative() {
                levels.remove(pos);
            } else {
                levels[pos].qty = next;
            }
        } else if !delta_qty.is_zero() && !delta_qty.is_negative() {
            levels.push(BookLevel {
                price: price.clone(),
                qty: delta_qty.clone(),
            });
        }
    }
}

/// Official payout determination / settlement fix for a listing.
#[derive(Clone)]
pub struct PayoutFix {
    pub listing: Agreement,
    pub value: Q,
    pub unit: UnitSpec,
    pub basis: Option<FixBasis>,
    pub label: String,
    pub preliminary: bool,
    pub record: Mag,
    pub stamp: Stamp,
}

/// Latest external measurement or index tick from a publisher.
#[derive(Clone)]
pub struct ReportState {
    pub party: Party,
    pub quantity: Quantity,
    pub period: String,
    pub value: Q,
    pub unit: UnitSpec,
    pub valid_at: Option<UtcInstant>,
    pub stamp: Stamp,
    pub cut: u64,
}

/// One deduplicated confirmed execution fill.
#[derive(Clone)]
pub struct FillRecord {
    pub trade_id: String,
    pub order_id: String,
    pub listing: Agreement,
    pub side: Side,
    pub price: Q,
    pub qty: Q,
    pub fee: Q,
    pub cut: u64,
}

/// Authoritative venue state for one order.
#[derive(Clone)]
pub struct OrderRecord {
    pub order_id: String,
    pub client_order_id: String,
    pub listing: Agreement,
    pub side: Side,
    pub limit: Q,
    pub qty: Q,
    pub filled: Q,
    pub terminal: bool,
    pub status: String,
    pub cut: u64,
}

/// Complete reconciled ledger for one `(origin, account, asset)`.
#[derive(Clone)]
pub struct AccountLedger {
    pub origin: String,
    pub account: String,
    pub asset: Asset,
    pub opening_balance: Q,
    pub postings: BTreeMap<String, Q>,
    pub fills: BTreeMap<String, FillRecord>,
    pub orders: BTreeMap<String, OrderRecord>,
    pub attested_balance: Option<Q>,
    pub attested_available: Option<Q>,
    pub attested_hold: Option<Q>,
}

impl AccountLedger {
    fn new(origin: String, account: String, asset: Asset) -> Self {
        Self {
            origin,
            account,
            asset,
            opening_balance: Q::zero(),
            postings: BTreeMap::new(),
            fills: BTreeMap::new(),
            orders: BTreeMap::new(),
            attested_balance: None,
            attested_available: None,
            attested_hold: None,
        }
    }

    /// Exact cash conservation check (`opening + sum(postings) == attested_balance`) via `exact::fees`.
    pub fn reconcile(&self) -> Option<CashCheck> {
        let attested = self.attested_balance.as_ref()?;
        let amounts: Vec<Q> = self.postings.values().cloned().collect();
        Some(reconcile_cash(&self.opening_balance, &amounts, attested))
    }

    /// Exact cumulative fill-quantity consistency check for one order via `exact::cumulative`.
    pub fn check_order_cumulative(&self, order_id: &str) -> Cumulative {
        let Some(order) = self.orders.get(order_id) else {
            return Cumulative::Unshown;
        };
        let fill_qtys: Vec<Q> = self
            .fills
            .values()
            .filter(|f| f.order_id == order_id)
            .map(|f| f.qty.clone())
            .collect();
        cumulative(
            &Opt::Some {
                value: order.filled.clone(),
            },
            order.terminal,
            &fill_qtys,
        )
    }
}

/// Host-served version state of an issuer source document (for System One corpus closure).
#[derive(Clone, PartialEq, Eq)]
pub enum Served {
    Known {
        version: SourceVersion,
        record: Mag,
    },
    Owed,
    Disputed,
}

/// Operator authorization word governing live trading exposure.
#[derive(Clone)]
pub struct WordState {
    pub bound_asset: Asset,
    pub bound_loss: Q,
    pub acting: Vec<String>,
}

/// Active worst-case cash & loss reserve held against an open/unproven submitted order.
#[derive(Clone)]
pub struct Reserve {
    pub client_order_id: String,
    pub origin: String,
    pub account: String,
    pub asset: Asset,
    pub worst_debit: Q,
    pub worst_loss: Q,
}

/// Durable prospective forecast recorded strictly before settlement.
#[derive(Clone)]
pub struct ForecastRecord {
    pub cut: u64,
    pub listing: Agreement,
    pub probabilities: Vec<Q>,
    pub stamp: Stamp,
}

/// One canonical world view folded from events.
#[derive(Default, Clone)]
pub struct View {
    cut: u64,
    last_stamp: Option<Stamp>,
    listings: BTreeMap<Key, Listing>,
    agreements: BTreeMap<Key, Vec<Param>>,
    books: BTreeMap<Key, Book>,
    origin_epoch: BTreeMap<String, u64>,
    payout_fixes: BTreeMap<Key, PayoutFix>,
    reports: BTreeMap<(Key, Key), ReportState>,
    accounts: BTreeMap<AccountKey, AccountLedger>,
    served: BTreeMap<Key, Served>,
    word: Option<WordState>,
    open_reserves: BTreeMap<String, Reserve>,
    forecasts: Vec<ForecastRecord>,
}

impl View {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn cut(&self) -> Mag {
        Mag::from_u64(self.cut)
    }

    pub fn cut_u64(&self) -> u64 {
        self.cut
    }

    pub fn last_stamp(&self) -> Option<Stamp> {
        self.last_stamp
    }

    /// Advance the cut and timestamp for a record that carries no domain events.
    pub fn advance(&mut self, cut: u64, stamp: Stamp) {
        if cut >= self.cut {
            self.cut = cut + 1;
        }
        self.last_stamp = Some(stamp);
    }

    /// Set a documented opening balance for a historical account tie-out window (e.g. Kalshi's
    /// $100.31 opening balance from the 2026-12-03 bankroll record).
    pub fn set_opening_balance(
        &mut self,
        origin: &str,
        account: &str,
        asset: Asset,
        opening: Q,
    ) {
        let key = (origin.to_owned(), account.to_owned(), scoped_key(asset.id()));
        let ledger = self
            .accounts
            .entry(key)
            .or_insert_with(|| AccountLedger::new(origin.to_owned(), account.to_owned(), asset));
        ledger.opening_balance = opening;
    }

    /// Apply one canonical domain `Event` at `cut` and `stamp`.
    pub fn apply(&mut self, cut: u64, stamp: Stamp, event: &Event) {
        if cut >= self.cut {
            self.cut = cut + 1;
        }
        self.last_stamp = Some(stamp);
        let rec_mag = Mag::from_u64(cut);

        match event {
            Event::ListingDeclared {
                listing,
                constituting_source,
                params,
                legs,
            } => {
                let key = scoped_key(listing.id());
                match self.listings.get_mut(&key) {
                    Some(existing) => {
                        existing.constituting_source = constituting_source.clone();
                        for p in params {
                            if let Some(slot) = existing
                                .params
                                .iter_mut()
                                .find(|old| old.quantity == p.quantity)
                            {
                                slot.value = p.value.clone();
                            } else {
                                existing.params.push(p.clone());
                            }
                        }
                        if !legs.is_empty() {
                            existing.legs = legs.clone();
                        }
                        existing.records.push(rec_mag);
                    }
                    None => {
                        self.listings.insert(
                            key,
                            Listing {
                                agreement: listing.clone(),
                                constituting_source: constituting_source.clone(),
                                params: params.clone(),
                                legs: legs.clone(),
                                records: vec![rec_mag],
                                owed: vec![Wanted::Terms],
                            },
                        );
                    }
                }
            }
            Event::AgreementTerms { agreement, params } => {
                let key = scoped_key(agreement.id());
                let entry = self.agreements.entry(key).or_default();
                for p in params {
                    if let Some(slot) = entry.iter_mut().find(|old| old.quantity == p.quantity) {
                        slot.value = p.value.clone();
                    } else {
                        entry.push(p.clone());
                    }
                }
            }
            Event::BookSnapshot {
                origin,
                listing,
                extent,
                bids,
                asks,
                sequence,
            } => {
                let key = scoped_key(listing.id());
                let epoch = self.epoch_of(origin);
                let accept = match self.books.get(&key) {
                    Some(cur) if cur.epoch == epoch => match (cur.last_sequence, *sequence) {
                        (Some(old), Some(new)) => new >= old,
                        _ => true,
                    },
                    _ => true,
                };
                if accept {
                    self.books.insert(
                        key,
                        Book {
                            origin: origin.clone(),
                            listing: listing.clone(),
                            extent: *extent,
                            bids: bids.clone(),
                            asks: asks.clone(),
                            last_sequence: *sequence,
                            epoch,
                            updated_at: stamp,
                            cut,
                        },
                    );
                }
            }
            Event::BookDelta {
                origin,
                listing,
                side,
                price,
                delta_qty,
                sequence,
            } => {
                let key = scoped_key(listing.id());
                let epoch = self.epoch_of(origin);
                if let Some(book) = self.books.get_mut(&key) {
                    if book.epoch == epoch {
                        let accept = match (book.last_sequence, *sequence) {
                            (Some(old), Some(new)) => new > old,
                            _ => true,
                        };
                        if accept {
                            book.apply_delta(*side, price, delta_qty);
                            if sequence.is_some() {
                                book.last_sequence = *sequence;
                            }
                            book.updated_at = stamp;
                            book.cut = cut;
                        }
                    }
                }
            }
            Event::TradePrint { .. } => {}
            Event::Determination {
                listing,
                value,
                unit,
                basis,
                label,
                preliminary,
            } => {
                let key = scoped_key(listing.id());
                self.payout_fixes.insert(
                    key,
                    PayoutFix {
                        listing: listing.clone(),
                        value: value.clone(),
                        unit: unit.clone(),
                        basis: *basis,
                        label: label.clone(),
                        preliminary: *preliminary,
                        record: rec_mag,
                        stamp,
                    },
                );
            }
            Event::Report {
                party,
                quantity,
                period,
                value,
                unit,
                valid_at,
            } => {
                let key = (scoped_key(party.id()), scoped_key(quantity.id()));
                self.reports.insert(
                    key,
                    ReportState {
                        party: party.clone(),
                        quantity: quantity.clone(),
                        period: period.clone(),
                        value: value.clone(),
                        unit: unit.clone(),
                        valid_at: valid_at.clone(),
                        stamp,
                        cut,
                    },
                );
            }
            Event::BalanceAttested {
                origin,
                account,
                asset,
                balance,
                available,
                hold,
            } => {
                let key = (origin.clone(), account.clone(), scoped_key(asset.id()));
                let ledger = self.accounts.entry(key).or_insert_with(|| {
                    AccountLedger::new(origin.clone(), account.clone(), asset.clone())
                });
                ledger.attested_balance = Some(balance.clone());
                ledger.attested_available = Some(available.clone());
                ledger.attested_hold = Some(hold.clone());
            }
            Event::CashPosting {
                origin,
                account,
                asset,
                posting_id,
                amount,
                ..
            } => {
                let key = (origin.clone(), account.clone(), scoped_key(asset.id()));
                let ledger = self.accounts.entry(key).or_insert_with(|| {
                    AccountLedger::new(origin.clone(), account.clone(), asset.clone())
                });
                // Idempotent by keeper posting_id (deduplicates across paginated re-reads).
                ledger
                    .postings
                    .entry(posting_id.clone())
                    .or_insert_with(|| amount.clone());
            }
            Event::Fill {
                origin,
                account,
                listing,
                order_id,
                trade_id,
                side,
                price,
                qty,
                fee,
            } => {
                let usd = Asset::of(exact::name::Scoped::of(b"asset", b"USD"));
                let key = (origin.clone(), account.clone(), scoped_key(usd.id()));
                let ledger = self
                    .accounts
                    .entry(key)
                    .or_insert_with(|| AccountLedger::new(origin.clone(), account.clone(), usd));
                ledger
                    .fills
                    .entry(trade_id.clone())
                    .or_insert_with(|| FillRecord {
                        trade_id: trade_id.clone(),
                        order_id: order_id.clone(),
                        listing: listing.clone(),
                        side: *side,
                        price: price.clone(),
                        qty: qty.clone(),
                        fee: fee.clone(),
                        cut,
                    });
            }
            Event::OrderState {
                origin,
                account,
                listing,
                order_id,
                client_order_id,
                side,
                limit,
                qty,
                filled,
                terminal,
                status,
            } => {
                let usd = Asset::of(exact::name::Scoped::of(b"asset", b"USD"));
                let key = (origin.clone(), account.clone(), scoped_key(usd.id()));
                let ledger = self
                    .accounts
                    .entry(key)
                    .or_insert_with(|| AccountLedger::new(origin.clone(), account.clone(), usd));
                ledger.orders.insert(
                    order_id.clone(),
                    OrderRecord {
                        order_id: order_id.clone(),
                        client_order_id: client_order_id.clone(),
                        listing: listing.clone(),
                        side: *side,
                        limit: limit.clone(),
                        qty: qty.clone(),
                        filled: filled.clone(),
                        terminal: *terminal,
                        status: status.clone(),
                        cut,
                    },
                );
                if *terminal && !client_order_id.is_empty() {
                    self.open_reserves.remove(client_order_id);
                }
            }
            Event::SourceServed { source, digest } => {
                let key = scoped_key(source.id());
                let next_ver = SourceVersion {
                    source: source.clone(),
                    digest: digest.clone(),
                };
                self.served.insert(
                    key,
                    Served::Known {
                        version: next_ver,
                        record: rec_mag,
                    },
                );
            }
            Event::Maintenance { origin, active } => {
                if *active {
                    let epoch = self.origin_epoch.entry(origin.clone()).or_insert(0);
                    *epoch = epoch.checked_add(1).expect("epoch overflow");
                    self.books.retain(|_, b| &b.origin != origin);
                }
            }
            Event::WordStated {
                bound_asset,
                bound_loss,
                acting,
            } => {
                self.word = Some(WordState {
                    bound_asset: bound_asset.clone(),
                    bound_loss: bound_loss.clone(),
                    acting: acting.clone(),
                });
            }
            Event::OrderSubmitted {
                client_order_id,
                origin,
                account,
                asset,
                worst_debit,
                worst_loss,
            } => {
                self.open_reserves.insert(
                    client_order_id.clone(),
                    Reserve {
                        client_order_id: client_order_id.clone(),
                        origin: origin.clone(),
                        account: account.clone(),
                        asset: asset.clone(),
                        worst_debit: worst_debit.clone(),
                        worst_loss: worst_loss.clone(),
                    },
                );
            }
            Event::OrderDispatched {
                client_order_id,
                sent,
            } => {
                if !*sent {
                    self.open_reserves.remove(client_order_id);
                }
            }
            Event::ForecastIssued {
                cut: issued_cut,
                listing,
                probabilities,
            } => {
                self.forecasts.push(ForecastRecord {
                    cut: *issued_cut,
                    listing: listing.clone(),
                    probabilities: probabilities.clone(),
                    stamp,
                });
            }
        }
    }

    fn resolved_listing(&self, raw: &Listing) -> Listing {
        let mut out = raw.clone();
        let mut owed = Vec::new();
        let mut queue: Vec<Agreement> = Vec::new();
        for p in &raw.params {
            if let ParamValue::Agreement { agreement } = &p.value {
                queue.push(agreement.clone());
            }
        }
        let mut visited: Vec<Key> = vec![scoped_key(raw.agreement.id())];
        while let Some(parent) = queue.pop() {
            let pk = scoped_key(parent.id());
            if visited.iter().any(|k| k == &pk) {
                continue;
            }
            visited.push(pk.clone());
            match self.agreements.get(&pk) {
                Some(parent_params) => {
                    for p in parent_params {
                        if let ParamValue::Agreement { agreement } = &p.value {
                            queue.push(agreement.clone());
                        }
                        if !out.params.iter().any(|old| old.quantity == p.quantity) {
                            out.params.push(p.clone());
                        }
                    }
                }
                None => {
                    if !owed.contains(&Wanted::Terms) {
                        owed.push(Wanted::Terms);
                    }
                }
            }
        }
        out.owed = owed;
        out
    }

    pub fn listings(&self) -> Vec<Listing> {
        self.listings
            .values()
            .map(|l| self.resolved_listing(l))
            .collect()
    }

    pub fn listing(&self, agreement: &Agreement) -> Option<Listing> {
        self.listings
            .get(&scoped_key(agreement.id()))
            .map(|l| self.resolved_listing(l))
    }

    pub fn books(&self) -> &BTreeMap<Key, Book> {
        &self.books
    }

    pub fn book(&self, agreement: &Agreement) -> Option<&Book> {
        self.books.get(&scoped_key(agreement.id()))
    }

    pub fn payout_fix(&self, agreement: &Agreement) -> Option<&PayoutFix> {
        self.payout_fixes.get(&scoped_key(agreement.id()))
    }

    pub fn payout_fixes(&self) -> &BTreeMap<Key, PayoutFix> {
        &self.payout_fixes
    }

    pub fn reports(&self) -> &BTreeMap<(Key, Key), ReportState> {
        &self.reports
    }

    pub fn reports_of(&self, quantity: &Quantity) -> Vec<&ReportState> {
        let qk = scoped_key(quantity.id());
        self.reports
            .iter()
            .filter(|((_, rk), _)| *rk == qk)
            .map(|(_, state)| state)
            .collect()
    }

    pub fn accounts(&self) -> &BTreeMap<AccountKey, AccountLedger> {
        &self.accounts
    }

    pub fn account(&self, origin: &str, account: &str, asset: &Asset) -> Option<&AccountLedger> {
        self.accounts
            .get(&(origin.to_owned(), account.to_owned(), scoped_key(asset.id())))
    }

    pub fn served(&self, source: &Source) -> Served {
        match self.served.get(&scoped_key(source.id())) {
            Some(s) => s.clone(),
            None => Served::Owed,
        }
    }

    pub fn word(&self) -> Option<&WordState> {
        self.word.as_ref()
    }

    pub fn forecasts(&self) -> &[ForecastRecord] {
        &self.forecasts
    }

    /// Exact buying-power funding check for a candidate order debit on `(origin, account, asset)`.
    pub fn check_funded(
        &self,
        origin: &str,
        account: &str,
        asset: &Asset,
        candidate_debit: &Q,
    ) -> Funded {
        let attested = match self.account(origin, account, asset) {
            Some(ledger) => match &ledger.attested_available {
                Some(avail) => Opt::Some {
                    value: avail.clone(),
                },
                None => Opt::None,
            },
            None => Opt::None,
        };
        let asset_key = scoped_key(asset.id());
        let reserves: Vec<Opt<Q>> = self
            .open_reserves
            .values()
            .filter(|r| {
                r.origin == origin && r.account == account && scoped_key(r.asset.id()) == asset_key
            })
            .map(|r| Opt::Some {
                value: r.worst_debit.clone(),
            })
            .collect();
        funded(
            &attested,
            &reserves,
            &Opt::Some {
                value: candidate_debit.clone(),
            },
        )
    }

    /// Exact operator `--word` worst-case loss room check across all acting origins.
    pub fn check_loss_room(&self, origin: &str, candidate_worst_loss: &Q) -> Option<LossRoom> {
        let word = self.word.as_ref()?;
        if !word.acting.iter().any(|o| o == origin) {
            return None;
        }
        let mut committed = Q::zero();
        for reserve in self.open_reserves.values() {
            committed = committed.add(&reserve.worst_loss);
        }
        Some(check_loss_room(
            &word.bound_loss,
            &committed,
            candidate_worst_loss,
        ))
    }
    fn epoch_of(&self, origin: &str) -> u64 {
        if let Some(&epoch) = self.origin_epoch.get(origin) {
            epoch
        } else {
            0
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::name::Scoped;
    use exact::num::{PosMag, Sign};

    fn q(num: u64, den: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, num, PosMag::from_u64(den).expect("nonzero"))
    }

    #[test]
    fn view_reconciles_cash_books_maintenance_and_word_bounds() {
        let mut view = View::new();
        let usd = Asset::of(Scoped::of(b"asset", b"USD"));
        let listing = Agreement::of(Scoped::of(b"kalshi", b"KXTEST-1"));
        let stamp = Stamp {
            wall_ns: 1_000,
            monotonic_ns: 100,
        };

        view.apply(
            0,
            stamp,
            &Event::BalanceAttested {
                origin: "kalshi".to_owned(),
                account: "acct".to_owned(),
                asset: usd.clone(),
                balance: q(226911, 10_000),
                available: q(226911, 10_000),
                hold: Q::zero(),
            },
        );
        view.set_opening_balance("kalshi", "acct", usd.clone(), q(10031, 100));
        view.apply(
            1,
            stamp,
            &Event::CashPosting {
                origin: "kalshi".to_owned(),
                account: "acct".to_owned(),
                asset: usd.clone(),
                posting_id: "p1".to_owned(),
                amount: q(776189, 10_000).neg(),
                kind: "net".to_owned(),
                effective_at: None,
            },
        );
        let ledger = view.account("kalshi", "acct", &usd).expect("ledger");
        assert!(matches!(
            ledger.reconcile(),
            Some(CashCheck::Reconciled { postings: 1, .. })
        ));

        // Book snapshot + delta + maintenance invalidation
        view.apply(
            2,
            stamp,
            &Event::BookSnapshot {
                origin: "kalshi".to_owned(),
                listing: listing.clone(),
                extent: BookExtent::Full,
                bids: vec![BookLevel {
                    price: q(45, 100),
                    qty: Q::from_u64(10),
                }],
                asks: vec![],
                sequence: Some(5),
            },
        );
        view.apply(
            3,
            stamp,
            &Event::BookDelta {
                origin: "kalshi".to_owned(),
                listing: listing.clone(),
                side: Side::Buy,
                price: q(45, 100),
                delta_qty: Q::from_u64(4),
                sequence: Some(6),
            },
        );
        assert!(view.book(&listing).expect("book").bids[0].qty == Q::from_u64(14));
        view.apply(
            4,
            stamp,
            &Event::Maintenance {
                origin: "kalshi".to_owned(),
                active: true,
            },
        );
        assert!(view.book(&listing).is_none());

        // Word loss room & funding admission
        view.apply(
            5,
            stamp,
            &Event::WordStated {
                bound_asset: usd.clone(),
                bound_loss: Q::from_u64(50),
                acting: vec!["kalshi".to_owned()],
            },
        );
        assert!(matches!(
            view.check_funded("kalshi", "acct", &usd, &Q::from_u64(10)),
            Funded::Admits { .. }
        ));
        assert!(matches!(
            view.check_loss_room("kalshi", &Q::from_u64(50)),
            Some(LossRoom::Within { .. })
        ));
        assert!(matches!(
            view.check_loss_room("kalshi", &Q::from_u64(51)),
            Some(LossRoom::Exceeded { .. })
        ));
    }
}
