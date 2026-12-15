//! Content-addressed decision menus at one cut: every venue-legal act on every coupled scope's
//! books, the scope's admissible worlds, its held claims and working orders, and the shared
//! displayed depth each act takes.
use super::{
    opposite,
    reward::Anchors,
    world::{BankrollState, ClaimEntry, ScopeFactor, WorldDomain},
    Course, Leg, Order, Position, Posting, Resolution,
};
use crate::markout::{cash::Venue, field, Fold, Sha256};
use exact::{
    amount::Rounding,
    funding::least_fills,
    funding::{transfer::Conversion, LotRange},
    liquidity::RouteUse,
    name::Agreement,
    num::{Cmp, PosMag, PosQ, Q},
    opt::Opt,
    schema::ParamValue,
    schema::{BookLevel, Side},
};
use intake::{admission::LimitMode, order_wire::format_ratio};
use proposer::growth::conversion::{separate_conversions, size_circuit, Arc as ConvArc};
use reading::outcome::{Compiler, Settlement};
use reading::semantic::egraph::{Allowed, ClaimKey, LoweredJointRelation, NormativeOutcome};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::{Arc, OnceLock},
};
use view::Stamp;
use view::{
    liquidity::{PortfolioInventory, NativeRouteKey, OrderReach},
    scoped_key, Folded, Key, LifecycleKind, TermRole, View,
};

mod admission;
mod books;
mod directory;
mod plan;
mod scope;
pub use books::{BookChanges, BookIndex, MenuDelta, MenuState};

pub const MENU_VERSION: u64 = 2;
pub type MenuId = [u8; 32];
pub type AlternativeId = [u8; 32];

/// Every act kind a menu offers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ActKind {
    Hold,
    Take,
    PassiveQuote,
    CancelOrder,
    UnwindPosition,
    CoupledBasket,
    ConversionCircuit,
    RfqQuote,
}

impl ActKind {
    fn tag(self) -> u8 {
        match self {
            Self::Hold => 0,
            Self::Take => 1,
            // classified(wire_fact): stable enum tags 2..=6 for content-addressed AlternativeId
            Self::PassiveQuote => 2,
            // classified(wire_fact): stable enum tag 3 for CancelOrder
            Self::CancelOrder => 3,
            // classified(wire_fact): stable enum tag 4 for UnwindPosition
            Self::UnwindPosition => 4,
            // classified(wire_fact): stable enum tag 5 for CoupledBasket
            Self::CoupledBasket => 5,
            // classified(wire_fact): stable enum tag 6 for ConversionCircuit
            Self::ConversionCircuit => 6,
            // classified(wire_fact): distinct tag for indivisible quotation rights.
            Self::RfqQuote => 7,
        }
    }
}

/// One act in a [`Menu`]: orders sent together. No orders is [`ActKind::Hold`].
#[derive(Clone)]
pub struct Alternative(Arc<Orders>);

/// Orders are shared between the issuing plan and successive frozen menus.
/// A quantity, price, role, lot or route edit detaches the entire bundle.
pub struct Orders {
    pub kind: ActKind,
    pub legs: Vec<Leg>,
    /// Least fill (`lot`) per leg in `legs`.
    pub lots: Vec<PosQ>,
    /// Shared-liquidity route consumptions for `exact::liquidity::check_shared_liquidity`.
    pub route_uses: Vec<RouteLadder>,
    id: OnceLock<AlternativeId>,
    compiled: Option<super::joint::CompiledOrder>,
}

impl Clone for Orders {
    fn clone(&self) -> Self {
        Self {
            kind: self.kind,
            legs: self.legs.clone(),
            lots: self.lots.clone(),
            route_uses: self.route_uses.clone(),
            id: OnceLock::new(),
            compiled: None,
        }
    }
}

impl std::ops::Deref for Alternative {
    type Target = Orders;

    fn deref(&self) -> &Orders {
        &self.0
    }
}

impl std::ops::DerefMut for Alternative {
    fn deref_mut(&mut self) -> &mut Orders {
        let orders = Arc::make_mut(&mut self.0);
        orders.id.take();
        orders.compiled = None;
        orders
    }
}

/// A working order of the bankroll, as the order it is.
#[derive(Clone)]
pub struct Working {
    /// Index into the bankroll's working orders.
    pub order: usize,
    pub leg: Leg,
}

fn at_limit(leg: &Leg, quantity: &Q) -> [BookLevel; 1] {
    [BookLevel {
        price: leg.limit.clone(),
        qty: quantity.clone(),
    }]
}

/// Worst-case postings over every liquidity role the order mode admits, for
/// `quantity` executed at `leg.limit` under `resolution`.
pub(crate) fn least_role_course(
    leg: &Leg,
    quantity: &Q,
    resolution: &Resolution,
) -> Result<(Vec<Posting>, Position), String> {
    let slices = at_limit(leg, quantity);
    let mut worst: Option<(Vec<Posting>, Position)> = None;
    for &role in leg.roles() {
        let outcome = leg.cash_resolved(&slices, role, resolution)?;
        worst = Some(match worst {
            None => (outcome.postings, outcome.position),
            Some((mut postings, position)) => {
                if position != outcome.position || postings.len() != outcome.postings.len() {
                    return Err("an order's roles leave different positions".into());
                }
                for (kept, other) in postings.iter_mut().zip(&outcome.postings) {
                    if kept.origin != other.origin
                        || kept.asset != other.asset
                        || kept.due != other.due
                    {
                        return Err("an order's roles post to different accounts".into());
                    }
                    kept.amount = kept.amount.min(&other.amount);
                }
                (postings, position)
            }
        });
    }
    worst.ok_or_else(|| "an order executes in some role".to_owned())
}

impl Alternative {
    pub fn hold() -> Self {
        Self(Arc::new(Orders {
            kind: ActKind::Hold,
            legs: Vec::new(),
            lots: Vec::new(),
            route_uses: Vec::new(),
            id: OnceLock::new(),
            compiled: None,
        }))
    }

    pub fn orders(
        kind: ActKind,
        legs: Vec<Leg>,
        lots: Vec<PosQ>,
        route_uses: Vec<RouteLadder>,
    ) -> Result<Self, String> {
        if legs.is_empty() {
            return Err("an act sends at least one order".into());
        }
        if legs.len() != lots.len() {
            return Err("legs and lots must have matching length".into());
        }
        for (leg, lot) in legs.iter().zip(&lots) {
            match least_fills(&leg.quantity, lot) {
                Opt::Some { .. } => {}
                Opt::None => return Err("order quantity off its least-fill grid".into()),
            }
        }
        let compiled = match legs.as_slice() {
            [leg] if leg.quote.is_none() && leg.account.is_some() && leg.settlement().is_some() =>
                Some(super::joint::CompiledOrder::default()),
            _ => None,
        };
        Ok(Self(Arc::new(Orders {
            kind, legs, lots, route_uses,
            id: OnceLock::new(),
            compiled,
        })))
    }

    pub fn id(&self) -> AlternativeId {
        *self.0.id.get_or_init(|| self.compute_id())
    }

    pub(super) fn compiled(&self) -> Option<&super::joint::CompiledOrder> {
        self.0.compiled.as_ref()
    }

    fn compute_id(&self) -> AlternativeId {
        let mut h = Sha256::new();
        h.update(b"semarb:alternative:v3");
        h.update([self.kind.tag()]);
        h.update(self.legs.len().to_le_bytes());
        for (leg, lot) in self.legs.iter().zip(&self.lots) {
            if let Some(plan) = &leg.quote {
                field(&mut h, plan.rfq_id.as_bytes());
                h.update(plan.rfq_cut.to_le_bytes());
                h.update(plan.observed.monotonic_ns.to_le_bytes());
            }
            field(&mut h, leg.origin.as_bytes());
            h.update([u8::from(leg.account.is_some())]);
            if let Some(account) = &leg.account {
                field(&mut h, account.as_bytes());
            }
            field(&mut h, &leg.listing.0);
            field(&mut h, &leg.listing.1);
            h.update([
                u8::from(leg.side == Side::Buy),
                u8::from(leg.mode.immediate()),
                u8::from(leg.mode.post_only),
                u8::from(leg.closing),
            ]);
            for q in [&leg.limit, &leg.quantity, &lot.to_q()] {
                field(&mut h, format_ratio(q).as_bytes());
            }
        }
        h.finalize()
    }
}

/// An immutable ordered batch carries a single identity through native
/// planning, admission, fill pricing and projection. Any edit detaches
/// weak references, even if the menu is the only remaining owner.
#[derive(Clone)]
pub struct Alternatives(Arc<Vec<Alternative>>, Arc<BatchMemo>);

#[derive(Default)]
struct BatchMemo {
    digest: OnceLock<[u8; 32]>,
    inputs: OnceLock<admission::InputGroups>,
}

pub(super) type BatchId = std::sync::Weak<Vec<Alternative>>;

impl From<Vec<Alternative>> for Alternatives {
    fn from(rows: Vec<Alternative>) -> Self {
        Self(Arc::new(rows), Arc::default())
    }
}

impl std::ops::Deref for Alternatives {
    type Target = Vec<Alternative>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl std::ops::DerefMut for Alternatives {
    fn deref_mut(&mut self) -> &mut Self::Target {
        if let Some(memo) = Arc::get_mut(&mut self.1) {
            memo.digest.take();
            memo.inputs.take();
        } else {
            self.1 = Arc::default();
        }
        Arc::make_mut(&mut self.0)
    }
}

impl Alternatives {
    pub(super) fn identity(&self) -> BatchId {
        Arc::downgrade(&self.0)
    }
}

/// Content-addressed menu of one scope's acts at a single decision cut, bound to the bus
/// chain digest and the cut's deduplicated [`PortfolioInventory`].
pub struct Menu {
    pub id: MenuId,
    pub cut: u64,
    pub at: Stamp,
    pub chain: [u8; 32],
    pub numeraire: Key,
    pub domain: Arc<WorldDomain>,
    pub inventory: Arc<PortfolioInventory>,
    pub reserved_uses: Arc<Vec<RouteUse>>,
    /// `alternatives[0]` is always [`Alternative::hold`].
    pub alternatives: Alternatives,
    /// The bankroll's held claims in this scope (indices into its holdings), each in exactly
    /// one scope of the cut.
    pub holdings: Vec<usize>,
    /// The bankroll's working orders on this scope's listings.
    pub working: Vec<Working>,
    /// The view's clock at the cut: what every release time is counted from.
    pub now: exact::instant::UtcInstant,
}

fn listing_active(view: &View, origin: &str, listing: &Agreement, now: &exact::instant::UtcInstant) -> bool {
    if view.payout_fix(listing).is_some() {
        return false;
    }
    let Some(rec) = view.lifecycle(origin, listing) else {
        return true;
    };
    if !matches!(
        rec.kind,
        LifecycleKind::Halted | LifecycleKind::Closed | LifecycleKind::Finalized
    ) {
        return true;
    }
    rec.effective_at.as_ref().is_some_and(|eff| eff.ticks_ns().compare(now.ticks_ns()) == Cmp::Greater)
}

impl Alternatives {
    // This commitment survives only as long as the exact ordered batch.
    // The cut and authority chain are always rebound by compute_menu_id.
    fn commitment(&self) -> [u8; 32] {
        *self.1.digest.get_or_init(|| {
            let mut h = Sha256::new();
            h.update(b"semarb:ordered-alternatives:v1");
            h.update(self.len().to_le_bytes());
            for alternative in self.iter() {
                h.update(alternative.id());
            }
            h.finalize()
        })
    }
}

fn compute_menu_id(
    cut: u64,
    chain: &[u8; 32],
    numeraire: &Key,
    alternatives: &Alternatives,
) -> MenuId {
    let mut h = Sha256::new();
    h.update(b"semarb:menu:v2");
    h.update(cut.to_le_bytes());
    h.update(chain);
    field(&mut h, &numeraire.0);
    field(&mut h, &numeraire.1);
    h.update(alternatives.commitment());
    h.finalize()
}

impl Menu {
    /// Assemble a content-addressed [`Menu`] (`alternatives[0]` must be [`ActKind::Hold`]).
    #[allow(clippy::too_many_arguments)]
    pub fn build(
        cut: u64,
        at: Stamp,
        now: exact::instant::UtcInstant,
        chain: [u8; 32],
        numeraire: Key,
        domain: impl Into<Arc<WorldDomain>>,
        inventory: Arc<PortfolioInventory>,
        reserved_uses: Arc<Vec<RouteUse>>,
        alternatives: impl Into<Alternatives>,
        holdings: Vec<usize>,
        working: Vec<Working>,
    ) -> Result<Self, String> {
        let alternatives = alternatives.into();
        if alternatives.is_empty() || alternatives[0].kind != ActKind::Hold {
            return Err("menu must start with Alternative::hold() at index 0".into());
        }
        let id = compute_menu_id(cut, &chain, &numeraire, &alternatives);
        Ok(Self {
            id,
            cut,
            at,
            now,
            chain,
            numeraire,
            domain: domain.into(),
            inventory,
            reserved_uses,
            alternatives,
            holdings,
            working,
        })
    }
}

pub fn current_at(observed: u64, at: u64, immediate: bool) -> Result<(), String> {
    if observed > at {
        return Err("order cites future evidence".into());
    }
    let deadline = observed.checked_add(validity_ns(immediate)).ok_or("deadline overflow")?;
    if deadline <= at {
        return Err("order evidence expired at decision cut".into());
    }
    Ok(())
}

pub fn validity_ns(immediate: bool) -> u64 {
    if immediate {
        // classified(measured_machine): IOC and cancellation window at observed input
        2_000_000_000
    } else {
        // classified(measured_machine): guarded resting window at observed input
        5_000_000_000
    }
}

/// A market the desk can act on at this cut: its displayed book, the terms it
/// trades under and, for a claim, the settlement terms it pays under.
#[derive(Clone)]
struct LiveBook {
    account: String,
    origin: String,
    agreement: Agreement,
    key: Key,
    listing: Arc<view::state::Listing>,
    bids: Arc<[BookLevel]>,
    asks: Arc<[BookLevel]>,
    venue: Arc<Venue>,
    settlement: Option<Arc<Settlement>>,
    lot: PosQ,
    tick: PosQ,
    units: Q,
    admits_buy: bool,
    admits_sell: bool,
    quotes: Vec<Alternative>,
    immediate: bool,
    resting: bool,
    plans: Arc<plan::Plans>,
    compiled_scope: scope::Slot,
    buy_routes: OnceLock<RouteLadder>,
    sell_routes: OnceLock<RouteLadder>,
}

impl LiveBook {
    fn admits(&self, side: Side) -> bool {
        match side {
            Side::Buy => self.admits_buy,
            Side::Sell => self.admits_sell,
        }
    }
}

/// No displayed prefix beyond this quantity can execute. At the best
/// tick even a fee-free delivery must reserve the principal in its own
/// account. Deeper prices can only increase that debit on a purchase,
/// and a sale always debits the same base quantity. The joint rows still
/// charge the actual schedules, including fees in a second asset.
fn delivery_reach(
    book: &LiveBook,
    bankroll: &BankrollState,
    side: Side,
    touch: &Q,
) -> Result<Q, String> {
    let Venue::Delivery(terms, exchange) = &*book.venue else {
        return Err("delivery reach requires an asset exchange".into());
    };
    let lot = book.lot.to_q();
    let Opt::Some { value } = terms.spot_reserve(
        side, &lot, touch, &[exact::fees::FeeSchedule::Zero], &Opt::None,
    ) else {
        return Err("invalid principal reservation at the touch".into());
    };
    let (asset, debit) = match side {
        Side::Buy => (exchange.quote.id(), value.quote),
        Side::Sell => (exchange.base.id(), value.base),
    };
    let k = bankroll.pool_index(&book.origin, Some(&book.account), &scoped_key(asset))?;
    let pool = &bankroll.pools[k];
    let headroom = pool.available_cash.sub(&pool.maintenance_floor);
    let count = proposer::qmath::q_div(&headroom, &debit).map_err(|e| e.to_string())?;
    Ok(lot_mul(&book.lot, &Rounding::Down.apply(&PosQ::one(), &count)))
}

/// No displayed claim take beyond this quantity can execute when no
/// existing holding or working order releases collateral on the listing.
/// Deeper levels carry strictly higher unit principal and nonnegative fees.
fn claim_reach(
    book: &LiveBook,
    bankroll: &BankrollState,
    side: Side,
    touch: &Q,
) -> Result<Q, String> {
    let Venue::Claim(terms) = &*book.venue else {
        return Err("claim reach requires a claim market".into());
    };
    let unit_principal = match terms.award_funding()? {
        exact::funding::AwardFunding::Complement { full } => match side {
            Side::Buy => touch.clone(),
            Side::Sell => full.sub(touch),
        },
        exact::funding::AwardFunding::Premium { .. } => touch.clone(),
    };
    if !unit_principal.is_positive() {
        return Err("nonpositive claim principal at touch".into());
    }
    let debit = unit_principal.mul(&book.lot.to_q());
    let settlement = book.settlement.as_ref().ok_or("missing claim settlement")?;
    let k = bankroll.pool_index(&book.origin, Some(&book.account), &scoped_key(settlement.asset.id()))?;
    let pool = &bankroll.pools[k];
    let headroom = pool.available_cash.sub(&pool.maintenance_floor);
    if !headroom.is_positive() {
        return Ok(Q::zero());
    }
    let count = proposer::qmath::q_div(&headroom, &debit).map_err(|e| e.to_string())?;
    Ok(lot_mul(&book.lot, &Rounding::Down.apply(&PosQ::one(), &count)))
}

/// The conversion search also reads the touch even when a lot cannot
/// be funded. Keep it, and let the same reservation rows reject the lot.
fn order_reach(book: &LiveBook, bankroll: &BankrollState) -> Option<OrderReach> {
    let reach = |side, levels: &[BookLevel], round: Rounding| {
        let Some(first) = levels.first().filter(|_| book.admits(side)) else {
            return Some(Q::zero());
        };
        let touch = round.apply(&book.tick, &first.price);
        // Without a principal bound retain every level for the normal
        // order validation, which reports the binding error.
        let bound = match &*book.venue {
            Venue::Delivery(..) => delivery_reach(book, bankroll, side, &touch),
            Venue::Claim(..) => claim_reach(book, bankroll, side, &touch),
        };
        match bound {
            Ok(q) => Some(q.max(&first.qty)),
            Err(_) => None,
        }
    };
    Some(OrderReach {
        buy: reach(Side::Buy, &book.asks, Rounding::Up)?,
        sell: reach(Side::Sell, &book.bids, Rounding::Down)?,
    })
}

/// Exact spot reservation debits quote for a purchase and base for a
/// sale. Every leg needs its own clearing coordinate even in a circuit:
/// another leg's uncertain execution cannot finance this one.
fn can_spend(bankroll: &BankrollState, origin: &str, account: &str, asset: &Key) -> bool {
    bankroll.pools.iter().any(|pool| {
        pool.origin == origin && pool.account == account && &pool.asset == asset
            && pool.available_cash.compare(&pool.maintenance_floor) == Cmp::Greater
    })
}

/// One alternative per eligible clearing account. They share every
/// displayed route, including when fee schedules differ.
#[allow(clippy::too_many_arguments)]
fn live_books(
    view: &View,
    bankroll: &BankrollState,
    compiler: &mut Compiler,
    (origin, agreement): (&str, &Agreement),
    courses: &books::Courses,
    (bids, asks, levels): (&view::market::Ladder, &view::market::Ladder, &OnceLock<books::Levels>),
    (immediate, resting): (bool, bool),
    at: &exact::instant::UtcInstant,
) -> Result<Vec<Result<LiveBook, String>>, String> {
    if !listing_active(view, origin, agreement, at) {
        return Err("book: listing not open for trading".into());
    }
    let binding = courses.bind(view, origin, agreement, bankroll, at, compiler)?;
    let for_account = |(account, course): &(String, Result<books::Course, String>)| {
        let books::Course { venue, lot, tick, units, admits_sell, plans } = course.clone()?;
        let (admits_buy, admits_sell) = match &*venue {
            Venue::Claim(_) => (true, admits_sell),
            Venue::Delivery(_, exchange) => {
                let buy = can_spend(bankroll, origin, account, &scoped_key(exchange.quote.id()));
                let sell = admits_sell && can_spend(bankroll, origin, account, &scoped_key(exchange.base.id()));
                if !buy && !sell {
                    return Err("book: neither delivery debit has spendable collateral".into());
                }
                (buy, sell)
            }
        };
        let settlement = binding.settlement.clone();
        // Stale markets still contribute their settlement worlds and
        // coupling. Only executable orders need a materialized ladder.
        let (bids, asks) = if immediate || resting {
            levels.get_or_init(|| (bids.iter().collect(), asks.iter().collect())).clone()
        } else {
            (Arc::from([]), Arc::from([]))
        };
        Ok(LiveBook {
            immediate,
            resting,
            quotes: Vec::new(),
            account: account.to_owned(),
            origin: origin.to_owned(),
            agreement: agreement.clone(),
            key: scoped_key(agreement.id()),
            listing: binding.listing.clone(),
            bids,
            asks,
            venue,
            settlement,
            lot,
            tick,
            units,
            admits_buy,
            admits_sell,
            plans,
            compiled_scope: Default::default(),
            buy_routes: OnceLock::new(),
            sell_routes: OnceLock::new(),
        })
    };
    Ok(binding.accounts.iter().map(for_account).collect())
}

/// One order bound to a live book: the leg, its least fill, and the displayed levels it takes.
/// One immutable ladder per side and cut. The endpoint is cumulative
/// quantity, so any executable prefix needs just the leg's own quantity.
#[derive(Clone)]
pub struct RouteLadder(pub(super) Arc<[(u64, Q)]>);

impl RouteLadder {
    fn build(
        book: &LiveBook,
        side: Side,
        levels: &[BookLevel],
        routes: &PortfolioInventory,
    ) -> Self {
        let mut total = Q::zero();
        let mut entries = Vec::with_capacity(levels.len());
        for level in levels {
            let key = NativeRouteKey {
                origin: book.origin.clone(),
                listing: book.agreement.clone(),
                side,
                price: level.price.clone(),
            };
            // No order may skip a missing native route to reach deeper liquidity.
            let Some(route) = routes.route_id(&key) else { break };
            total = total.add(&level.qty);
            entries.push((route, total.clone()));
        }
        Self(entries.into())
    }

    pub(super) fn prefix<'a>(&'a self, amount: &'a Q) -> impl Iterator<Item = (Q, RouteUse)> + 'a {
        let mut before = Q::zero();
        self.0.iter().map_while(move |(id, end)| {
            if before.compare(amount) != Cmp::Less {
                return None;
            }
            let next = (*end).min(amount);
            let quantity = next.sub(&before);
            let start = std::mem::replace(&mut before, next);
            Some((start, RouteUse { route_id: *id, quantity }))
        })
    }

    #[cfg(test)]
    pub(super) fn single(route_id: u64, quantity: Q) -> Self {
        Self(Arc::from([(route_id, quantity)]))
    }
}

type BoundLeg = (Leg, PosQ, Vec<RouteLadder>);

fn bind_leg(
    m: &LiveBook,
    side: Side,
    mode: LimitMode,
    limit: Q,
    qty: Q,
    closing: bool,
    routes: &PortfolioInventory,
) -> Result<BoundLeg, String> {
    let order = Order {
        origin: m.origin.clone(),
        listing: m.key.clone(),
        side,
        mode,
        limit: limit.clone(),
        quantity: qty.clone(),
        closing,
    };
    let leg = match &m.settlement {
        Some(s) => Leg::claim(order, m.venue.clone(), s.clone()),
        None => Leg::delivery(order, m.venue.clone()),
    }?.in_account(&m.account);
    let mut uses = Vec::new();
    if mode.immediate() {
        let (levels, cache, outside) = if side == Side::Buy {
            (&m.asks, &m.buy_routes, Cmp::Greater)
        } else {
            (&m.bids, &m.sell_routes, Cmp::Less)
        };
        let ladder = cache.get_or_init(|| RouteLadder::build(m, side, levels, routes));
        let last = ladder.0.partition_point(|(_, end)| end.compare(&qty) == Cmp::Less);
        if last == ladder.0.len() {
            return Err(if last < levels.len() {
                "taking slice has no authoritative route"
            } else {
                "taking quantity exceeds the executable ladder"
            }.into());
        }
        if levels[last].price.compare(&limit) == outside {
            return Err("taking quantity exceeds the executable ladder".into());
        }
        uses.push(ladder.clone());
    }
    Ok((leg, m.lot.clone(), uses))
}

/// A working order paired with its compiled settlement terms when it is a claim.
type BoundWorking = (Working, Option<Arc<Settlement>>);
/// One independent scope's inputs for parallel menu construction.
type ScopeJob = (Vec<usize>, Vec<usize>, Vec<BoundWorking>);

/// Disjoint sets over market indices.
struct Components {
    parent: Vec<usize>,
}

impl Components {
    fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
        }
    }
    fn find(&mut self, mut i: usize) -> usize {
        while self.parent[i] != i {
            self.parent[i] = self.parent[self.parent[i]];
            i = self.parent[i];
        }
        i
    }
    fn union(&mut self, a: usize, b: usize) {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra != rb {
            self.parent[ra.max(rb)] = ra.min(rb);
        }
    }
}

/// Every coupled scope's menu at one cut, and what was left out and why.
pub struct Scoped {
    pub cut: u64,
    pub chain: [u8; 32],
    pub menus: Vec<Menu>,
    /// Books, listings, alternatives and scopes no menu holds, by reason.
    pub refusals: BTreeMap<String, u64>,
    /// Seconds each stage of the build took: no fact of the tape, so never in a record.
    pub timing: BTreeMap<&'static str, f64>,
}

/// The settlement asset award of one long unit of a claim at a world, for
/// the Tier-1 bracket's payoff rows.
fn unit_payoff(settlement: &Settlement, resolution: &Resolution) -> Result<Q, String> {
    match resolution {
        Resolution::Determined(unit) => settlement.pay(Side::Buy, &Q::one(), unit),
        Resolution::VoidRefund => Err("a void world pays back what was paid, not a fixed award".into()),
        Resolution::Pending => Err("a pending claim has no award at the epoch".into()),
    }
}

/// The least any fill of a take at `price` can be charged per contract on top of its principal,
/// from the venue's taker schedule (`exact::fees::fee_floor_per_unit`): a candidate priced at it
/// is never shown dead by a fee no fill would charge. The exact cash at the chosen size decides.
fn fee_floor(m: &LiveBook, price: &Q) -> Result<Q, String> {
    let terms = m.venue.terms();
    let full = match terms.award_funding()? {
        exact::funding::AwardFunding::Complement { full } => full,
        exact::funding::AwardFunding::Premium { .. } => price.clone(),
    };
    match exact::fees::fee_floor_per_unit(&terms.taker_fee, price, &full) {
        Opt::Some { value } => Ok(value),
        Opt::None => Err("the taker schedule is malformed at the price".into()),
    }
}

/// The scope's Tier-1 surplus basket: the exact primal-dual bracket over its claim books at full
/// displayed depth and its admissible worlds (`proposer::bracket`, checked in `exact`), each
/// level charged its fee floor. Where the bracket's lower bound is positive, the plan gains in
/// every world if every leg fills whole; it is offered as one act and valued like any other,
/// its fills and their joint law included. `None` where the books admit no surplus.
fn surplus_basket(
    domain: &WorldDomain,
    claim_books: &[&LiveBook],
    routes: &PortfolioInventory,
) -> Result<Option<Alternative>, String> {
    use proposer::bracket::{solve_tier1_bracket, BookLevel as BracketLevel, InstrumentBook};
    if claim_books.is_empty() {
        return Ok(None);
    }
    // Exact weak-duality fast-out for a single-claim scope: any long position earns at most
    // `min_w payoff(w) - min_l (ask_l + fee_floor_l)` per unit and any short position earns at
    // most `max_l (bid_l - fee_floor_l) - max_w payoff(w)` per unit. Skipping the rational simplex
    // LP when neither side can be strictly positive is mathematically equivalent to solving it.
    if claim_books.len() == 1 {
        let m = claim_books[0];
        let ci = domain
            .claim_index(&m.origin, &m.key)
            .ok_or("bracket book's claim is not in its scope's worlds")?;
        let settlement = m.settlement.as_ref().ok_or("a bracket instrument is a claim")?;
        let mut p_min: Option<Q> = None;
        let mut p_max: Option<Q> = None;
        for world in &domain.worlds {
            if matches!(world.resolutions[ci], Resolution::VoidRefund) {
                continue;
            }
            let p = unit_payoff(settlement, &world.resolutions[ci])?;
            p_min = Some(match p_min {
                None => p.clone(),
                Some(cur) if p.compare(&cur) == Cmp::Less => p.clone(),
                Some(cur) => cur,
            });
            p_max = Some(match p_max {
                None => p,
                Some(cur) if p.compare(&cur) == Cmp::Greater => p,
                Some(cur) => cur,
            });
        }
        if let (Some(p_min), Some(p_max)) = (p_min, p_max) {
            let mut long_possible = false;
            for l in m.asks.iter() {
                let f = fee_floor(m, &l.price)?;
                if l.price.add(&f).compare(&p_min) == Cmp::Less {
                    long_possible = true;
                }
            }
            let mut short_possible = false;
            if m.admits_sell {
                for l in m.bids.iter() {
                    let f = fee_floor(m, &l.price)?;
                    if l.price.sub(&f).compare(&p_max) == Cmp::Greater {
                        short_possible = true;
                    }
                }
            }
            if !long_possible && !short_possible {
                return Ok(None);
            }
        }
    }
    let mut books = Vec::with_capacity(claim_books.len());
    let mut columns = Vec::with_capacity(claim_books.len());
    for m in claim_books {
        let ci = domain
            .claim_index(&m.origin, &m.key)
            .ok_or("bracket book's claim is not in its scope's worlds")?;
        columns.push(ci);
        let mut asks = Vec::with_capacity(m.asks.len());
        for l in m.asks.iter() {
            asks.push(
                BracketLevel::new(l.price.clone(), l.qty.clone(), fee_floor(m, &l.price)?)
                    .map_err(|e| e.to_string())?,
            );
        }
        let mut bids = Vec::new();
        if m.admits_sell {
            for l in m.bids.iter() {
                bids.push(
                    BracketLevel::new(l.price.clone(), l.qty.clone(), fee_floor(m, &l.price)?)
                        .map_err(|e| e.to_string())?,
                );
            }
        }
        books.push(InstrumentBook::new(asks, bids));
    }
    // A world where a claim is voided returns what each level paid, which is no fixed payoff
    // per unit, so the bracket (candidate generation only) leaves it out; the decision prices
    // every world, voids included, with the exact cash of the basket it proposes.
    let mut payoffs = Vec::with_capacity(domain.worlds.len());
    for world in &domain.worlds {
        if columns
            .iter()
            .any(|&ci| matches!(world.resolutions[ci], Resolution::VoidRefund))
        {
            continue;
        }
        let mut row = Vec::with_capacity(claim_books.len());
        for (m, &ci) in claim_books.iter().zip(&columns) {
            let settlement = m.settlement.as_ref().ok_or("a bracket instrument is a claim")?;
            row.push(unit_payoff(settlement, &world.resolutions[ci])?);
        }
        payoffs.push(row);
    }
    let bracket = solve_tier1_bracket(&books, &payoffs, &[], None).map_err(|e| e.to_string())?;
    if !bracket.is_certified_surplus() {
        return Ok(None);
    }
    let mut legs = Vec::new();
    let mut lots = Vec::new();
    let mut uses = Vec::new();
    for (n, m) in claim_books.iter().enumerate() {
        let weight = &bracket.primal.weights[n];
        if weight.is_zero() {
            continue;
        }
        let side = if weight.is_positive() { Side::Buy } else { Side::Sell };
        let levels = if side == Side::Buy { &m.asks } else { &m.bids };
        // The order's limit is the last level the plan takes on its book.
        let mut limit: Option<Q> = None;
        for f in bracket.primal.fills.iter().filter(|f| f.instrument == n) {
            let price = &levels
                .get(f.level_index)
                .ok_or("bracket fill outside the displayed book")?
                .price;
            limit = Some(match (limit, side) {
                (None, _) => price.clone(),
                (Some(l), Side::Buy) => l.max(price),
                (Some(l), Side::Sell) => l.min(price),
            });
        }
        let limit = limit.ok_or("bracket weight without a fill")?;
        let count = Rounding::Down.apply(&PosQ::one(), &weight.abs().over(exact::num::Sign::Pos, &m.lot));
        if !count.is_positive() {
            return Err("surplus basket smaller than one least fill of a leg".into());
        }
        let (leg, lot, leg_uses) = bind_leg(
            m,
            side,
            LimitMode::IOC,
            limit,
            lot_mul(&m.lot, &count),
            false,
            routes,
        )?;
        legs.push(leg);
        lots.push(lot);
        uses.extend(leg_uses);
    }
    Alternative::orders(ActKind::CoupledBasket, legs, lots, uses).map(Some)
}

/// What a claim node of the cut is: a displayed book, a held claim with no book at the cut, or
/// a working order with no book at the cut.
enum Node {
    Book(usize),
    Held(usize),
    Working(usize),
}

/// A working order of the bankroll as a leg under its listing's terms.
fn working_leg(
    view: &View,
    compiler: &mut Compiler,
    order: &super::world::WorkingOrder,
    at: &exact::instant::UtcInstant,
) -> Result<(Leg, Option<Arc<Settlement>>), String> {
    let listing = view
        .listing(&order.listing)
        .ok_or("working order: no listing declaration")?;
    let (venue, ..) = Fold::venue_for(view, &order.origin, &listing, Some(&order.account), at)
        .map_err(|e| format!("working order: venue terms: {e}"))?;
    let venue = Arc::new(venue.map_err(|e| format!("working order: venue terms: {e}"))?);
    let o = Order {
        origin: order.origin.clone(),
        listing: scoped_key(order.listing.id()),
        side: order.intent.yes_side(),
        mode: LimitMode::GTC,
        limit: order.limit.clone(),
        quantity: order.remaining_qty.clone(),
        closing: matches!(&*venue, Venue::Claim(_)) && !order.intent.is_buy(),
    };
    match &*venue {
        Venue::Claim(_) => {
            let settlement = Arc::new(
                compiler
                    .compile(view, &listing)
                    .map_err(|e| format!("working order: settlement terms: {e}"))?,
            );
            Ok((Leg::claim(o, venue.clone(), settlement.clone())?.in_account(&order.account), Some(settlement)))
        }
        Venue::Delivery(..) => Ok((Leg::delivery(o, venue.clone())?.in_account(&order.account), None)),
    }
}

/// The latest instant a listing's award can be determined at, as its declaration states it: the
/// latest expiration it declares, or else its declared trading close. In `Γ` a claim's award can
/// come any time up to it, so its release is counted from it. `None` where it declares neither,
/// or more than one of either.
pub(crate) fn declared_release(view: &View, agreement: &Agreement) -> Option<exact::instant::UtcInstant> {
    release_of(&view.listing(agreement)?)
}

fn release_of(listing: &view::Listing) -> Option<exact::instant::UtcInstant> {
    let mut latest: Vec<exact::instant::UtcInstant> = Vec::new();
    for p in &listing.params {
        // classified(venue_cited): Kalshi's market declaration states latest_expiration_time, a term of the listing
        if p.quantity.id().registry() == b"term"
            // classified(venue_cited): Kalshi's market declaration states latest_expiration_time, a term of the listing
            && p.quantity.id().code() == b"latest_expiration_time"
        {
            if let ParamValue::Instant { value } = &p.value {
                if !latest.contains(value) {
                    latest.push(value.clone());
                }
            }
        }
    }
    match latest.as_slice() {
        [one] => return Some(one.clone()),
        [] => {}
        _ => return None,
    }
    match listing.scheduled_trading_close() {
        view::state::ScheduledTradingClose::Declared(close) => Some(close),
        view::state::ScheduledTradingClose::Conflicting(_)
        | view::state::ScheduledTradingClose::Absent => None,
    }
}

fn claim_entry(
    view: &View,
    origin: &str,
    key: &Key,
    venue: &Arc<Venue>,
    settlement: &Arc<Settlement>,
) -> ClaimEntry {
    let agreement = Agreement::of(exact::name::Scoped::of(&key.0, &key.1));
    ClaimEntry {
        origin: origin.to_owned(),
        listing: key.clone(),
        venue: venue.clone(),
        settlement: settlement.clone(),
        admits_void_refund: true,
        close: declared_release(view, &agreement),
    }
}

/// A System One claim as the desk keys a listing: its agreement's registry and code.
pub fn claim_key(claim: &ClaimKey) -> Key {
    (claim.registry.as_bytes().to_vec(), claim.code.as_bytes().to_vec())
}

/// A System One outcome as a resolution: an award per contract, a void, or open (`None`: a
/// review or an undefined outcome, every award the claim's terms allow).
pub fn resolution_of(outcome: &NormativeOutcome) -> Option<Resolution> {
    match outcome {
        NormativeOutcome::Cash(v) => Some(Resolution::Determined(v.clone())),
        NormativeOutcome::Void => Some(Resolution::VoidRefund),
        NormativeOutcome::Review | NormativeOutcome::Undefined => None,
    }
}

/// System One's certified factors over a scope's claims, each restricted to the claims the scope
/// holds: a factor's rows projected onto them (what they allow of those claims, whatever the
/// claims the scope does not hold resolve to), and a combination kept where its legs and the
/// combination are all held. Uses a pre-built `factors_by_claim` index so each scope visits only
/// the factors touching its own claims in O(|scope|) rather than scanning all factors.
fn scope_factors(
    lowered: &LoweredJointRelation,
    factors_by_claim: &BTreeMap<Key, Vec<usize>>,
    claims: &[ClaimEntry],
) -> Result<Vec<ScopeFactor>, String> {
    let mut candidate_factors: BTreeSet<usize> = BTreeSet::new();
    for c in claims {
        if let Some(indices) = factors_by_claim.get(&c.listing) {
            for &fi in indices {
                candidate_factors.insert(fi);
            }
        }
    }
    if candidate_factors.is_empty() {
        return Ok(Vec::new());
    }
    let index = |claim: &ClaimKey| {
        let key = claim_key(claim);
        claims.iter().position(|c| c.listing == key)
    };
    let mut out = Vec::with_capacity(candidate_factors.len());
    for fi in candidate_factors {
        let factor = &lowered.factors[fi];
        let held: Vec<(usize, usize)> = factor
            .claims
            .iter()
            .enumerate()
            .filter_map(|(k, c)| index(c).map(|i| (k, i)))
            .collect();
        if held.is_empty() {
            continue;
        }
        match &factor.allowed {
            Allowed::Rows(rows) => {
                let mut projected: Vec<Vec<Option<Resolution>>> = Vec::new();
                for row in rows {
                    if row.len() != factor.claims.len() {
                        return Err("a System One factor's row does not state every claim".into());
                    }
                    let p: Vec<Option<Resolution>> =
                        held.iter().map(|&(k, _)| resolution_of(&row[k])).collect();
                    if !projected.contains(&p) {
                        projected.push(p);
                    }
                }
                out.push(ScopeFactor::Rows {
                    claims: held.iter().map(|&(_, i)| i).collect(),
                    rows: projected,
                    observation: factor.observation.is_some(),
                });
            }
            Allowed::Function { program } => {
                // Multi-leg combinations are lowered across separate factored scopes via
                // linear Fréchet constraints in `joint::assemble`; only emit a local
                // `ScopeFactor::Function` when all claims already cohabit one scope.
                if held.len() != factor.claims.len() {
                    continue;
                }
                out.push(ScopeFactor::Function {
                    claims: held.iter().map(|&(_, i)| i).collect(),
                    program: program.graph().clone(),
                });
            }
        }
    }
    Ok(out)
}

impl Scoped {
    /// Remove whole new actions when any required leg lacks authority.
    /// A stale book never removes its settlement worlds or existing exposure.
    /// Record each evidence slot once, only after an entire bundle passes.
    /// Native freshness depends on listing, immediacy and maker side.
    /// Price and size guards bind the selected orders after funding.
    pub fn require_inputs(
        &mut self,
        mut check: impl FnMut(&Leg) -> Result<usize, String>,
        mut admit: impl FnMut(&Leg),
    ) {
        let mut admitted = Vec::new();
        let mut pending = Vec::new();
        for menu in &mut self.menus {
            let before = menu.alternatives.len();
            menu.alternatives.admit(|alternative, count| {
                pending.clear();
                for (index, leg) in alternative.legs.iter().enumerate() {
                    match check(leg) {
                        Ok(slot) => {
                            if admitted.len() <= slot {
                                admitted.resize(slot + 1, false);
                            }
                            if !admitted[slot] {
                                pending.push((slot, index));
                            }
                        }
                        Err(why) => {
                            *self.refusals.entry(why).or_default() += count;
                            return false;
                        }
                    }
                }
                for &(slot, index) in &pending {
                    if !admitted[slot] {
                        admit(&alternative.legs[index]);
                        admitted[slot] = true;
                    }
                }
                true
            });
            if menu.alternatives.len() != before {
                menu.id = compute_menu_id(menu.cut, &menu.chain, &menu.numeraire, &menu.alternatives);
            }
        }
    }

    /// Every coupled scope's menu at the view's cut. A claim node is a displayed book, a held
    /// claim with no book, or a working order with no book; a scope is the claim nodes System
    /// One's factors join (certified or credal: a credal factor's law is over its claims' joint
    /// worlds), and the spot books sharing an asset, so a cut with thousands of listings has
    /// thousands of small world domains rather than one product of them all. Every held claim and
    /// working order is in exactly one scope. Every book, listing and scope left out is counted by
    /// reason.
    pub fn from_view(
        view: &Folded,
        compiler: &mut Compiler,
        lowered: &LoweredJointRelation,
        chain: [u8; 32],
        bankroll: &BankrollState,
        reward_anchors: &Anchors,
        at: Stamp,
    ) -> Result<Self, String> {
        Self::from_view_cached(
            view, compiler, lowered, chain, bankroll, reward_anchors, at,
            &mut MenuState::default(),
            &BookIndex::at(view),
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn from_view_cached(
        view: &Folded,
        compiler: &mut Compiler,
        lowered: &LoweredJointRelation,
        chain: [u8; 32],
        bankroll: &BankrollState,
        reward_anchors: &Anchors,
        at: Stamp,
        state: &mut MenuState,
        index: &BookIndex,
    ) -> Result<Self, String> {
        let now = view::terms::utc_from_wall_ns(at.wall_ns);
        let cut = view.cut_u64();
        let mut timing: BTreeMap<&'static str, f64> = BTreeMap::new();
        let mut clock = std::time::Instant::now();
        let mut lap = |name: &'static str, timing: &mut BTreeMap<&'static str, f64>| {
            let now = std::time::Instant::now();
            *timing.entry(name).or_default() += (now - clock).as_secs_f64();
            clock = now;
        };
        let acting: BTreeSet<&str> = bankroll.pools.iter().map(|p| p.origin.as_str()).collect();
        // A cell is unique by (origin, agreement). Preserve canonical ordering
        // and full-book precedence without decoding rejected or shadowed levels.
        state.advance(view, bankroll, &now)?;
        let dirty = state.changed_books(view, index, at);
        let cells: Vec<_> = dirty.iter().filter_map(|&slot| {
            let cell = &view.market.cells()[slot];
            index.books.get_key_value(&(cell.origin.clone(), scoped_key(cell.listing.id())))
        }).collect();
        let build_books = |chunk: &[(&(String, Key), &books::IndexedBook)], compiler: &mut Compiler| {
            let mut updates = Vec::with_capacity(chunk.len());
            let mut fresh = Vec::new();
            for &(name, entry) in chunk {
                let mut output = directory::Entry::default();
                let markets = &mut output.books;
                let refusals = &mut output.refused;
                let mut attempted = false;
                let mut bind = || {
                    let cell = &view.market.cells()[entry.slot];
                    let (bids, asks) = match (&cell.book, &cell.top) {
                        (Some(book), _) => (&book.bids, &book.asks),
                        (None, Some(top)) => (&top.bids, &top.asks),
                        (None, None) => unreachable!("indexed book retired without a change"),
                    };
                    if bids.is_empty() && asks.is_empty() {
                        return;
                    }
                    let origin = cell.origin.as_str();
                    if !acting.contains(origin) {
                        *refusals
                            .entry(format!("book: no funded pool at its origin ({origin})"))
                            .or_default() += 1;
                        return;
                    }
                    let observed_ns = index.observed(name).expect("selected book has a clock");
                    let mut eligible = |immediate| {
                        match current_at(observed_ns, at.monotonic_ns, immediate) {
                            Ok(()) => true,
                            Err(reason) => {
                                let mode = if immediate { "immediate" } else { "resting" };
                                *refusals.entry(format!("book {mode}: {reason}")).or_default() += 1;
                                false
                            }
                        }
                    };
                    let modes = (eligible(true), eligible(false));

                    // Empty ladders, absent pools and inactive listings have
                    // explicit book, funding and lifecycle wakeups. Only an
                    // attempted compilation can require an external body retry.
                    attempted = !state.courses[entry.slot].compiled();
                    let alternatives = match live_books(
                        view, bankroll, compiler, (&cell.origin, &cell.listing),
                        &state.courses[entry.slot], (bids, asks, &entry.levels), modes, &now,
                    ) {
                        Ok(books) => books,
                        Err(reason) => {
                            attempted = attempted && view.holds_listing(&cell.listing)
                                && listing_active(view, origin, &cell.listing, &now);
                            *refusals.entry(reason).or_default() += 1;
                            return;
                        }
                    };
                    for book in alternatives {
                        match book {
                            Ok(m) => markets.push(Arc::new(m)),
                            Err(reason) => *refusals.entry(reason).or_default() += 1,
                        }
                    }
                };
                bind();
                if attempted {
                    fresh.push(entry.slot);
                }
                updates.push((name.clone(), output));
            }
            (updates, fresh)
        };
        let threads = match std::thread::available_parallelism() {
            Ok(count) => count.get(),
            Err(_) => 1,
        };
        let (updates, fresh) = if threads == 1 || cells.len() < threads {
            build_books(&cells, compiler)
        } else {
            std::thread::scope(|scope| {
                let mut workers = Vec::new();
                for chunk in cells.chunks(cells.len().div_ceil(threads)) {
                    let mut local = compiler.fork();
                    let build = &build_books;
                    workers.push(scope.spawn(move || build(chunk, &mut local)));
                }
                let mut updates = Vec::with_capacity(cells.len());
                let mut fresh = Vec::new();
                for worker in workers {
                    let (batch, slots) = worker.join().expect("book compiler panicked");
                    updates.extend(batch);
                    fresh.extend(slots);
                }
                (updates, fresh)
            })
        };
        state.register(&view.market, fresh);
        for (name, entry) in updates {
            state.directory.insert(name, entry);
        }
        lap("books", &mut timing);
        let inventory = state.inventory(view, &now, bankroll);
        let reserved = Arc::new(inventory.reserved_uses(view).map_err(|e| format!("{e:?}"))?);
        lap("inventory", &mut timing);
        let (mut markets, mut refusals) = state.directory.materialize();
        let public = markets.len();
        // A bilateral solicitation has its own liquidity. Bind its listing
        // even when no public book exists, once per clearing account.
        let mut by_listing = BTreeMap::<_, Vec<usize>>::new();
        let empty = view::market::Ladder::default();
        for rfq in view.open_rfqs().values() {
            if !acting.contains(rfq.origin.as_str()) { continue; }
            let mut offer = || -> Result<(), String> {
                let key = (rfq.origin.clone(), scoped_key(rfq.listing.id()));
                let form = view.order_endpoint_config(&rfq.origin, &now)
                    .and_then(|cfg| cfg.endpoints.iter().find_map(|rule| rule.quote.as_deref()))
                    .ok_or("undeclared quote endpoint")?;
                let plan = super::rfq::price(view, rfq, form, index)?;
                // Public books are in canonical listing order. Only build
                // an account range for listings requested by an RFQ.
                let indices = by_listing.entry(key).or_insert_with_key(|name| {
                    let target = (&name.0, &name.1);
                    let first = markets[..public].partition_point(|m| (&m.origin, &m.key) < target);
                    let end = markets[..public].partition_point(|m| (&m.origin, &m.key) <= target);
                    (first..end).collect()
                });
                if indices.is_empty() {
                    for book in live_books(view, bankroll, compiler, (&rfq.origin, &rfq.listing), &books::Courses::default(), (&empty, &empty, &OnceLock::new()), (false, false), &now)? {
                        match book {
                            Ok(book) => {
                                indices.push(markets.len());
                                markets.push(Arc::new(book));
                            }
                            Err(reason) => *refusals.entry(reason).or_default() += 1,
                        }
                    }
                }
                for &i in indices.iter() {
                    let book = Arc::make_mut(&mut markets[i]);
                    let settlement = book.settlement.as_ref().ok_or("missing combo settlement")?;
                    match super::rfq::bind(rfq, &book.account, &book.venue, settlement, form, plan.clone()) {
                        Ok(quote) => book.quotes.push(quote),
                        Err(reason) => *refusals.entry(format!("rfq: {reason}")).or_default() += 1,
                    }
                }
                Ok(())
            };
            if let Err(reason) = offer() {
                *refusals.entry(format!("rfq: {reason}")).or_default() += 1;
            }
        }
        lap("books", &mut timing);
        // Claim nodes: books first, then held claims and working orders with no book.
        let mut nodes: Vec<Node> = (0..markets.len()).map(Node::Book).collect();
        let mut book_index: BTreeMap<view::state::AccountKey, usize> = BTreeMap::new();
        for (i, m) in markets.iter().enumerate() {
            book_index.insert((m.origin.clone(), m.account.clone(), m.key.clone()), i);
        }
        let mut holding_node = Vec::with_capacity(bankroll.holdings.len());
        for (h, held) in bankroll.holdings.iter().enumerate() {
            match book_index.get(&(held.origin.clone(), held.account.clone(), held.holding.listing.clone())) {
                Some(&i) => holding_node.push(i),
                None => {
                    nodes.push(Node::Held(h));
                    holding_node.push(nodes.len() - 1);
                }
            }
        }
        let mut working: Vec<(usize, Working, Option<Arc<Settlement>>)> = Vec::new();
        for (o, order) in bankroll.working_orders.iter().enumerate() {
            let (leg, settlement) = match working_leg(view, compiler, order, &now) {
                Ok(bound) => bound,
                Err(reason) => {
                    *refusals.entry(reason).or_default() += 1;
                    continue;
                }
            };
            let node = match book_index.get(&(leg.origin.clone(), order.account.clone(), leg.listing.clone())) {
                Some(&i) => i,
                None => {
                    nodes.push(Node::Working(o));
                    nodes.len() - 1
                }
            };
            working.push((node, Working { order: o, leg }, settlement));
        }

        // What each node's coupling reads: whether it is a claim, and the assets a delivery
        // exchanges.
        let mut couple_settlement: Vec<Option<Arc<Settlement>>> = Vec::with_capacity(nodes.len());
        let mut couple_assets: Vec<Vec<Key>> = Vec::with_capacity(nodes.len());
        for node in &nodes {
            match node {
                Node::Book(i) => {
                    let m = &markets[*i];
                    couple_settlement.push(m.settlement.clone());
                    couple_assets.push(match &*m.venue {
                        Venue::Delivery(_, exch) => vec![scoped_key(exch.base.id()), scoped_key(exch.quote.id())]
                            .into_iter()
                            .filter(|a| *a != bankroll.numeraire)
                            .collect(),
                        Venue::Claim(_) => Vec::new(),
                    });
                }
                Node::Held(h) => {
                    let held = &bankroll.holdings[*h];
                    couple_settlement.push(Some(held.settlement.clone()));
                    couple_assets.push(Vec::new());
                }
                Node::Working(o) => {
                    let (_, _, settlement) = working
                        .iter()
                        .find(|(_, w, _)| w.order == *o)
                        .ok_or("a working node without its order")?;
                    couple_settlement.push(settlement.clone());
                    couple_assets.push(Vec::new());
                }
            }
        }

        // Join the nodes System One's factors couple, and the spot books sharing an asset.
        let n = nodes.len();
        let mut comps = Components::new(n);
        let mut claim_nodes: BTreeMap<Key, Vec<usize>> = BTreeMap::new();
        for i in 0..n {
            if couple_settlement[i].is_some() {
                let key = match &nodes[i] {
                    Node::Book(b) => markets[*b].key.clone(),
                    Node::Held(h) => bankroll.holdings[*h].holding.listing.clone(),
                    Node::Working(o) => scoped_key(bankroll.working_orders[*o].listing.id()),
                };
                let equivalent = claim_nodes.entry(key).or_default();
                if let Some(&other) = equivalent.first() {
                    comps.union(i, other);
                }
                equivalent.push(i);
            }
        }
        // Only certified row-relations (`Allowed::Rows`) merge claims into a shared
        // `WorldDomain`. Multi-leg combinations (`Allowed::Function`) and credal
        // factors (`credal_factors`) stay factored across separate scopes and bind
        // via linear Fréchet / `JointAtom` rows in `joint::assemble` (zero 3^N blowup).
        for factor in &lowered.factors {
            if !matches!(factor.allowed, Allowed::Rows(_)) {
                continue;
            }
            let mut first: Option<usize> = None;
            for claim in &factor.claims {
                for &i in claim_nodes.get(&claim_key(claim)).into_iter().flatten() {
                    match first {
                        Some(j) => comps.union(i, j),
                        None => first = Some(i),
                    }
                }
            }
        }
        let mut by_asset: BTreeMap<Key, usize> = BTreeMap::new();
        for (i, assets) in couple_assets.iter().enumerate() {
            for asset in assets {
                match by_asset.get(asset) {
                    Some(&j) => comps.union(i, j),
                    None => {
                        by_asset.insert(asset.clone(), i);
                    }
                }
            }
        }
        lap("coupling", &mut timing);
        let mut factors_by_claim: BTreeMap<Key, Vec<usize>> = BTreeMap::new();
        for (fi, factor) in lowered.factors.iter().enumerate() {
            for claim in &factor.claims {
                let list = factors_by_claim.entry(claim_key(claim)).or_default();
                if list.last() != Some(&fi) {
                    list.push(fi);
                }
            }
        }
        let mut members: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for i in 0..n {
            let root = comps.find(i);
            members.entry(root).or_default().push(i);
        }
        let mut holdings_by_root: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (h, &node) in holding_node.iter().enumerate() {
            holdings_by_root.entry(comps.find(node)).or_default().push(h);
        }
        let mut working_by_root: BTreeMap<usize, Vec<BoundWorking>> = BTreeMap::new();
        for (node, w, s) in working {
            working_by_root
                .entry(comps.find(node))
                .or_default()
                .push((w, s));
        }

        let scope_jobs: Vec<ScopeJob> = members
                .into_iter()
                .map(|(root, scope)| {
                    let books: Vec<usize> = scope
                        .iter()
                        .filter_map(|&i| match nodes[i] {
                            Node::Book(b) => Some(b),
                            Node::Held(_) | Node::Working(_) => None,
                        })
                        .collect();
                    let mut holdings = Vec::new();
                    if let Some(v) = holdings_by_root.remove(&root) {
                        holdings = v;
                    }
                    let mut scope_working = Vec::new();
                    if let Some(v) = working_by_root.remove(&root) {
                        scope_working = v;
                    }
                    (books, holdings, scope_working)
                })
                .collect();

        // Build independent scopes in parallel when the universe has many scopes, merging menus
        // and refusals back in exact deterministic scope order.
        // classified(measured_machine): parallel thread dispatch threshold avoids spawning overhead on tiny cuts
        let parallel_threshold = 64usize;
        let worlds = &state.worlds;
        let funding = &state.funding;
        let mut menus = Vec::with_capacity(scope_jobs.len());
        if threads > 1 && scope_jobs.len() >= parallel_threshold {
            let chunk_size = scope_jobs.len().div_ceil(threads);
            let mut results: Vec<(Vec<Menu>, BTreeMap<String, u64>)> = std::thread::scope(|s| {
                let mut handles = Vec::new();
                for chunk in scope_jobs.chunks(chunk_size) {
                    let view_ref = view;
                    let lowered_ref = lowered;
                    let factors_ref = &factors_by_claim;
                    let markets_ref = &markets;
                    let now_ref = &now;
                    let at_ref = &at;
                    let inventory_ref = &inventory;
                    let reserved_ref = &reserved;
                    handles.push(s.spawn(move || {
                        let mut local_menus = Vec::with_capacity(chunk.len());
                        let mut local_refusals: BTreeMap<String, u64> = BTreeMap::new();
                        for (books, holdings, scope_working) in chunk {
                            match Self::scope_menu(
                                view_ref,
                                bankroll,
                                lowered_ref,
                                factors_ref,
                                markets_ref,
                                books,
                                holdings.clone(),
                                scope_working.clone(),
                                now_ref,
                                cut,
                                at_ref,
                                chain,
                                inventory_ref,
                                reserved_ref,
                                &mut local_refusals,
                                reward_anchors,
                                worlds,
                                funding,
                            ) {
                                Ok(menu) => local_menus.push(menu),
                                Err(reason) => {
                                    *local_refusals
                                        .entry(format!("scope: {reason}"))
                                        .or_default() += 1
                                }
                            }
                        }
                        (local_menus, local_refusals)
                    }));
                }
                handles
                    .into_iter()
                    .map(|h| h.join().expect("scope builder thread panicked"))
                    .collect()
            });
            for (local_menus, local_refusals) in results.drain(..) {
                menus.extend(local_menus);
                for (reason, count) in local_refusals {
                    *refusals.entry(reason).or_default() += count;
                }
            }
        } else {
            for (books, holdings, scope_working) in scope_jobs {
                match Self::scope_menu(
                    view,
                    bankroll,
                    lowered,
                    &factors_by_claim,
                    &markets,
                    &books,
                    holdings,
                    scope_working,
                    &now,
                    cut,
                    &at,
                    chain,
                    &inventory,
                    &reserved,
                    &mut refusals,
                    reward_anchors,
                    worlds,
                    funding,
                ) {
                    Ok(menu) => menus.push(menu),
                    Err(reason) => *refusals.entry(format!("scope: {reason}")).or_default() += 1,
                }
            }
        }
        state.publish(&menus, at)?;
        state.worlds.retain_live()?;
        lap("scopes", &mut timing);
        Ok(Self {
            cut,
            chain,
            menus,
            refusals,
            timing,
        })
    }

    /// Bounds on each non-numeraire asset's value in the numeraire at the decision's horizon,
    /// over `Γ`: from nothing to the bid displayed now. An asset held to the horizon can be worth
    /// anything down to nothing, and no declaration bounds it above zero; only evidence values
    /// it higher. Its upper end is the bid where a book displays one, and its pool's rate else.
    fn asset_bounds(
        bankroll: &BankrollState,
        books: &[&LiveBook],
        claims: &[ClaimEntry],
        working: &[BoundWorking],
        alternatives: &[Alternative],
        rewards: &Anchors,
    ) -> Vec<(Key, [Q; 2])> {
        // Project only variables that no posting in this scope can read.
        // A wallet elsewhere cannot double every local claim's world set.
        let mut used = BTreeSet::new();
        let mut bounds = BTreeMap::new();
        for claim in claims {
            used.insert(scoped_key(claim.settlement.asset.id()));
        }
        for m in books {
            if let Some(assets) = rewards.assets.get(&m.key) {
                used.extend(assets.iter().cloned());
            }
            if let Venue::Delivery(_, exchange) = &*m.venue {
                let base = scoped_key(exchange.base.id());
                let quote = scoped_key(exchange.quote.id());
                if quote == bankroll.numeraire && base != bankroll.numeraire {
                    if let Some(bid) = m.bids.first() {
                        bounds.entry(base.clone()).or_insert([Q::zero(), bid.price.clone()]);
                    }
                }
            }
        }
        // A book may price another leg even if none of its own orders
        // clears the lot and funding rules. Retain its bid only when an
        // actual leg, working order, claim or reward reads that mark.
        let proposed = alternatives.iter().flat_map(|alt| &alt.legs);
        for leg in proposed.chain(working.iter().map(|(order, _)| &order.leg)) {
            if let Some(Venue::Delivery(_, exchange)) = leg.venue().map(|v| &**v) {
                used.insert(scoped_key(exchange.base.id()));
                used.insert(scoped_key(exchange.quote.id()));
            }
        }
        bounds.retain(|asset, _| used.contains(asset));
        Self::include_pool_marks(bankroll, &used, &mut bounds);
        bounds.into_iter().collect()
    }

    fn include_pool_marks(
        bankroll: &BankrollState,
        used: &BTreeSet<Key>,
        bounds: &mut BTreeMap<Key, [Q; 2]>,
    ) {
        for pool in &bankroll.pools {
            if pool.asset != bankroll.numeraire && used.contains(&pool.asset) {
                bounds.entry(pool.asset.clone())
                    .or_insert_with(|| [Q::zero(), pool.numeraire_rate.clone()]);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn scope_menu(
        view: &View,
        bankroll: &BankrollState,
        lowered: &LoweredJointRelation,
        factors_by_claim: &BTreeMap<Key, Vec<usize>>,
        markets: &[Arc<LiveBook>],
        scope: &[usize],
        holdings: Vec<usize>,
        working: Vec<BoundWorking>,
        now: &exact::instant::UtcInstant,
        cut: u64,
        at: &Stamp,
        chain: [u8; 32],
        inventory: &Arc<PortfolioInventory>,
        reserved: &Arc<Vec<RouteUse>>,
        refusals: &mut BTreeMap<String, u64>,
        reward_anchors: &Anchors,
        worlds: &super::world::WorldCache,
        funding: &Arc<[super::world::PoolAccount]>,
    ) -> Result<Menu, String> {
        // A retained scope contains no cut, authorization, account balances
        // or route inventory. Bind those from the current publication on every hit.
        let retained = scope::Inputs::new(
            markets, scope, bankroll, funding, reward_anchors,
            holdings.is_empty() && working.is_empty(),
        );
        if let Some(inputs) = &retained {
            if let Some(prior) = inputs.find(lowered, factors_by_claim)? {
                for (reason, n) in &prior.refusals {
                    *refusals.entry(reason.clone()).or_default() += *n;
                }
                return Menu::build(
                    cut, *at, now.clone(), chain, bankroll.numeraire.clone(),
                    prior.domain.clone(), inventory.clone(), reserved.clone(),
                    prior.alternatives.clone(), holdings, Vec::new(),
                );
            }
        }
        let mut local = BTreeMap::new();
        let result = Self::compile_scope(
            view, bankroll, lowered, factors_by_claim, markets, scope, holdings, working,
            now, cut, at, chain, inventory, reserved, &mut local, reward_anchors, worlds, funding,
        );
        for (reason, count) in &local {
            *refusals.entry(reason.clone()).or_default() += *count;
        }
        let (menu, factors) = result?;
        if let Some(inputs) = retained {
            inputs.publish(&menu, factors, local)?;
        }
        Ok(menu)
    }

    #[allow(clippy::too_many_arguments)]
    fn compile_scope(
        view: &View,
        bankroll: &BankrollState,
        lowered: &LoweredJointRelation,
        factors_by_claim: &BTreeMap<Key, Vec<usize>>,
        markets: &[Arc<LiveBook>],
        scope: &[usize],
        holdings: Vec<usize>,
        working: Vec<BoundWorking>,
        now: &exact::instant::UtcInstant,
        cut: u64,
        at: &Stamp,
        chain: [u8; 32],
        inventory: &Arc<PortfolioInventory>,
        reserved: &Arc<Vec<RouteUse>>,
        refusals: &mut BTreeMap<String, u64>,
        reward_anchors: &Anchors,
        worlds: &super::world::WorldCache,
        funding: &Arc<[super::world::PoolAccount]>,
    ) -> Result<(Menu, Vec<ScopeFactor>), String> {
        let books: Vec<&LiveBook> = scope.iter().map(|&i| markets[i].as_ref()).collect();
        let mut claims: Vec<ClaimEntry> = Vec::new();
        let add = |claims: &mut Vec<ClaimEntry>, entry: ClaimEntry| {
            if !claims.iter().any(|c| c.origin == entry.origin && c.listing == entry.listing) {
                claims.push(entry);
            }
        };
        for m in &books {
            if let Some(s) = &m.settlement {
                add(&mut claims, ClaimEntry {
                    origin: m.origin.clone(), listing: m.key.clone(), venue: m.venue.clone(),
                    settlement: s.clone(), admits_void_refund: true, close: release_of(&m.listing),
                });
            }
        }
        for &h in &holdings {
            let held = &bankroll.holdings[h];
            add(
                &mut claims,
                claim_entry(view, &held.origin, &held.holding.listing, &held.venue, &held.settlement),
            );
        }
        for (w, settlement) in &working {
            if let (Some(s), Some(venue)) = (settlement, w.leg.venue()) {
                add(&mut claims, claim_entry(view, &w.leg.origin, &w.leg.listing, venue, s));
            }
        }
        let factors = scope_factors(lowered, factors_by_claim, &claims)?;
        let mut alternatives = Alternatives::from(vec![Alternative::hold()]);
        for m in &books {
            if !m.quotes.is_empty() {
                alternatives.extend_from_slice(&m.quotes);
            }
            if !m.immediate && !m.resting {
                continue;
            }
            let inputs = plan::Inputs {
                book: m,
                funding,
                exposed: !holdings.is_empty() || !working.is_empty(),
                held: holdings.iter().map(|&i| &bankroll.holdings[i])
                    .filter(|h| h.origin == m.origin && h.account == m.account && h.holding.listing == m.key)
                    .map(|h| h.holding.clone()).collect(),
                rewards: reward_anchors,
            };
            if inputs.reuse(&mut alternatives, refusals)? {
                continue;
            }
            let start = alternatives.len();
            let mut reasons = BTreeMap::<String, u64>::new();
            let mut refuse = |reason: String| {
                *reasons.entry(reason.clone()).or_default() += 1;
                *refusals.entry(reason).or_default() += 1;
            };
            let mut complete_routes = true;
            let conditions = match view::terms::OrderConditions::read(&m.listing, &m.units) {
                Ok(c) => c,
                Err(reason) => {
                    refuse(format!("book: order conditions: {reason}"));
                    continue;
                }
            };
            // Unwinds of what is held here, into the displayed opposite depth.
            for held in holdings
                .iter()
                .map(|&h| &bankroll.holdings[h])
                .filter(|h| m.immediate && h.origin == m.origin && h.account == m.account && h.holding.listing == m.key)
            {
                let exit = opposite(held.holding.side);
                if exit == Side::Sell && !m.admits_sell {
                    refuse("unwind: the venue takes no sale here".into());
                    continue;
                }
                if conditions.limit_mode(false, true).is_err() {
                    refuse("unwind: immediate orders refused by venue".into());
                    continue;
                }
                let (levels, round) = if exit == Side::Buy {
                    (&m.asks, Rounding::Up)
                } else {
                    (&m.bids, Rounding::Down)
                };
                let mut available = Q::zero();
                for level in levels.iter() {
                    available = available.add(&level.qty);
                    let qty = held.holding.quantity.min(&available);
                    let limit = round.apply(&m.tick, &level.price);
                    let range = match conditions.lots(&m.lot, &limit, &qty) {
                        Ok(range) => range,
                        Err(reason) => {
                            refuse(format!("unwind: lot range: {reason}"));
                            break;
                        }
                    };
                    if !range.contains(&range.last) {
                        continue;
                    }
                    match bind_leg(m, exit, LimitMode::IOC, limit, lot_mul(&m.lot, &range.last), true, inventory)
                        .and_then(|(leg, lot, uses)| {
                            Alternative::orders(ActKind::UnwindPosition, vec![leg], vec![lot], uses)
                        }) {
                        Ok(alt) => alternatives.push(alt),
                        Err(reason) => {
                                complete_routes = false;
                                refuse(format!("unwind: {reason}"));
                            }
                    }
                    if qty == held.holding.quantity {
                        break;
                    }
                }
            }
            for side in [Side::Buy, Side::Sell] {
                if !m.admits(side) {
                    continue;
                }
                // Takes at every displayed level: the order at each level's
                // price for everything displayed up to it. The decision sizes
                // each and walks them from the touch.
                if m.immediate && conditions.limit_mode(false, true).is_ok() {
                    let (levels, round) = if side == Side::Buy {
                        (&m.asks, Rounding::Up)
                    } else {
                        (&m.bids, Rounding::Down)
                    };
                    let reach = match (&*m.venue, levels.first()) {
                        (Venue::Delivery(..), Some(level)) => {
                            let touch = round.apply(&m.tick, &level.price);
                            match delivery_reach(m, bankroll, side, &touch) {
                                Ok(cap) => Some(cap),
                                Err(reason) => {
                                    refuse(format!("take: no principal bound at touch: {reason}"));
                                    None
                                }
                            }
                        }
                        (Venue::Claim(..), Some(level))
                            if holdings.is_empty() && working.is_empty() =>
                        {
                            let touch = round.apply(&m.tick, &level.price);
                            match claim_reach(m, bankroll, side, &touch) {
                                Ok(cap) => Some(cap),
                                Err(reason) => {
                                    refuse(format!("take: no principal bound at touch: {reason}"));
                                    None
                                }
                            }
                        }
                        _ => None,
                    };
                    let mut available = Q::zero();
                    let mut iter = levels.iter().peekable();
                    while let Some(level) = iter.next() {
                        if reach.as_ref().is_some_and(|cap| available.compare(cap) != Cmp::Less) {
                            break;
                        }
                        available = available.add(&level.qty);
                        if let Some(cap) = &reach {
                            available = available.min(cap);
                        }
                        let limit = round.apply(&m.tick, &level.price);
                        if reach.as_ref() != Some(&available) && iter
                            .peek()
                            .is_some_and(|next| round.apply(&m.tick, &next.price) == limit)
                        {
                            continue;
                        }
                        let range = match conditions.lots(&m.lot, &limit, &available) {
                            Ok(range) => range,
                            Err(reason) => {
                                refuse(format!("take: lot range: {reason}"));
                                continue;
                            }
                        };
                        if !range.contains(&range.last) {
                            continue;
                        }
                        match bind_leg(m, side, LimitMode::IOC, limit, lot_mul(&m.lot, &range.last), false, inventory)
                            .and_then(|(leg, lot, uses)| {
                                Alternative::orders(ActKind::Take, vec![leg], vec![lot], uses)
                            }) {
                            Ok(alt) => alternatives.push(alt),
                            Err(reason) => {
                                complete_routes = false;
                                refuse(format!("take: {reason}"));
                            }
                        }
                    }
                }
                // Resting quotes at the own-side touch and one tick inside
                // it, sized to what the order's pool could reserve.
                if !m.resting {
                    continue;
                }
                let passive = if conditions.limit_mode(true, false).is_ok() {
                    Some(LimitMode::POST_ONLY)
                } else if conditions.limit_mode(false, false).is_ok() {
                    Some(LimitMode::GTC)
                } else {
                    None
                };
                let Some(mode) = passive else {
                    continue;
                };
                let (own, opp, round, inward) = if side == Side::Buy {
                    (&m.bids, &m.asks, Rounding::Down, m.tick.to_q())
                } else {
                    (&m.asks, &m.bids, Rounding::Up, m.tick.to_q().neg())
                };
                let Some(front) = own.first() else {
                    continue;
                };
                let touch = round.apply(&m.tick, &front.price);
                let mut candidate_limits: Vec<(Q, Option<Q>)> = vec![(touch.clone(), None)];
                let inside = touch.add(&inward);
                if !candidate_limits.iter().any(|(l, _)| *l == inside) {
                    candidate_limits.push((inside, None));
                }
                if let Some(anchors) =
                    reward_anchors.quotes.get(&(m.origin.clone(), m.key.clone(), side == Side::Buy))
                {
                    for a in anchors {
                        let aligned = round.apply(&m.tick, &a.limit);
                        if let Some(existing) =
                            candidate_limits.iter_mut().find(|(l, _)| *l == aligned)
                        {
                            existing.1 = a.knee_size.clone();
                        } else {
                            candidate_limits.push((aligned, a.knee_size.clone()));
                        }
                    }
                }
                for (limit, knee_size) in candidate_limits {
                    if !limit.is_positive() {
                        continue;
                    }
                    let crosses = match (side, opp.first()) {
                        (Side::Buy, Some(a)) => limit.compare(&a.price) != Cmp::Less,
                        (Side::Sell, Some(b)) => limit.compare(&b.price) != Cmp::Greater,
                        (_, None) => false,
                    };
                    if crosses {
                        continue;
                    }
                    let one = match bind_leg(m, side, mode, limit.clone(), m.lot.to_q(), false, inventory) {
                        Ok(bound) => bound,
                        Err(reason) => {
                            refuse(format!("quote: {reason}"));
                            continue;
                        }
                    };
                    // A base debit and a quote fee draw on different
                    // pools. Intersect their affordable counts in lots.
                    let debits = match super::joint::reservation(bankroll, std::slice::from_ref(&one.0)) {
                        Ok(debits) => debits,
                        Err(reason) => {
                            refuse(format!("quote: {reason}"));
                            continue;
                        }
                    };
                    let mut capacity: Option<Q> = None;
                    for (k, debit) in &debits {
                        let pool = &bankroll.pools[*k];
                        if debit.is_positive() {
                            let available = pool.available_cash.sub(&pool.maintenance_floor);
                            let lots = proposer::qmath::q_div(&available, debit).map_err(|e| e.to_string())?;
                            capacity = Some(match capacity {
                                Some(prior) => prior.min(&lots),
                                None => lots,
                            });
                        }
                    }
                    let Some(capacity) = capacity else {
                        refuse("quote: no pool reserves it".into());
                        continue;
                    };
                    let most = Rounding::Down.apply(&PosQ::one(), &capacity);
                    let max_qty = lot_mul(&m.lot, &most);
                    let range = match conditions.lots(&m.lot, &limit, &max_qty) {
                        Ok(range) => range,
                        Err(reason) => {
                            refuse(format!("quote: lot range: {reason}"));
                            continue;
                        }
                    };
                    if !most.is_positive() || !range.contains(&range.last) {
                        continue;
                    }
                    let chosen_lots = match &knee_size {
                        Some(knee) if knee.is_positive() => {
                            let knee_lots = Rounding::Up.apply(
                                &PosQ::one(),
                                &knee.over(exact::num::Sign::Pos, &m.lot),
                            );
                            knee_lots.max(&range.first).min(&range.last)
                        }
                        Some(_) | None => range.last,
                    };
                    match bind_leg(m, side, mode, limit, lot_mul(&m.lot, &chosen_lots), false, inventory)
                        .and_then(|(leg, lot, uses)| {
                            Alternative::orders(ActKind::PassiveQuote, vec![leg], vec![lot], uses)
                        }) {
                        Ok(alt) => alternatives.push(alt),
                        Err(reason) => refuse(format!("quote: {reason}")),
                    }
                }
            }
            if complete_routes {
                inputs.remember(&alternatives, start, reasons)?;
            }
        }
        // Conversion circuits across the scope's spot books.
        let spot: Vec<&LiveBook> = books
            .iter()
            .copied()
            .filter(|m| m.immediate && matches!(&*m.venue, Venue::Delivery(..)))
            .collect();
        let conversions = circuits(&spot, bankroll, inventory, refusals);
        if !conversions.is_empty() {
            alternatives.extend(conversions);
        }
        let bounds = Self::asset_bounds(bankroll, &books, &claims, &working, &alternatives, reward_anchors);
        let domain = worlds.compile(claims, &factors, &bounds)
            .map_err(|e| format!("world domain: {e}"))?;
        // The scope's Tier-1 surplus, where its books admit one.
        let claim_books: Vec<&LiveBook> = books
            .iter()
            .copied()
            .filter(|m| m.immediate && m.settlement.is_some())
            .collect();
        match surplus_basket(&domain, &claim_books, inventory) {
            Ok(Some(alt)) => alternatives.push(alt),
            Ok(None) => {}
            Err(reason) => *refusals.entry(format!("surplus: {reason}")).or_default() += 1,
        }
        let menu = Menu::build(
            cut, *at, now.clone(), chain, bankroll.numeraire.clone(),
            domain, inventory.clone(), reserved.clone(), alternatives, holdings,
            working.into_iter().map(|(w, _)| w).collect(),
        )?;
        Ok((menu, factors))
    }
}

fn lot_mul(lot: &PosQ, count: &Q) -> Q {
    lot.to_q().mul(count)
}

fn max_lots_posmag(q: &Q) -> Opt<PosMag> {
    let Q::Of {
        sign: exact::num::Sign::Pos,
        size,
    } = q
    else {
        return Opt::None;
    };
    if size.denom() != &PosMag::one() {
        return Opt::None;
    }
    Opt::Some {
        value: size.numer().clone(),
    }
}

fn vertex(vertices: &mut Vec<view::state::AccountKey>, book: &LiveBook, asset: Key) -> usize {
    let key = (book.origin.clone(), book.account.clone(), asset);
    match vertices.iter().position(|v| v == &key) {
        Some(idx) => idx,
        None => {
            vertices.push(key);
            vertices.len() - 1
        }
    }
}

/// Conversion circuits across spot books: a closed walk of exchanges at the
/// displayed touch that returns more of its first asset than it spends, by
/// `proposer::growth::conversion` (the exact best per-transfer factor), sized
/// to its first pool's cash. Every book or arc left out is counted.
fn circuits(
    markets: &[&LiveBook],
    bankroll: &BankrollState,
    routes: &PortfolioInventory,
    refusals: &mut BTreeMap<String, u64>,
) -> Vec<Alternative> {
    let mut refuse = |reason: String| *refusals.entry(reason).or_default() += 1;
    let mut vertices: Vec<view::state::AccountKey> = Vec::new();
    let mut arcs: Vec<ConvArc> = Vec::new();
    let mut arc_legs: Vec<(Leg, PosQ, Vec<RouteLadder>)> = Vec::new();
    for (res_idx, m) in markets.iter().enumerate() {
        let Venue::Delivery(_, exch) = &*m.venue else {
            continue;
        };
        let base_v = vertex(&mut vertices, m, scoped_key(exch.base.id()));
        let quote_v = vertex(&mut vertices, m, scoped_key(exch.quote.id()));
        for (side, level, from, to) in [
            (Side::Buy, m.asks.first(), quote_v, base_v),
            (Side::Sell, m.bids.first(), base_v, quote_v),
        ] {
            if !m.admits(side) {
                continue;
            }
            let Some(level) = level else {
                refuse("circuit: no displayed level on a side".into());
                continue;
            };
            let max_lots = match least_fills(&level.qty, &m.lot) {
                Opt::Some { value } => value,
                Opt::None => {
                    refuse("circuit: touch depth off the least-fill grid".into());
                    continue;
                }
            };
            let one = m.lot.to_q();
            let (leg, lot, uses) = match bind_leg(m, side, LimitMode::IOC, level.price.clone(), one.clone(), false, routes) {
                Ok(bound) => bound,
                Err(reason) => {
                    refuse(format!("circuit: {reason}"));
                    continue;
                }
            };
            let slice = [BookLevel {
                price: level.price.clone(),
                qty: one,
            }];
            let out = match leg.cash(&Course {
                slices: &slice,
                role: TermRole::Taker,
                unit: None,
            }) {
                Ok(out) => out,
                Err(reason) => {
                    refuse(format!("circuit: {reason}"));
                    continue;
                }
            };
            let mut spend = Q::zero();
            let mut receive = Q::zero();
            for p in &out.postings {
                if p.amount.is_negative() {
                    spend = p.amount.neg();
                } else if p.amount.is_positive() {
                    receive = p.amount.clone();
                }
            }
            let (
                Q::Of {
                    sign: exact::num::Sign::Pos,
                    size: spend,
                },
                Q::Of {
                    sign: exact::num::Sign::Pos,
                    size: receive,
                },
                Opt::Some { value: most },
            ) = (spend, receive, max_lots_posmag(&max_lots))
            else {
                refuse("circuit: an exchange that spends or receives nothing".into());
                continue;
            };
            arcs.push(ConvArc {
                from,
                to,
                resource: res_idx,
                exchange: Conversion {
                    spend,
                    receive,
                    lots: LotRange {
                        first: Q::one(),
                        last: Q::from_ratio(exact::num::Sign::Pos, most.into_mag(), PosMag::one()),
                    },
                },
            });
            arc_legs.push((leg, lot, uses));
        }
    }
    if arcs.is_empty() {
        return Vec::new();
    }
    let envelope = match separate_conversions(vertices.len(), &arcs) {
        Ok(envelope) => envelope,
        Err(reason) => {
            refuse(format!("circuit: {reason}"));
            return Vec::new();
        }
    };
    // An empty circuit is the certified absence of any improving walk.
    let Some(&first) = envelope.circuit.first() else {
        return Vec::new();
    };
    let (start_origin, start_account, start_asset) = &vertices[arcs[first].from];
    let available = bankroll
        .pools
        .iter()
        .find(|p| &p.origin == start_origin && &p.account == start_account && &p.asset == start_asset)
        .map(|p| p.available_cash.clone());
    let sized = match size_circuit(&arcs, &envelope.circuit, available.as_ref()) {
        Ok(Some(sized)) => sized,
        Ok(None) => {
            refuse("circuit: no funded size of the improving circuit".into());
            return Vec::new();
        }
        Err(reason) => {
            refuse(format!("circuit: {reason}"));
            return Vec::new();
        }
    };
    let mut legs = Vec::with_capacity(envelope.circuit.len());
    let mut lots = Vec::with_capacity(envelope.circuit.len());
    let mut uses = Vec::new();
    for (&slot, step) in envelope.circuit.iter().zip(&sized.steps) {
        let (base_leg, lot, base_uses) = &arc_legs[slot];
        match base_leg.with_quantity(lot.to_q().mul(&step.lots)) {
            Ok(leg) => legs.push(leg),
            Err(reason) => {
                refuse(format!("circuit: {reason}"));
                return Vec::new();
            }
        }
        lots.push(lot.clone());
        uses.extend(base_uses.iter().cloned());
    }
    match Alternative::orders(ActKind::ConversionCircuit, legs, lots, uses) {
        Ok(alt) => vec![alt],
        Err(reason) => {
            refuse(format!("circuit: {reason}"));
            Vec::new()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::world::PoolAccount;

    #[test]
    fn recorded_menu_reuses_order_commitment_and_rebinds_each_evidence_cut() {
        let (scoped, _, _) = crate::outcome::tests::decision::one_take(10);
        let menu = &scoped.menus[0];
        let batch = &menu.alternatives;
        let mut shared = batch.clone();
        let id = |rows: &Alternatives| compute_menu_id(menu.cut, &menu.chain, &menu.numeraire, rows);
        assert_eq!(menu.id, id(&shared));
        assert!(std::ptr::eq(batch.1.digest.get().unwrap(), shared.1.digest.get().unwrap()));
        assert_ne!(id(batch), compute_menu_id(menu.cut + 1, &menu.chain, &menu.numeraire, batch));
        assert_ne!(id(batch), compute_menu_id(menu.cut, &[1; 32], &menu.numeraire, batch));
        let mut other = menu.numeraire.clone();
        other.1.push(1);
        assert_ne!(id(batch), compute_menu_id(menu.cut, &menu.chain, &other, batch));
        shared[1].legs[0].quantity = shared[1].lots[0].to_q();
        assert!(shared.1.digest.get().is_none());
        assert_ne!(id(batch), id(&shared));
        assert_eq!(id(&shared), id(&Alternatives::from(shared.to_vec())));
        let mut reversed = shared.clone();
        reversed.swap(0, 1);
        assert_ne!(id(&reversed), id(&shared));
        shared.truncate(1);
        assert_ne!(id(&shared), id(batch));
        assert_eq!(menu.id, id(batch));
    }

    #[test]
    fn recorded_exchange_prefixes_match_native_depth_through_the_exhausted_touch() {
        let fold = crate::markout::tests::coinbase_book().0;
        let origin = "coinbase";
        let listing = fold.view().resolved_listing_by_code(origin, "BTC-USD").unwrap().agreement;
        let book = fold.folded().market.book(origin, &listing).unwrap();
        let at = fold.view().current_utc().unwrap();
        let full = view::liquidity::LiquidityInventory::for_orders(fold.folded(), &at, [(origin.into(), listing.clone())]);
        for (side, levels) in [(Side::Buy, &book.asks), (Side::Sell, &book.bids)] {
            let touch = levels.first().unwrap().qty;
            for qty in [touch.clone(), touch.add(&touch)] {
                let reach = match side {
                    Side::Buy => OrderReach { buy: qty.clone(), sell: Q::zero() },
                    Side::Sell => OrderReach { sell: qty.clone(), buy: Q::zero() },
                };
                let prefix = view::liquidity::LiquidityInventory::for_order_prefixes(
                    fold.view(), &fold.folded().market, &at,
                    [(origin.into(), listing.clone(), Some(reach))],
                );
                let mut left = qty;
                let mut count = 0;
                for level in levels.iter() {
                    if !left.is_positive() {
                        break;
                    }
                    let key = NativeRouteKey {
                        origin: origin.into(), listing: listing.clone(), side, price: level.price,
                    };
                    let a = full.route(&key).unwrap();
                    let b = prefix.route(&key).unwrap();
                    assert!(a.resource_key == b.resource_key && a.authoritative == b.authoritative);
                    assert!(a.native_observation == b.native_observation && a.records == b.records);
                    let capacity = &prefix.route_capacity(b.id).unwrap().capacity;
                    assert!(capacity == &level.qty && *capacity == full.route_capacity(a.id).unwrap().capacity);
                    left = left.sub(capacity);
                    count += 1;
                }
                assert_eq!(prefix.routes.len(), count);
            }
        }
    }

    fn recorded_delivery() -> (intake::Fold, LiveBook) {
        let (fold, _) = crate::markout::tests::coinbase_book();
        let origin = "coinbase";
        let agreement = fold.view().resolved_listing_by_code(origin, "BTC-USD").unwrap().agreement;
        let book = fold.folded().market.book(origin, &agreement).unwrap();
        let (venue, lot, tick, units, admits_sell) = Fold::venue(fold.view(), origin, &agreement).unwrap();
        let account = "wallet";
        let market = LiveBook {
            quotes: Vec::new(),
            account: account.into(),
            origin: origin.into(),
            key: scoped_key(agreement.id()),
            listing: Arc::new(fold.view().listing(&agreement).unwrap()),
            agreement,
            bids: book.bids.iter().collect(),
            asks: book.asks.iter().collect(),
            venue: Arc::new(venue.unwrap()),
            settlement: None,
            lot,
            tick,
            units,
            admits_buy: true,
            admits_sell,
            immediate: true,
            resting: false,
            plans: Arc::default(),
            compiled_scope: Default::default(),
            buy_routes: OnceLock::new(),
            sell_routes: OnceLock::new(),
        };
        (fold, market)
    }

    #[test]
    fn unchanged_scope_rebinds_cut_and_recompiles_on_depth_or_reward_changes() {
        let (fold, book) = recorded_delivery();
        let Venue::Delivery(_, exchange) = &*book.venue else { panic!("expected delivery") };
        let asset = scoped_key(exchange.quote.id());
        let funds = BankrollState::new(asset.clone(), vec![PoolAccount {
            origin: book.origin.clone(),
            account: book.account.clone(),
            asset,
            available_cash: book.asks[0].price.clone(),
            maintenance_floor: Q::zero(),
            numeraire_rate: Q::one(),
        }], vec![], vec![]).unwrap();
        let funding = funds.pools.clone().into();
        let name = (book.origin.clone(), book.key.clone());
        let now = fold.view().current_utc().unwrap();
        let stamp = fold.view().last_stamp().unwrap();
        let mut directory = directory::Directory::default();
        directory.insert(name.clone(), directory::Entry {
            books: vec![Arc::new(book)], refused: BTreeMap::new(),
        });
        let build = |directory: &directory::Directory, cut, rewards: &Anchors, funding: &Arc<[PoolAccount]>| {
            let (markets, mut refused) = directory.materialize();
            let inventory = Arc::new(view::liquidity::LiquidityInventory::for_orders(
                fold.folded(), &now, [(name.0.clone(), markets[0].agreement.clone())],
            ).into());
            let menu = Scoped::scope_menu(
                fold.view(), &funds, &LoweredJointRelation::default(), &BTreeMap::new(),
                &markets, &[0], Vec::new(), Vec::new(), &now, cut, &stamp, [0; 32],
                &inventory, &Arc::default(), &mut refused, rewards,
                &super::super::world::WorldCache::default(), funding,
            ).unwrap();
            assert!(Arc::ptr_eq(&inventory, &menu.inventory));
            (menu, refused)
        };
        let mut rewards = Anchors::default();
        let (first, refused) = build(&directory, 1, &rewards, &funding);
        assert!(first.alternatives.len() > 1);
        let (next, repeated) = build(&directory, 2, &rewards, &funding);
        assert_eq!(refused, repeated);
        assert_ne!(first.id, next.id);
        assert!(Arc::ptr_eq(&first.domain, &next.domain));
        assert!(first.alternatives.identity().ptr_eq(&next.alternatives.identity()));
        directory.clear_routes(&name);
        let (rebound, _) = build(&directory, 2, &rewards, &funding);
        assert!(!Arc::ptr_eq(&next.domain, &rebound.domain));
        assert_eq!(next.id, rebound.id);
        rewards.assets.insert(name.1.clone(), BTreeSet::from([funds.numeraire.clone()]));
        let (changed, _) = build(&directory, 2, &rewards, &funding);
        assert!(!Arc::ptr_eq(&rebound.domain, &changed.domain));
        let other = funds.pools.clone().into();
        let (fresh, _) = build(&directory, 2, &rewards, &other);
        assert!(!Arc::ptr_eq(&fresh.domain, &changed.domain));
        assert_eq!(fresh.id, changed.id);
    }

    #[test]
    fn recorded_delivery_reach_stops_at_the_last_fundable_lot_on_each_side() {
        let (_, market) = recorded_delivery();
        let origin = market.origin.as_str();
        let account = market.account.as_str();
        let Venue::Delivery(terms, exchange) = &*market.venue else { panic!("expected delivery") };
        let usd = scoped_key(exchange.quote.id());
        let qty = market.lot.to_q();
        let ask = &market.asks[0].price;
        let bid = &market.bids[0].price;
        let base = qty.mul(&terms.contract_size);
        let quote = Rounding::Up.apply(&terms.balance_grid, &base.mul(ask));
        for count in [0, 1, 3] {
            let lots = Q::from_u64(count);
            let pools = [(usd.clone(), &quote), (scoped_key(exchange.base.id()), &base)]
                .into_iter()
                .map(|(asset, debit)| PoolAccount {
                    origin: origin.into(),
                    account: account.into(),
                    asset,
                    available_cash: debit.mul(&lots.add(&Q::one())),
                    maintenance_floor: debit.clone(),
                    numeraire_rate: Q::one(),
                })
                .collect();
            let funds = BankrollState::new(usd.clone(), pools, vec![], vec![]).unwrap();
            assert!(delivery_reach(&market, &funds, Side::Buy, ask).unwrap() == qty.mul(&lots));
            assert!(delivery_reach(&market, &funds, Side::Sell, bid).unwrap() == qty.mul(&lots));
        }
    }

    #[test]
    fn only_posting_assets_expand_the_scope_and_displayed_marks_take_precedence() {
        let key = |name: &[u8]| (b"asset".to_vec(), name.to_vec());
        let usd = key(b"USD");
        let token = key(b"token");
        let credit = key(b"credit");
        let pools = [usd.clone(), token.clone(), credit.clone(), key(b"unrelated")]
            .into_iter()
            .map(|asset| PoolAccount {
                origin: "venue".into(),
                account: "wallet".into(),
                asset,
                available_cash: Q::one(),
                numeraire_rate: Q::one(),
                maintenance_floor: Q::zero(),
            })
            .collect();
        let bankroll = BankrollState::new(usd.clone(), pools, vec![], vec![]).unwrap();
        assert!(can_spend(&bankroll, "venue", "wallet", &token));
        assert!(!can_spend(&bankroll, "venue", "other", &token));
        assert!(!can_spend(&bankroll, "venue", "wallet", &key(b"absent")));
        let empty = Scoped::asset_bounds(&bankroll, &[], &[], &[], &[], &Anchors::default());
        assert!(empty.is_empty());
        let used = BTreeSet::from([usd, token.clone(), credit.clone()]);
        let bid = Q::from_u64(2);
        let mut bounds = BTreeMap::from([(token.clone(), [Q::zero(), bid.clone()])]);
        Scoped::include_pool_marks(&bankroll, &used, &mut bounds);
        assert_eq!(bounds.len(), 2);
        assert!(bounds[&token][1] == bid);
        assert!(bounds[&credit][1] == Q::one());
        let marks: Vec<_> = bounds.into_iter().collect();
        let domain = WorldDomain::compile(vec![], &[], &marks).unwrap();
        assert_eq!(domain.worlds.len(), 4);
    }
}
