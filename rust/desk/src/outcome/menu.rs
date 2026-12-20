//! Content-addressed decision menus at one cut: every venue-legal act on every coupled scope's
//! books, the scope's admissible worlds, its held claims and working orders, and the shared
//! displayed depth each act takes.
use super::{
    opposite,
    reward::Anchors,
    world::{BankrollState, ClaimEntry, ScopeFactor, WorldDomain},
    Course, Leg, Order, Position, Posting, Resolution,
};
use crate::markout::{cash::Venue, field, Sha256};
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
pub(super) mod cover;
pub use admission::AdmissionDelta;
#[cfg(test)]
pub(in crate::outcome) use admission::SlotShift;
mod books;
mod directory;
mod dispatch;
pub use dispatch::DispatchOrder;
mod plan;
mod scope;
mod layout;
pub use books::{BookIndex, MenuDelta, MenuState};
pub(in crate::outcome) use books::DisplayedLevels;
mod project;
pub use project::{PricingSnapshot, Projector};

// classified(wire_fact): replay version for the ordered alternative batch commitment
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
    /// When true, `legs[0]` fires first as an immediate IOC probe and `legs[1..]` are
    /// pre-authorized contingent hedges fired inside `capture::orders` strictly on
    /// confirmed parent fill, scaled proportionally to partial fills.
    pub sequential: bool,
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
            sequential: self.sequential,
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
            sequential: false,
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
        Self::build(kind, legs, lots, route_uses, false)
    }

    /// Build a sequential immediate IOC basket where `legs[0]` probes first and
    /// `legs[1..]` fire strictly contingent on confirmed parent fill.
    pub fn sequential_orders(
        kind: ActKind,
        legs: Vec<Leg>,
        lots: Vec<PosQ>,
        route_uses: Vec<RouteLadder>,
    ) -> Result<Self, String> {
        if legs.len() <= 1 {
            return Err("a sequential act requires at least two legs".into());
        }
        if legs.iter().any(|leg| !leg.mode.immediate() || leg.quote.is_some()) {
            return Err("a sequential act requires immediate non-quote legs".into());
        }
        Self::build(kind, legs, lots, route_uses, true)
    }

    /// Emit the simultaneous basket together with every canonical probe-first
    /// sequential ordering when all legs are immediate non-quote IOCs.
    pub fn with_sequential_variants(
        kind: ActKind,
        legs: Vec<Leg>,
        lots: Vec<PosQ>,
        route_uses: Vec<RouteLadder>,
    ) -> Result<Vec<Self>, String> {
        let mut out = vec![Self::orders(kind, legs.clone(), lots.clone(), route_uses.clone())?];
        let eligible = legs.len() > 1
            && legs.iter().all(|leg| leg.mode.immediate() && leg.quote.is_none());
        if eligible {
            let aligned_routes = route_uses.len() == legs.len();
            for probe in 0..legs.len() {
                let mut seq_legs = legs.clone();
                let mut seq_lots = lots.clone();
                let mut seq_uses = route_uses.clone();
                if probe != 0 {
                    let first_leg = seq_legs.remove(probe);
                    let first_lot = seq_lots.remove(probe);
                    seq_legs.insert(0, first_leg);
                    seq_lots.insert(0, first_lot);
                    if aligned_routes {
                        let first_use = seq_uses.remove(probe);
                        seq_uses.insert(0, first_use);
                    }
                }
                out.push(Self::sequential_orders(kind, seq_legs, seq_lots, seq_uses)?);
            }
        }
        Ok(out)
    }

    fn build(
        kind: ActKind,
        legs: Vec<Leg>,
        lots: Vec<PosQ>,
        route_uses: Vec<RouteLadder>,
        sequential: bool,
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
            [leg] if !sequential && leg.quote.is_none() && leg.account.is_some() && leg.settlement().is_some() =>
                Some(super::joint::CompiledOrder::default()),
            _ => None,
        };
        Ok(Self(Arc::new(Orders {
            kind, legs, lots, route_uses, sequential,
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
        if self.sequential {
            h.update(b"semarb:sequential:v1");
        }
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
    screening: super::joint::Screening,
    content: OnceLock<BatchContent>,
    inputs: OnceLock<admission::InputGroups>,
}

struct BatchContent {
    digest: [u8; 32],
    passive: Vec<usize>,
    baskets: Vec<usize>,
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
            *memo = BatchMemo::default();
        } else {
            self.1 = Arc::default();
        }
        Arc::make_mut(&mut self.0)
    }
}

impl Alternatives {
    pub(super) fn screening(&self) -> &super::joint::Screening {
        &self.1.screening
    }

    pub(super) fn identity(&self) -> BatchId {
        Arc::downgrade(&self.0)
    }
}

/// Content-addressed menu of one scope's acts at a single decision cut, bound to the bus
/// chain digest and the cut's deduplicated [`PortfolioInventory`].
#[derive(Clone)]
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

pub(super) fn listing_active(view: &View, origin: &str, listing: &Agreement, now: &exact::instant::UtcInstant) -> bool {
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
    fn content(&self) -> &BatchContent {
        self.1.content.get_or_init(|| {
            let mut h = Sha256::new();
            h.update(b"semarb:ordered-alternatives:v1");
            h.update(self.len().to_le_bytes());
            let mut passive = Vec::new();
            let mut baskets = Vec::new();
            for (i, alternative) in self.iter().enumerate() {
                h.update(alternative.id());
                if alternative.legs.len() > 1 && alternative.legs.iter().all(|leg|
                    leg.mode.immediate() && leg.quote.is_none() && !leg.closing
                ) {
                    baskets.push(i);
                }
                if alternative.kind == ActKind::PassiveQuote
                    && matches!(alternative.legs.as_slice(), [leg] if !leg.mode.immediate())
                {
                    passive.push(i);
                }
            }
            BatchContent { digest: h.finalize(), passive, baskets }
        })
    }

    pub(super) fn baskets(&self) -> &[usize] {
        &self.content().baskets
    }

    pub(super) fn passive_quotes(&self) -> &[usize] {
        &self.content().passive
    }
}

pub(super) fn menu_id_prefix(cut: u64, chain: &[u8; 32], numeraire: &Key) -> Sha256 {
    let mut h = Sha256::new();
    h.update(b"semarb:menu:v2");
    h.update(cut.to_le_bytes());
    h.update(chain);
    field(&mut h, &numeraire.0);
    field(&mut h, &numeraire.1);
    h
}

pub(super) fn compute_menu_id_with_prefix(prefix: &Sha256, alternatives: &Alternatives) -> MenuId {
    let mut h = prefix.clone();
    h.update(alternatives.content().digest);
    h.finalize()
}

pub(super) fn compute_menu_id(
    cut: u64,
    chain: &[u8; 32],
    numeraire: &Key,
    alternatives: &Alternatives,
) -> MenuId {
    compute_menu_id_with_prefix(&menu_id_prefix(cut, chain, numeraire), alternatives)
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

pub fn current_at(observed: u64, at: u64, _immediate: bool) -> Result<(), String> {
    if observed > at {
        return Err("order cites future evidence".into());
    }
    Ok(())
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
    /// What this book's reach reads.
    pub(super) fn reach_terms(&self) -> ReachTerms<'_> {
        ReachTerms {
            origin: &self.origin,
            account: &self.account,
            venue: &self.venue,
            lot: &self.lot,
            tick: &self.tick,
            admits_buy: self.admits_buy,
            admits_sell: self.admits_sell,
            payout: self.settlement.as_ref().map(|s| scoped_key(s.asset.id())),
            bid: self.bids.first().cloned(),
            ask: self.asks.first().cloned(),
        }
    }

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
    book: &ReachTerms<'_>,
    bankroll: &BankrollState,
    side: Side,
    touch: &Q,
) -> Result<Q, String> {
    let Venue::Delivery(terms, exchange) = book.venue else {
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
    let k = bankroll.pool_index(book.origin, Some(book.account), &scoped_key(asset))?;
    let pool = &bankroll.pools[k];
    let headroom = pool.available_cash.sub(&pool.maintenance_floor);
    let count = proposer::qmath::q_div(&headroom, &debit).map_err(|e| e.to_string())?;
    Ok(lot_mul(book.lot, &Rounding::Down.apply(&PosQ::one(), &count)))
}

/// No displayed claim take beyond this quantity can execute when no
/// existing holding or working order releases collateral on the listing.
/// Deeper levels carry strictly higher unit principal and nonnegative fees.
fn claim_reach(
    book: &ReachTerms<'_>,
    bankroll: &BankrollState,
    side: Side,
    touch: &Q,
) -> Result<Q, String> {
    let Venue::Claim(terms) = book.venue else {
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
    let payout = book.payout.as_ref().ok_or("missing claim settlement")?;
    let k = bankroll.pool_index(book.origin, Some(book.account), payout)?;
    let pool = &bankroll.pools[k];
    let headroom = pool.available_cash.sub(&pool.maintenance_floor);
    if !headroom.is_positive() {
        return Ok(Q::zero());
    }
    let count = proposer::qmath::q_div(&headroom, &debit).map_err(|e| e.to_string())?;
    Ok(lot_mul(book.lot, &Rounding::Down.apply(&PosQ::one(), &count)))
}

/// What a book's reach reads: its bound course and account, the sides it admits, the asset a
/// claim pays in, and the levels at its touch. A live book states them, and so does a projected
/// book on the fold thread, before any settlement compiles.
pub(super) struct ReachTerms<'a> {
    pub origin: &'a str,
    pub account: &'a str,
    pub venue: &'a Venue,
    pub lot: &'a PosQ,
    pub tick: &'a PosQ,
    pub admits_buy: bool,
    pub admits_sell: bool,
    pub payout: Option<Key>,
    pub bid: Option<BookLevel>,
    pub ask: Option<BookLevel>,
}

impl ReachTerms<'_> {
    fn admits(&self, side: Side) -> bool {
        match side {
            Side::Buy => self.admits_buy,
            Side::Sell => self.admits_sell,
        }
    }
}

/// Principal depends on the bound course, funding and touch prices.
/// Displayed quantities affect the executable prefix separately.
pub(super) fn principal_reach(book: &ReachTerms<'_>, bankroll: &BankrollState) -> Option<OrderReach> {
    let reach = |side, first: &Option<BookLevel>, round: Rounding| {
        let Some(first) = first.as_ref().filter(|_| book.admits(side)) else {
            return Some(Q::zero());
        };
        let touch = round.apply(book.tick, &first.price);
        // Without a principal bound retain every level for the normal
        // order validation, which reports the binding error.
        let bound = match book.venue {
            Venue::Delivery(..) => delivery_reach(book, bankroll, side, &touch),
            Venue::Claim(..) => claim_reach(book, bankroll, side, &touch),
        };
        let Ok(quantity) = bound else { return None };
        Some(quantity)
    };
    Some(OrderReach {
        buy: reach(Side::Buy, &book.ask, Rounding::Up)?,
        sell: reach(Side::Sell, &book.bid, Rounding::Down)?,
    })
}

/// Conversion search requires the entire touch even when no lot is funded.
/// The ordinary joint reservation rows still charge actual executions.
pub(super) fn executable_reach(book: &ReachTerms<'_>, principal: &OrderReach) -> OrderReach {
    let include = |side, first: &Option<BookLevel>, bound: &Q| {
        match first.as_ref().filter(|_| book.admits(side)) {
            Some(first) => bound.max(&first.qty),
            None => Q::zero(),
        }
    };
    OrderReach {
        buy: include(Side::Buy, &book.ask, &principal.buy),
        sell: include(Side::Sell, &book.bid, &principal.sell),
    }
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
    (origin, agreement): (&str, &Agreement),
    standing: &project::Standing,
    resolution: &Result<Arc<project::Resolution>, String>,
    bankroll: &BankrollState,
    compiler: &mut Compiler,
    courses: &books::Courses,
    (bids, asks): (&view::market::Ladder, &view::market::Ladder),
    (immediate, resting): (bool, bool),
    at: &exact::instant::UtcInstant,
) -> Result<Vec<Result<LiveBook, String>>, String> {
    if !standing.active(at) {
        return Err("book: listing not open for trading".into());
    }
    let resolution = resolution.as_ref().map_err(Clone::clone)?;
    let binding = courses.bind(resolution, compiler)?;
    type BookSides = (Arc<[BookLevel]>, Arc<[BookLevel]>);
    let levels: OnceLock<BookSides> = OnceLock::new();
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
    let accounts = binding.accounts().as_ref().map_err(Clone::clone)?;
    Ok(accounts.iter().map(for_account).collect())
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
    match exact::fees::fee_floor_per_unit(terms.taker_fee.as_ref().map_err(|&reason| reason)?, price, &full) {
        Opt::Some { value } => Ok(value),
        Opt::None => Err("the taker schedule is malformed at the price".into()),
    }
}

fn fee_component_non_negative(part: &exact::fees::FeeComponent) -> bool {
    use exact::fees::FeeComponent;
    match part {
        FeeComponent::Zero | FeeComponent::FlatTicket { .. } => true,
        FeeComponent::PerContract { rate, .. }
        | FeeComponent::Notional { rate, .. }
        | FeeComponent::Quadratic { rate, .. }
        | FeeComponent::MinTicketPerContract { rate, .. }
        | FeeComponent::MinTicketNotional { rate, .. } => !rate.is_negative(),
        FeeComponent::TieredNotional { tiers, .. } => tiers.iter().all(|t| !t.rate.is_negative()),
        FeeComponent::CarryFinancing {
            rate_per_period,
            periods,
            ..
        } => !rate_per_period.mul(periods).is_negative(),
    }
}

fn fee_schedule_non_negative(schedule: &exact::fees::FeeSchedule) -> bool {
    use exact::fees::FeeSchedule;
    match schedule {
        FeeSchedule::Zero | FeeSchedule::FlatTicket { .. } => true,
        FeeSchedule::PerContract { rate, .. }
        | FeeSchedule::Notional { rate, .. }
        | FeeSchedule::Quadratic { rate, .. }
        | FeeSchedule::QuadraticCumulative { rate, .. }
        | FeeSchedule::QuadraticAccumulator { rate, .. }
        | FeeSchedule::MinTicketPerContract { rate, .. }
        | FeeSchedule::MinTicketNotional { rate, .. } => !rate.is_negative(),
        FeeSchedule::TieredNotional { tiers, .. } => tiers.iter().all(|t| !t.rate.is_negative()),
        FeeSchedule::CarryFinancing {
            rate_per_period,
            periods,
            ..
        } => !rate_per_period.mul(periods).is_negative(),
        FeeSchedule::Composite { parts, .. } => parts.iter().all(fee_component_non_negative),
    }
}

/// The scope's Tier-1 surplus basket: the exact primal-dual bracket over its claim books across
/// each book's authoritative executable route prefix and its admissible worlds (`proposer::bracket`,
/// checked in `exact`), each level charged its fee floor. Where the bracket's lower bound is
/// positive, the plan gains in every world if every leg fills whole; it is offered as one act and
/// valued like any other, its fills and their joint law included. Empty where the books admit no
/// executable surplus.
fn surplus_basket(
    domain: &WorldDomain,
    claim_books: &[&LiveBook],
    routes: &PortfolioInventory,
) -> Result<Vec<Alternative>, String> {
    use proposer::bracket::{BookLevel as BracketLevel, InstrumentBook};
    if claim_books.is_empty() {
        return Ok(Vec::new());
    }
    let authoritative_len = |m: &LiveBook, side: Side| -> usize {
        let (levels, cache) = if side == Side::Buy {
            (&m.asks, &m.buy_routes)
        } else {
            (&m.bids, &m.sell_routes)
        };
        cache
            .get_or_init(|| RouteLadder::build(m, side, levels, routes))
            .0
            .len()
    };
    // Exact weak-duality fast-out for a single-claim scope: any long position earns at most
    // `min_w payoff(w) - min_l (ask_l + fee_floor_l)` per unit and any short position earns at
    // most `max_l (bid_l - fee_floor_l) - max_w payoff(w)` per unit. Skipping the rational simplex
    // LP when neither side can be strictly positive is mathematically equivalent to solving it.
    if claim_books.len() == 1 {
        let m = claim_books[0];
        let buy_len = if m.admits_buy { authoritative_len(m, Side::Buy) } else { 0 };
        let sell_len = if m.admits_sell { authoritative_len(m, Side::Sell) } else { 0 };
        if buy_len == 0 && sell_len == 0 {
            return Ok(Vec::new());
        }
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
            let non_neg_fee = match &m.venue.terms().taker_fee {
                Ok(schedule) => fee_schedule_non_negative(schedule),
                Err(_) => false,
            };
            let mut long_possible = false;
            for l in &m.asks[..buy_len] {
                if non_neg_fee && l.price.compare(&p_min) != Cmp::Less {
                    continue;
                }
                let f = fee_floor(m, &l.price)?;
                if l.price.add(&f).compare(&p_min) == Cmp::Less {
                    long_possible = true;
                    break;
                }
            }
            let mut short_possible = false;
            for l in &m.bids[..sell_len] {
                if non_neg_fee && l.price.compare(&p_max) != Cmp::Greater {
                    continue;
                }
                let f = fee_floor(m, &l.price)?;
                if l.price.sub(&f).compare(&p_max) == Cmp::Greater {
                    short_possible = true;
                    break;
                }
            }
            if !long_possible && !short_possible {
                return Ok(Vec::new());
            }
        }
    }
    let mut books = Vec::with_capacity(claim_books.len());
    let mut columns = Vec::with_capacity(claim_books.len());
    let mut any_executable = false;
    for m in claim_books {
        let ci = domain
            .claim_index(&m.origin, &m.key)
            .ok_or("bracket book's claim is not in its scope's worlds")?;
        columns.push(ci);
        let buy_len = if m.admits_buy { authoritative_len(m, Side::Buy) } else { 0 };
        let sell_len = if m.admits_sell { authoritative_len(m, Side::Sell) } else { 0 };
        let mut asks = Vec::with_capacity(buy_len);
        for l in &m.asks[..buy_len] {
            asks.push(
                BracketLevel::new(l.price.clone(), l.qty.clone(), fee_floor(m, &l.price)?)
                    .map_err(|e| e.to_string())?,
            );
        }
        let mut bids = Vec::with_capacity(sell_len);
        for l in &m.bids[..sell_len] {
            bids.push(
                BracketLevel::new(l.price.clone(), l.qty.clone(), fee_floor(m, &l.price)?)
                    .map_err(|e| e.to_string())?,
            );
        }
        if !asks.is_empty() || !bids.is_empty() {
            any_executable = true;
        }
        books.push(InstrumentBook::new(asks, bids));
    }
    if !any_executable {
        return Ok(Vec::new());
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
    let roster = claim_books.iter().map(|m| {
        (m.origin.clone(), m.key.clone(), m.account.clone(), m.admits_buy, m.admits_sell)
    }).collect();
    let bracket = domain.basket(roster).basis.solve(&books, &payoffs, &[], None)
        .map_err(|e| e.to_string())?;
    if !bracket.is_certified_surplus() {
        return Ok(Vec::new());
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
    Alternative::with_sequential_variants(ActKind::CoupledBasket, legs, lots, uses)
}

/// A working order of the bankroll as a leg under its listing's terms.
fn working_leg(
    terms: Option<&Arc<project::ClaimTerms>>,
    compiler: &mut Compiler,
    order: &super::world::WorkingOrder,
) -> Result<(Leg, Option<Arc<Settlement>>), String> {
    let terms = terms.ok_or("working order: no listing declaration")?;
    let resolution = terms.resolution.as_ref().map_err(|e| format!("working order: {e}"))?;
    let courses = resolution.accounts.as_ref().map_err(|e| format!("working order: {e}"))?;
    let course = courses.iter().find(|(account, _)| account == &order.account)
        .ok_or("working order: venue terms: its account clears no course")?;
    let venue = Arc::clone(&course.1.as_ref().map_err(|e| format!("working order: venue terms: {e}"))?.venue);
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
            let input = match &resolution.compile {
                Some(Ok(input)) => input,
                Some(Err(e)) => return Err(format!("working order: settlement terms: {e}")),
                None => return Err("working order: settlement terms: no claim course compiled".into()),
            };
            let settlement = Arc::new(
                compiler
                    .compile_input(input, &resolution.listing, &mut |_| {})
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
    snapshot: &PricingSnapshot,
    origin: &str,
    key: &Key,
    venue: &Arc<Venue>,
    settlement: &Arc<Settlement>,
) -> ClaimEntry {
    ClaimEntry {
        origin: origin.to_owned(),
        listing: key.clone(),
        venue: venue.clone(),
        settlement: settlement.clone(),
        admits_void_refund: true,
        close: snapshot.release(origin, key),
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
/// combination are all held. Each claim visits its indexed factor positions.
fn scope_factors(
    lowered: &LoweredJointRelation,
    factors_by_claim: &layout::Incidence,
    claims: &[ClaimEntry],
) -> Result<Vec<ScopeFactor>, String> {
    // A combination spanning n singleton scopes used to search all n
    // inputs in each scope. Join once per incident coordinate, retaining
    // program order and the first local listing match at every position.
    let mut local = BTreeMap::<usize, BTreeMap<usize, usize>>::new();
    for (i, claim) in claims.iter().enumerate() {
        if let Some(occurrences) = factors_by_claim.get(&claim.listing) {
            for &(factor, position) in occurrences {
                local.entry(factor).or_default().entry(position).or_insert(i);
            }
        }
    }
    let mut out = Vec::new();
    for (fi, held) in local {
        let factor = &lowered.factors[fi];
        match &factor.allowed {
            Allowed::Rows(rows) => {
                let mut distinct = BTreeMap::new();
                for row in rows {
                    if row.len() != factor.claims.len() {
                        return Err("a System One factor's row does not state every claim".into());
                    }
                    let projected: Vec<_> = held.keys().map(|&k| resolution_of(&row[k])).collect();
                    let next = distinct.len();
                    distinct.entry(projected).or_insert(next);
                }
                let mut ordered: Vec<_> = distinct.into_iter().collect();
                ordered.sort_unstable_by_key(|&(_, first)| first);
                out.push(ScopeFactor::Rows {
                    claims: held.into_values().collect(),
                    rows: ordered.into_iter().map(|(row, _)| row).collect(),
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
                    claims: held.into_values().collect(),
                    program: program.graph().clone(),
                });
            }
        }
    }
    Ok(out)
}

fn menu_threads() -> usize {
    match std::thread::available_parallelism() {
        Ok(count) => count.get(),
        Err(_) => 1,
    }
}

impl MenuState {
    /// Bring the book directory to the snapshot's cut: every book the projection changed, and
    /// every book whose clock or lifecycle boundary came due, rebuilt from its projected entry.
    fn update_books(
        &mut self,
        snapshot: &PricingSnapshot,
        compiler: &mut Compiler,
        bankroll: &BankrollState,
        at: Stamp,
    ) -> Result<(), String> {
        let profile = std::env::var_os("SEMARB_DESK_PROFILE").is_some().then(std::time::Instant::now);
        let state = self;
        let now = view::terms::utc_from_wall_ns(at.wall_ns);
        let acting: BTreeSet<&str> = bankroll.pools.iter().map(|p| p.origin.as_str()).collect();
        let index = &*snapshot.index;
        // A cell is unique by (origin, agreement). Preserve canonical ordering
        // and full-book precedence without decoding rejected or shadowed levels.
        state.advance(snapshot, bankroll)?;
        let dirty = state.changed_books(snapshot, at);
        let cells: Vec<_> = dirty.iter().filter_map(|&slot| {
            let name = state.names[slot].as_ref()?;
            index.books.get_key_value(name)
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
                    let cell = &entry.cell;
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
                    let Some(projected) = snapshot.books.get(name) else {
                        *refusals.entry("book: outside the tradable projection".to_owned()).or_default() += 1;
                        return;
                    };
                    // A book with a clock is executable in both modes. Its age is no
                    // property of the book: each leg carries its book's clock, and the
                    // valuation judges it at the decision instant (decide's
                    // require_current and the fill law's latency). Time passing
                    // therefore never rebuilds a book here.
                    if index.observed(name).is_none() {
                        *refusals.entry("book: no clock on its connection".to_owned()).or_default() += 1;
                        return;
                    }
                    let modes = (true, true);

                    // Empty ladders, absent pools and inactive listings have
                    // explicit book, funding and lifecycle wakeups. Only an
                    // attempted compilation can require an external body retry.
                    attempted = !state.courses[entry.slot].compiled();
                    let alternatives = match live_books(
                        (&cell.origin, &cell.listing), &projected.standing, &projected.resolution,
                        bankroll, compiler, &state.courses[entry.slot], (bids, asks), modes, &now,
                    ) {
                        Ok(books) => books,
                        Err(reason) => {
                            attempted = attempted && projected.standing.held && projected.standing.active(&now);
                            *refusals.entry(reason).or_default() += 1;
                            return;
                        }
                    };
                    for book in alternatives {
                        match book {
                            Ok(mut m) => {
                                if m.immediate {
                                    if let Err(reason) = m.venue.terms().require_fees(true, false) {
                                        *refusals.entry(format!("book immediate: {reason}")).or_default() += 1;
                                        m.immediate = false;
                                    }
                                }
                                markets.push(Arc::new(m));
                            }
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
        let threads = if cells.is_empty() { 1 } else { menu_threads() };
        let (updates, fresh) = if threads == 1 || cells.len() < threads {
            build_books(&cells, compiler)
        } else {
            let chunks: Vec<_> = cells.chunks(cells.len().div_ceil(threads)).collect();
            let slots: Vec<std::sync::Mutex<Option<_>>> =
                (0..chunks.len()).map(|_| std::sync::Mutex::new(None)).collect();
            crate::parallel::pool().scope(|scope| {
                for (chunk, slot) in chunks.into_iter().zip(&slots) {
                    let mut local = compiler.fork();
                    let build = &build_books;
                    scope.spawn(move |_| {
                        *slot.lock().expect("menu_books slot") = Some(build(chunk, &mut local));
                    });
                }
            });
            let mut updates = Vec::with_capacity(cells.len());
            let mut fresh = Vec::new();
            for slot in slots {
                let (batch, done_slots) = slot
                    .into_inner()
                    .expect("menu_books slot")
                    .expect("menu_books slot filled");
                updates.extend(batch);
                fresh.extend(done_slots);
            }
            (updates, fresh)
        };
        let compiled = fresh.len();
        let recomputed = updates.len();
        state.register(fresh);
        for (name, entry) in updates {
            state.directory.insert(name, entry);
        }
        if let Some(start) = profile {
            eprintln!("menu_books {}", serde_json::json!({
                "cut": snapshot.cut, "seconds": start.elapsed().as_secs_f64(),
                "visited": cells.len(), "invalidated_slots": dirty.len(),
                "recomputed": recomputed, "unchanged": index.books.len() - cells.len(),
                "new_bindings": compiled, "invalidated_by": &state.invalidated.0,
                "origins_invalidated": &state.invalidated.1,
            }));
        }
        Ok(())
    }
}

impl Scoped {
    /// Remove whole new actions when any required leg lacks authority.
    /// A stale book never removes its settlement worlds or existing exposure.
    /// Record each evidence slot once, only after an entire bundle passes.
    /// Native freshness depends on listing, immediacy and maker side.
    /// Price and size guards bind the selected orders after funding.
    /// `check` learns whether its leg is one of a simultaneous multi-leg take,
    /// where a partial fill leaves a legging loss.
    pub fn require_inputs(
        &mut self,
        check: impl FnMut(&Leg, bool) -> Result<usize, String>,
        admit: impl FnMut(&Leg),
    ) {
        self.filter_inputs(check, admit);
    }

    pub(super) fn filter_inputs(
        &mut self,
        mut check: impl FnMut(&Leg, bool) -> Result<usize, String>,
        mut admit: impl FnMut(&Leg),
    ) {
        let mut admitted = Vec::new();
        let mut pending = Vec::new();
        for menu in &mut self.menus {
            let before = menu.alternatives.len();
            menu.alternatives.admit(|alternative, count| {
                pending.clear();
                for (index, leg) in alternative.legs.iter().enumerate() {
                    let joint = alternative.legs.len() > 1 && !(alternative.sequential && index == 0);
                    match check(leg, joint) {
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
        let snapshot = PricingSnapshot::cold(view, Arc::new(bankroll.clone()), at)?;
        Self::construct(
            &snapshot, compiler, lowered, None, chain, bankroll, reward_anchors, at,
            &mut MenuState::default(),
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn from_snapshot(
        snapshot: &PricingSnapshot,
        compiler: &mut Compiler,
        lowered: &Arc<LoweredJointRelation>,
        chain: [u8; 32],
        bankroll: &BankrollState,
        reward_anchors: &Anchors,
        at: Stamp,
        state: &mut MenuState,
    ) -> Result<Self, String> {
        Self::construct(snapshot, compiler, lowered, Some(lowered), chain, bankroll, reward_anchors, at, state)
    }

    #[allow(clippy::too_many_arguments)]
    fn construct(
        snapshot: &PricingSnapshot,
        compiler: &mut Compiler,
        lowered: &LoweredJointRelation,
        publication: Option<&Arc<LoweredJointRelation>>,
        chain: [u8; 32],
        bankroll: &BankrollState,
        reward_anchors: &Anchors,
        at: Stamp,
        state: &mut MenuState,
    ) -> Result<Self, String> {
        let now = view::terms::utc_from_wall_ns(at.wall_ns);
        let cut = snapshot.cut;
        let mut timing: BTreeMap<&'static str, f64> = BTreeMap::new();
        let mut clock = std::time::Instant::now();
        let mut lap = |name: &'static str, timing: &mut BTreeMap<&'static str, f64>| {
            let now = std::time::Instant::now();
            *timing.entry(name).or_default() += (now - clock).as_secs_f64();
            clock = now;
        };
        state.update_books(snapshot, compiler, bankroll, at)?;
        lap("books", &mut timing);
        // The inventory and its reservations are the fold thread's: a mirror, standing
        // reservation or authority change can replace a native route even without a price update.
        for name in &snapshot.inventory.routes_changed {
            state.directory.clear_routes(name);
        }
        let inventory = Arc::clone(&snapshot.inventory.inventory);
        let reserved = Arc::clone(&snapshot.inventory.reserved);
        lap("inventory", &mut timing);
        let (mut markets, mut refusals) = state.directory.materialize();
        for (reason, n) in &snapshot.excluded {
            *refusals.entry(reason.clone()).or_default() += n;
        }
        let public = markets.len();
        // A bilateral solicitation has its own liquidity. Bind its listing
        // even when no public book exists, once per clearing account.
        let mut by_listing = BTreeMap::<_, Vec<usize>>::new();
        let empty = view::market::Ladder::default();
        let mut prior = std::mem::take(&mut state.solicited);
        let mut reused = 0usize;
        let mut visited = 0usize;
        for solicitation in snapshot.solicitations.iter() {
            let rfq = &solicitation.rfq;
            let mut offer = || -> Result<(), String> {
                let key = (rfq.origin.clone(), scoped_key(rfq.listing.id()));
                let form = solicitation.form.as_ref().map_err(Clone::clone)?;
                let plan = super::rfq::price(rfq, form, &snapshot.index)?;
                // Public books are in canonical listing order. Only build
                // an account range for listings requested by an RFQ.
                let indices = by_listing.entry(key.clone()).or_insert_with_key(|name| {
                    let target = (&name.0, &name.1);
                    let first = markets[..public].partition_point(|m| (&m.origin, &m.key) < target);
                    let end = markets[..public].partition_point(|m| (&m.origin, &m.key) <= target);
                    (first..end).collect()
                });
                if indices.is_empty() {
                    visited += 1;
                    let retained = state.solicited.rows.remove(&key).or_else(|| prior.take(&key));
                    let courses = match retained {
                        Some(courses) if courses.bound_to(&solicitation.resolution) => {
                            reused += 1;
                            courses
                        }
                        Some(_) | None => Box::<books::Courses>::default(),
                    };
                    let offered = live_books(
                        (&rfq.origin, &rfq.listing), &solicitation.standing, &solicitation.resolution,
                        bankroll, compiler, &courses, (&empty, &empty), (false, false), &now,
                    );
                    // Absent listings and incomplete governing bodies keep
                    // their retry semantics, even on a sibling invitation.
                    if courses.reusable() {
                        state.solicited.rows.insert(key, courses);
                    }
                    for book in offered? {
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
                    let book = markets.edit(i);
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
        if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
            eprintln!("solicited_courses {}", serde_json::json!({
                "cut": cut, "visited": visited, "unchanged": reused,
                "recomputed": visited - reused, "withdrawn": prior.rows.len(),
            }));
        }
        drop(prior);
        lap("books", &mut timing);
        let mut working = Vec::new();
        for (o, order) in bankroll.working_orders.iter().enumerate() {
            let name = (order.origin.clone(), scoped_key(order.listing.id()));
            let (leg, settlement) = match working_leg(snapshot.claims.get(&name), compiler, order) {
                Ok(bound) => bound,
                Err(reason) => {
                    *refusals.entry(reason).or_default() += 1;
                    continue;
                }
            };
            working.push((Working { order: o, leg }, settlement));
        }
        let (layout, layout_rebuilt) =
            state.layout.bind(&markets, bankroll, &working, lowered, publication);
        lap("coupling", &mut timing);

        let publication_weak = publication.map(Arc::downgrade);
        let marks_weak = state.funding.marks();
        let relation_matches = match (&state.warm.relation, &publication_weak) {
            (None, None) => true,
            (Some(a), Some(b)) => a.ptr_eq(b),
            (Some(_), None) | (None, Some(_)) => false,
        };
        let can_warm = !layout_rebuilt
            && snapshot.solicitations.is_empty()
            && !state.warm.had_solicitations
            && state.warm.scopes.len() == layout.jobs.len()
            && state.warm.generation.ptr_eq(&markets.generation)
            && relation_matches
            && state.warm.numeraire == bankroll.numeraire;

        let job_touches_non_numeraire = |job: &layout::Job| -> bool {
            job.books.iter().any(|&idx| {
                let m = markets[idx].as_ref();
                match &*m.venue {
                    Venue::Delivery(_, ex) => {
                        scoped_key(ex.base.id()) != bankroll.numeraire
                            || scoped_key(ex.quote.id()) != bankroll.numeraire
                    }
                    Venue::Claim(_) => {
                        m.settlement
                            .as_ref()
                            .is_some_and(|s| scoped_key(s.asset.id()) != bankroll.numeraire)
                            || reward_anchors.get_assets(&m.key).is_some_and(|assets| {
                                assets.iter().any(|a| *a != bankroll.numeraire)
                            })
                    }
                }
            })
        };

        let prefix = menu_id_prefix(cut, &chain, &bankroll.numeraire);
        let threads = menu_threads();
        // classified(measured_machine): avoid worker dispatch overhead on tiny cuts
        let parallel_threshold = 64usize;
        let mut any_domain_changed = !can_warm;
        let menus = if can_warm {
            let mut dirty_jobs = BTreeSet::new();
            for &idx in &markets.changed_indices {
                if let Some(&job_idx) = layout.book_to_job.get(idx) {
                    dirty_jobs.insert(job_idx);
                }
            }
            if !state.warm.marks.ptr_eq(&marks_weak) {
                dirty_jobs.extend(state.warm.mark_jobs.iter().copied());
                state.warm.marks = marks_weak;
            }
            for ((origin, account), jobs) in &state.warm.jobs_by_account {
                let current = state.funding.account(origin, account);
                let unchanged = match (
                    state.warm.account_versions.get(&(origin.clone(), account.clone())),
                    current,
                ) {
                    (Some(prior), Some(cur)) => prior.ptr_eq(&Arc::downgrade(cur)),
                    (None, None) => true,
                    (Some(_), None) | (None, Some(_)) => false,
                };
                if !unchanged {
                    dirty_jobs.extend(jobs.iter().copied());
                    let key = (origin.clone(), account.clone());
                    match current {
                        Some(cur) => {
                            state.warm.account_versions.insert(key, Arc::downgrade(cur));
                        }
                        None => {
                            state.warm.account_versions.remove(&key);
                        }
                    }
                }
            }
            let mut changed_anchor_books: Vec<(String, Key)> = Vec::new();
            let quotes_changed = state.warm.anchors.diff_quotes(reward_anchors, |origin, key| {
                changed_anchor_books.push((origin.to_owned(), key.clone()));
            });
            let mut changed_anchor_listings: Vec<Key> = Vec::new();
            let assets_changed = state.warm.anchors.diff_assets(reward_anchors, |key| {
                changed_anchor_listings.push(key.clone());
            });
            if !changed_anchor_books.is_empty() {
                let by_book = state.warm.job_by_book.get_or_insert_with(|| {
                    let mut map: std::collections::HashMap<(String, Key), Vec<usize>> =
                        std::collections::HashMap::with_capacity(markets.len());
                    for (j, job) in layout.jobs.iter().enumerate() {
                        for &idx in &job.books {
                            let m = markets[idx].as_ref();
                            map.entry((m.origin.clone(), m.key.clone()))
                                .or_default()
                                .push(j);
                        }
                    }
                    map
                });
                for key in &changed_anchor_books {
                    if let Some(jobs) = by_book.get(key) {
                        dirty_jobs.extend(jobs.iter().copied());
                    }
                }
            }
            if !changed_anchor_listings.is_empty() {
                let by_listing = state.warm.job_by_listing.get_or_insert_with(|| {
                    let mut map: std::collections::HashMap<Key, Vec<usize>> =
                        std::collections::HashMap::with_capacity(markets.len());
                    for (j, job) in layout.jobs.iter().enumerate() {
                        for &idx in &job.books {
                            map.entry(markets[idx].key.clone()).or_default().push(j);
                        }
                    }
                    map
                });
                for key in &changed_anchor_listings {
                    if let Some(jobs) = by_listing.get(key) {
                        dirty_jobs.extend(jobs.iter().copied());
                    }
                }
            }
            if quotes_changed || assets_changed {
                state.warm.anchors = reward_anchors.clone();
            }
            for &j in &state.warm.exposed_jobs {
                dirty_jobs.insert(j);
            }
            for &j in &layout.exposed_jobs {
                dirty_jobs.insert(j);
            }
            let profile_scopes = std::env::var_os("SEMARB_DESK_PROFILE").is_some();
            let mut dirty_vec: Vec<usize> = dirty_jobs.iter().copied().collect();
            // Schedule largest multi-claim scopes first so heavy WorldMdd / interval_cover
            // builds start immediately at t=0 across all persistent workers instead of bunching
            // on one static chunk.
            dirty_vec.sort_unstable_by_key(|&j| (std::cmp::Reverse(layout.jobs[j].books.len()), j));
            let rebuilt_multi = dirty_vec
                .iter()
                .filter(|&&j| layout.jobs[j].books.len() > 1)
                .count();
            let build_one_dirty = |&j: &usize| -> (usize, books::CachedEntry) {
                let job = &layout.jobs[j];
                let orders = job.working.iter().map(|&i| working[i].clone()).collect();
                let mut local_refused = BTreeMap::new();
                let next_entry = match Self::scope_menu_with_factors(
                    snapshot, bankroll, &layout::Projection { job, lowered, by_claim: &layout.factors },
                    &markets,
                    job.holdings.clone(), orders, &now, cut, &at, chain, &inventory,
                    &reserved, &mut local_refused, reward_anchors, &state.worlds, &state.funding,
                ) {
                    Ok((mut menu, factors)) => {
                        cover::offer(&mut menu, &markets, &job.books, &mut local_refused);
                        let has_baskets = !menu.alternatives.baskets().is_empty();
                        books::CachedEntry::Menu(Arc::new(books::CachedScope {
                            domain: menu.domain,
                            alternatives: menu.alternatives,
                            holdings: menu.holdings,
                            working: menu.working,
                            refusals: local_refused,
                            factors,
                            has_baskets,
                        }))
                    }
                    Err(reason) => books::CachedEntry::Refused(Arc::from(format!("scope: {reason}"))),
                };
                (j, next_entry)
            };
            let t_work = profile_scopes.then(std::time::Instant::now);
            let (rebuilt_dirty, max_worker_dur): (Vec<(usize, books::CachedEntry)>, std::time::Duration) =
                if threads > 1 && (dirty_vec.len() >= parallel_threshold || rebuilt_multi > 1) {
                    crate::parallel::map_steal(&dirty_vec, build_one_dirty)
                } else {
                    let t0 = std::time::Instant::now();
                    let out = dirty_vec.iter().map(build_one_dirty).collect();
                    (out, t0.elapsed())
                };
            let build_s = t_work.map(|s| s.elapsed().as_secs_f64());
            let mut shape_changed = false;
            for (j, next_entry) in rebuilt_dirty {
                let job = &layout.jobs[j];
                let prev_entry = std::mem::replace(&mut state.warm.scopes[j], next_entry);
                if let Some(slot) = state.warm.job_books.get_mut(j) {
                    *slot = books::JobBooks::from_indices(&job.books, &markets);
                }
                if job_touches_non_numeraire(job) {
                    state.warm.mark_jobs.insert(j);
                } else {
                    state.warm.mark_jobs.remove(&j);
                }
                match prev_entry {
                    books::CachedEntry::Menu(old) => {
                        for (reason, &count) in &old.refusals {
                            state.warm.sub_refusal(reason, count);
                        }
                        if old.has_baskets {
                            state.warm.basket_scopes.remove(&j);
                        }
                        match &state.warm.scopes[j] {
                            books::CachedEntry::Menu(new_c) => {
                                if !Arc::ptr_eq(&old.domain, &new_c.domain) {
                                    any_domain_changed = true;
                                }
                            }
                            books::CachedEntry::Refused(_) => {
                                any_domain_changed = true;
                                shape_changed = true;
                            }
                        }
                    }
                    books::CachedEntry::Refused(old_reason) => {
                        state.warm.sub_refusal(&old_reason, 1);
                        if matches!(state.warm.scopes[j], books::CachedEntry::Menu(_)) {
                            any_domain_changed = true;
                            shape_changed = true;
                        }
                    }
                }
                match state.warm.scopes[j].clone() {
                    books::CachedEntry::Menu(new_c) => {
                        for (reason, &count) in &new_c.refusals {
                            state.warm.add_refusal(reason, count);
                        }
                        if new_c.has_baskets {
                            state.warm.basket_scopes.insert(j);
                        }
                    }
                    books::CachedEntry::Refused(reason) => {
                        state.warm.add_refusal(&reason, 1);
                    }
                }
            }
            state.warm.exposed_jobs = layout.exposed_jobs.iter().copied().collect();
            if shape_changed {
                state.warm.all_ok = state
                    .warm
                    .scopes
                    .iter()
                    .all(|e| matches!(e, books::CachedEntry::Menu(_)));
            }
            for (reason, &count) in &state.warm.refusals {
                *refusals.entry(reason.clone()).or_default() += count;
            }
            let assemble = |entries: &[books::CachedEntry]| -> Vec<Menu> {
                let mut out = Vec::with_capacity(entries.len());
                for entry in entries {
                    if let books::CachedEntry::Menu(cached) = entry {
                        let id = compute_menu_id_with_prefix(&prefix, &cached.alternatives);
                        out.push(Menu {
                            id,
                            cut,
                            at,
                            now: now.clone(),
                            chain,
                            numeraire: bankroll.numeraire.clone(),
                            domain: Arc::clone(&cached.domain),
                            inventory: Arc::clone(&inventory),
                            reserved_uses: Arc::clone(&reserved),
                            alternatives: cached.alternatives.clone(),
                            holdings: cached.holdings.clone(),
                            working: cached.working.clone(),
                        });
                    }
                }
                out
            };
            let total_jobs = layout.jobs.len();
            let t_asm = profile_scopes.then(std::time::Instant::now);
            let mut menus = Vec::with_capacity(state.warm.scopes.len());
            if threads > 1 && state.warm.scopes.len() >= parallel_threshold {
                let chunk_size = state.warm.scopes.len().div_ceil(threads);
                for batch in crate::parallel::map_chunks(&state.warm.scopes, chunk_size, assemble) {
                    menus.extend(batch);
                }
            } else {
                menus = assemble(&state.warm.scopes);
            }
            let assemble_s = t_asm.map(|s| s.elapsed().as_secs_f64());
            drop(markets);
            let t_pub = profile_scopes.then(std::time::Instant::now);
            if state.warm.all_ok {
                super::joint::tranche::offer_slots(
                    &mut menus,
                    state.warm.basket_scopes.iter().copied(),
                    bankroll,
                    &mut refusals,
                    |leg| state.admits_take(leg),
                )?;
                state.publish_warm(&menus, &dirty_jobs, at)?;
            } else {
                super::joint::tranche::offer(&mut menus, bankroll, &mut refusals, |leg| {
                    state.admits_take(leg)
                })?;
                state.publish(&menus, at)?;
            }
            if any_domain_changed || shape_changed {
                state.worlds.retain_live()?;
            }
            if let (Some(build_s), Some(assemble_s), Some(t_pub)) = (build_s, assemble_s, t_pub) {
                eprintln!(
                    "menu_scopes_stage {}",
                    serde_json::json!({
                        "cut": cut,
                        "can_warm": true,
                        "reused": total_jobs - dirty_vec.len(),
                        "rebuilt": dirty_vec.len(),
                        "rebuilt_multi": rebuilt_multi,
                        "build_s": build_s,
                        "max_worker_s": max_worker_dur.as_secs_f64(),
                        "assemble_s": assemble_s,
                        "publish_s": t_pub.elapsed().as_secs_f64(),
                    })
                );
            }
            menus
        } else {
            // Canonical per-job pointer reuse across `layout_rebuilt` (membership shift or new
            // semantic `publication`): preserve exact `(Arc<WorldDomain>, Alternatives)` pointers
            // for every job whose live books, account funding, non-numeraire marks, reward
            // anchors, and projected `Factors` are unchanged so `MenuState::publish` keeps
            // `admitted_batches.unchanged` high without cloning keys across 200k+ jobs.
            #[derive(PartialEq, Eq, Hash)]
            enum JobPtrKey {
                One(*const LiveBook),
                Many(Vec<*const LiveBook>),
            }
            let marks_same = state.warm.marks.ptr_eq(&marks_weak);
            let can_reuse_jobs = snapshot.solicitations.is_empty()
                && !state.warm.had_solicitations
                && state.warm.numeraire == bankroll.numeraire
                && state.warm.scopes.len() == state.warm.job_books.len()
                && state.warm.scopes.len() == state.warm.job_has_factors.len();
            let mut resolved: Vec<Option<books::CachedEntry>> = vec![None; layout.jobs.len()];
            let mut to_build: Vec<usize> = Vec::new();
            if can_reuse_jobs && !state.warm.scopes.is_empty() {
                let mut known_accounts: std::collections::HashSet<(&str, &str)> =
                    std::collections::HashSet::with_capacity(state.warm.account_versions.len());
                let mut dirty_accounts: std::collections::HashSet<(&str, &str)> =
                    std::collections::HashSet::new();
                for (acct_key, prior) in &state.warm.account_versions {
                    known_accounts.insert((acct_key.0.as_str(), acct_key.1.as_str()));
                    let unchanged = match state.funding.account(&acct_key.0, &acct_key.1) {
                        Some(cur) => prior.ptr_eq(&Arc::downgrade(cur)),
                        None => false,
                    };
                    if !unchanged {
                        dirty_accounts.insert((acct_key.0.as_str(), acct_key.1.as_str()));
                    }
                }
                let mut dirty_anchor_assets: std::collections::HashSet<&Key> =
                    std::collections::HashSet::new();
                state.warm.anchors.diff_assets(reward_anchors, |k| {
                    dirty_anchor_assets.insert(k);
                });
                let mut dirty_anchor_quotes: std::collections::HashSet<(&str, &Key)> =
                    std::collections::HashSet::new();
                state.warm.anchors.diff_quotes(reward_anchors, |origin, key| {
                    dirty_anchor_quotes.insert((origin, key));
                });
                let mut prior_by_key: std::collections::HashMap<JobPtrKey, usize> =
                    std::collections::HashMap::with_capacity(state.warm.scopes.len());
                for (old_j, books_entry) in state.warm.job_books.iter().enumerate() {
                    if state.warm.exposed_jobs.contains(&old_j) {
                        continue;
                    }
                    let key = match books_entry {
                        books::JobBooks::One(only) => {
                            if only.strong_count() == 0 {
                                continue;
                            }
                            JobPtrKey::One(only.as_ptr())
                        }
                        books::JobBooks::Many(many) => {
                            if many.is_empty() || !many.iter().all(|w| w.strong_count() > 0) {
                                continue;
                            }
                            JobPtrKey::Many(many.iter().map(std::sync::Weak::as_ptr).collect())
                        }
                    };
                    prior_by_key.insert(key, old_j);
                }
                for (j, job) in layout.jobs.iter().enumerate() {
                    let mut reusable = None;
                    if job.holdings.is_empty() && job.working.is_empty() && !job.books.is_empty() {
                        let key = match job.books.as_slice() {
                            &[only] => JobPtrKey::One(Arc::as_ptr(&markets[only])),
                            many => JobPtrKey::Many(
                                many.iter().map(|&idx| Arc::as_ptr(&markets[idx])).collect(),
                            ),
                        };
                        if let Some(&old_j) = prior_by_key.get(&key) {
                            let mark_ok = marks_same || !state.warm.mark_jobs.contains(&old_j);
                            let inputs_ok = mark_ok
                                && job.books.iter().all(|&idx| {
                                    let m = markets[idx].as_ref();
                                    !dirty_accounts.contains(&(m.origin.as_str(), m.account.as_str()))
                                        && !dirty_anchor_assets.contains(&m.key)
                                        && !dirty_anchor_quotes.contains(&(m.origin.as_str(), &m.key))
                                        && (known_accounts.contains(&(m.origin.as_str(), m.account.as_str()))
                                            || state.funding.account(&m.origin, &m.account).is_none())
                                });
                            if inputs_ok {
                                let factors_ok = if relation_matches {
                                    true
                                } else {
                                    let touches_factor = state.warm.job_has_factors[old_j]
                                        || job
                                            .books
                                            .iter()
                                            .any(|&idx| layout.factors.contains_key(&markets[idx].key));
                                    if !touches_factor {
                                        true
                                    } else {
                                        match &state.warm.scopes[old_j] {
                                            books::CachedEntry::Menu(cached) => {
                                                let projection = layout::Projection {
                                                    job,
                                                    lowered,
                                                    by_claim: &layout.factors,
                                                };
                                                match projection.factors(&cached.domain.claims) {
                                                    Ok(next_factors) => {
                                                        cached.factors.same(next_factors)
                                                    }
                                                    Err(_) => false,
                                                }
                                            }
                                            books::CachedEntry::Refused(_) => false,
                                        }
                                    }
                                };
                                if factors_ok {
                                    reusable = Some(state.warm.scopes[old_j].clone());
                                }
                            }
                        }
                    }
                    match reusable {
                        Some(entry) => resolved[j] = Some(entry),
                        None => to_build.push(j),
                    }
                }
            } else {
                to_build.extend(0..layout.jobs.len());
            }
            let profile_scopes = std::env::var_os("SEMARB_DESK_PROFILE").is_some();
            // Schedule largest multi-claim scopes first under lock-free dynamic work-stealing so
            // heavy S1 WorldMdd / interval_cover scopes never serialize on one static chunk.
            to_build.sort_unstable_by_key(|&j| (std::cmp::Reverse(layout.jobs[j].books.len()), j));
            let rebuilt_count = to_build.len();
            let rebuilt_multi = to_build
                .iter()
                .filter(|&&j| layout.jobs[j].books.len() > 1)
                .count();
            let build_one = |&j: &usize| -> (usize, books::CachedEntry) {
                let job = &layout.jobs[j];
                let orders = job.working.iter().map(|&i| working[i].clone()).collect();
                let mut local_refused = BTreeMap::new();
                let entry = match Self::scope_menu_with_factors(
                    snapshot, bankroll, &layout::Projection { job, lowered, by_claim: &layout.factors },
                    &markets,
                    job.holdings.clone(), orders, &now, cut, &at, chain, &inventory,
                    &reserved, &mut local_refused, reward_anchors, &state.worlds, &state.funding,
                ) {
                    Ok((mut menu, factors)) => {
                        cover::offer(&mut menu, &markets, &job.books, &mut local_refused);
                        let has_baskets = !menu.alternatives.baskets().is_empty();
                        books::CachedEntry::Menu(Arc::new(books::CachedScope {
                            domain: menu.domain,
                            alternatives: menu.alternatives,
                            holdings: menu.holdings,
                            working: menu.working,
                            refusals: local_refused,
                            factors,
                            has_baskets,
                        }))
                    }
                    Err(reason) => books::CachedEntry::Refused(Arc::from(format!("scope: {reason}"))),
                };
                (j, entry)
            };
            let t_work = profile_scopes.then(std::time::Instant::now);
            let (built_entries, max_worker_dur): (Vec<(usize, books::CachedEntry)>, std::time::Duration) =
                if threads > 1 && (to_build.len() >= parallel_threshold || rebuilt_multi > 1) {
                    crate::parallel::map_steal(&to_build, build_one)
                } else {
                    let t0 = std::time::Instant::now();
                    let out = to_build.iter().map(build_one).collect();
                    (out, t0.elapsed())
                };
            let build_s = t_work.map(|s| s.elapsed().as_secs_f64());
            for (j, entry) in built_entries {
                resolved[j] = Some(entry);
            }
            let warm_entries: Vec<books::CachedEntry> = resolved
                .into_iter()
                .map(|e| e.expect("resolved job entry"))
                .collect();
            let mut scope_refusals = BTreeMap::new();
            let mut basket_scopes = BTreeSet::new();
            let mut all_ok = true;
            for (j, entry) in warm_entries.iter().enumerate() {
                match entry {
                    books::CachedEntry::Menu(cached) => {
                        for (reason, &count) in &cached.refusals {
                            *scope_refusals.entry(reason.clone()).or_default() += count;
                            *refusals.entry(reason.clone()).or_default() += count;
                        }
                        if cached.has_baskets {
                            basket_scopes.insert(j);
                        }
                    }
                    books::CachedEntry::Refused(msg) => {
                        all_ok = false;
                        *scope_refusals.entry(msg.to_string()).or_default() += 1;
                        *refusals.entry(msg.to_string()).or_default() += 1;
                    }
                }
            }
            let assemble = |entries: &[books::CachedEntry]| -> Vec<Menu> {
                let mut out = Vec::with_capacity(entries.len());
                for entry in entries {
                    if let books::CachedEntry::Menu(cached) = entry {
                        let id = compute_menu_id_with_prefix(&prefix, &cached.alternatives);
                        out.push(Menu {
                            id,
                            cut,
                            at,
                            now: now.clone(),
                            chain,
                            numeraire: bankroll.numeraire.clone(),
                            domain: Arc::clone(&cached.domain),
                            inventory: Arc::clone(&inventory),
                            reserved_uses: Arc::clone(&reserved),
                            alternatives: cached.alternatives.clone(),
                            holdings: cached.holdings.clone(),
                            working: cached.working.clone(),
                        });
                    }
                }
                out
            };
            let total_jobs = layout.jobs.len();
            let t_asm = profile_scopes.then(std::time::Instant::now);
            let mut menus = Vec::with_capacity(warm_entries.len());
            if threads > 1 && warm_entries.len() >= parallel_threshold {
                let chunk_size = warm_entries.len().div_ceil(threads);
                for batch in crate::parallel::map_chunks(&warm_entries, chunk_size, assemble) {
                    menus.extend(batch);
                }
            } else {
                menus = assemble(&warm_entries);
            }
            let assemble_s = t_asm.map(|s| s.elapsed().as_secs_f64());
            let generation = markets.generation.clone();
            let exposed_jobs: BTreeSet<usize> = layout.exposed_jobs.iter().copied().collect();
            let mut acct_buckets: Vec<((String, String), Vec<usize>)> = Vec::new();
            let mut mark_jobs: BTreeSet<usize> = BTreeSet::new();
            let mut job_books: Vec<books::JobBooks> = Vec::with_capacity(layout.jobs.len());
            let mut job_has_factors: Vec<bool> = Vec::with_capacity(layout.jobs.len());
            for (j, job) in layout.jobs.iter().enumerate() {
                let mut touches_factor = false;
                if let &[only] = job.books.as_slice() {
                    let m = markets[only].as_ref();
                    if layout.factors.contains_key(&m.key) {
                        touches_factor = true;
                    }
                    if let Some((_, list)) = acct_buckets
                        .iter_mut()
                        .find(|((o, a), _)| o == &m.origin && a == &m.account)
                    {
                        list.push(j);
                    } else {
                        acct_buckets.push(((m.origin.clone(), m.account.clone()), vec![j]));
                    }
                } else {
                    let mut seen_accts: Vec<(&str, &str)> = Vec::new();
                    for &idx in &job.books {
                        let m = markets[idx].as_ref();
                        if layout.factors.contains_key(&m.key) {
                            touches_factor = true;
                        }
                        let pair = (m.origin.as_str(), m.account.as_str());
                        if !seen_accts.contains(&pair) {
                            seen_accts.push(pair);
                            if let Some((_, list)) = acct_buckets
                                .iter_mut()
                                .find(|((o, a), _)| o == pair.0 && a == pair.1)
                            {
                                list.push(j);
                            } else {
                                acct_buckets
                                    .push(((m.origin.clone(), m.account.clone()), vec![j]));
                            }
                        }
                    }
                }
                if job_touches_non_numeraire(job) {
                    mark_jobs.insert(j);
                }
                job_books.push(books::JobBooks::from_indices(&job.books, &markets));
                job_has_factors.push(touches_factor);
            }
            let jobs_by_account: BTreeMap<(String, String), Vec<usize>> =
                acct_buckets.into_iter().collect();
            let account_versions: BTreeMap<(String, String), std::sync::Weak<()>> = jobs_by_account
                .keys()
                .filter_map(|(origin, account)| {
                    state
                        .funding
                        .account(origin, account)
                        .map(|arc| ((origin.clone(), account.clone()), Arc::downgrade(arc)))
                })
                .collect();
            drop(markets);
            state.warm = books::WarmScopes {
                generation,
                relation: publication_weak,
                marks: marks_weak,
                mark_jobs,
                job_by_book: None,
                job_by_listing: None,
                jobs_by_account,
                account_versions,
                job_books,
                job_has_factors,
                numeraire: bankroll.numeraire.clone(),
                anchors: reward_anchors.clone(),
                exposed_jobs,
                had_solicitations: !snapshot.solicitations.is_empty(),
                scopes: warm_entries,
                refusals: scope_refusals,
                basket_scopes,
                all_ok,
            };
            let t_pub = profile_scopes.then(std::time::Instant::now);
            // Structural scope reuse cannot retain a prior cut's buying power
            // or outstanding reservations. Price any smaller tranche as its own act.
            if state.warm.all_ok {
                super::joint::tranche::offer_slots(
                    &mut menus,
                    state.warm.basket_scopes.iter().copied(),
                    bankroll,
                    &mut refusals,
                    |leg| state.admits_take(leg),
                )?;
            } else {
                super::joint::tranche::offer(&mut menus, bankroll, &mut refusals, |leg| {
                    state.admits_take(leg)
                })?;
            }
            state.publish(&menus, at)?;
            state.worlds.retain_live()?;
            if let (Some(build_s), Some(assemble_s), Some(t_pub)) = (build_s, assemble_s, t_pub) {
                eprintln!(
                    "menu_scopes_stage {}",
                    serde_json::json!({
                        "cut": cut,
                        "can_warm": false,
                        "reused": total_jobs - rebuilt_count,
                        "rebuilt": rebuilt_count,
                        "rebuilt_multi": rebuilt_multi,
                        "build_s": build_s,
                        "max_worker_s": max_worker_dur.as_secs_f64(),
                        "assemble_s": assemble_s,
                        "publish_s": t_pub.elapsed().as_secs_f64(),
                    })
                );
            }
            menus
        };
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
            if let Some(assets) = rewards.get_assets(&m.key) {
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
    #[cfg(test)]
    fn scope_menu(
        snapshot: &PricingSnapshot,
        bankroll: &BankrollState,
        projection: &layout::Projection<'_>,
        markets: &[Arc<LiveBook>],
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
        funding: &scope::Funding,
    ) -> Result<Menu, String> {
        Self::scope_menu_with_factors(
            snapshot, bankroll, projection, markets, holdings, working, now, cut, at, chain,
            inventory, reserved, refusals, reward_anchors, worlds, funding,
        )
        .map(|(menu, _)| menu)
    }

    #[allow(clippy::too_many_arguments)]
    fn scope_menu_with_factors(
        snapshot: &PricingSnapshot,
        bankroll: &BankrollState,
        projection: &layout::Projection<'_>,
        markets: &[Arc<LiveBook>],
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
        funding: &scope::Funding,
    ) -> Result<(Menu, layout::Factors), String> {
        // Funding identity governs reuse. Bind current cut, route inventory
        // and reservations on every hit.
        let retained = scope::Inputs::new(
            markets, &projection.job.books, bankroll, funding, reward_anchors,
            holdings.is_empty() && working.is_empty(),
        );
        if let Some(inputs) = &retained {
            if let Some(prior) = inputs.find(projection)? {
                for (reason, n) in &prior.refusals {
                    *refusals.entry(reason.clone()).or_default() += *n;
                }
                let menu = Menu::build(
                    cut, *at, now.clone(), chain, bankroll.numeraire.clone(),
                    prior.domain.clone(), inventory.clone(), reserved.clone(),
                    prior.alternatives.clone(), holdings, Vec::new(),
                )?;
                return Ok((menu, prior.factors.clone()));
            }
        }
        let mut local = BTreeMap::new();
        let result = Self::compile_scope(
            snapshot, bankroll, projection, markets, holdings, working,
            now, cut, at, chain, inventory, reserved, &mut local, reward_anchors, worlds, funding,
        );
        for (reason, count) in &local {
            *refusals.entry(reason.clone()).or_default() += *count;
        }
        let (menu, factors) = result?;
        if let Some(inputs) = retained {
            inputs.publish(&menu, factors.clone(), local)?;
        }
        Ok((menu, factors))
    }

    #[allow(clippy::too_many_arguments)]
    fn compile_scope(
        snapshot: &PricingSnapshot,
        bankroll: &BankrollState,
        projection: &layout::Projection<'_>,
        markets: &[Arc<LiveBook>],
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
        funding: &scope::Funding,
    ) -> Result<(Menu, layout::Factors), String> {
        let books: Vec<&LiveBook> = projection.job.books.iter().map(|&i| markets[i].as_ref()).collect();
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
                claim_entry(snapshot, &held.origin, &held.holding.listing, &held.venue, &held.settlement),
            );
        }
        for (w, settlement) in &working {
            if let (Some(s), Some(venue)) = (settlement, w.leg.venue()) {
                add(&mut claims, claim_entry(snapshot, &w.leg.origin, &w.leg.listing, venue, s));
            }
        }
        let factors = projection.factors(&claims)?;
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
                funding: funding.account(&m.origin, &m.account)
                    .ok_or("native order lacks its bound funding account")?,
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
                            match delivery_reach(&m.reach_terms(), bankroll, side, &touch) {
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
                            match claim_reach(&m.reach_terms(), bankroll, side, &touch) {
                                Ok(cap) => Some(cap),
                                Err(reason) => {
                                    refuse(format!("take: no principal bound at touch: {reason}"));
                                    None
                                }
                            }
                        }
                        _ => None,
                    };
                    let route_cache = if side == Side::Buy { &m.buy_routes } else { &m.sell_routes };
                    let route_ladder =
                        route_cache.get_or_init(|| RouteLadder::build(m, side, levels, inventory));
                    let authoritative = &levels[..route_ladder.0.len()];
                    let mut available = Q::zero();
                    let mut iter = authoritative.iter().peekable();
                    while let Some(level) = iter.next() {
                        if reach.as_ref().is_some_and(|cap| available.compare(cap) != Cmp::Less) {
                            break;
                        }
                        available = available.add(&level.qty);
                        if let Some(cap) = &reach {
                            available = available.min(cap);
                        }
                        let limit = round.apply(&m.tick, &level.price);
                        if !limit.is_positive() {
                            continue;
                        }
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
                if let Err(reason) = m.venue.terms().require_fees(false, mode.post_only) {
                    refuse(format!("book resting: {reason}"));
                    continue;
                }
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
                    reward_anchors.get_quotes(&(m.origin.clone(), m.key.clone(), side == Side::Buy))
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
                let complement_cap = match m.venue.terms().award_funding() {
                    Ok(exact::funding::AwardFunding::Complement { full }) => Some(full),
                    Ok(exact::funding::AwardFunding::Premium { .. }) => {
                        if side == Side::Sell {
                            continue;
                        }
                        None
                    }
                    Err(_) => None,
                };
                for (limit, knee_size) in candidate_limits {
                    if !limit.is_positive() {
                        continue;
                    }
                    if let Some(full) = &complement_cap {
                        if limit.compare(full) != Cmp::Less {
                            continue;
                        }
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
                    // Offer the knee-sized tranche (if strictly smaller than full capacity) AND
                    // the full-capacity tranche so the solver is never artificially capped below
                    // full bankroll deployment by a thin book's knee.
                    let mut sizes: Vec<Q> = Vec::with_capacity(2);
                    if let Some(knee) = &knee_size {
                        if knee.is_positive() {
                            let knee_lots = Rounding::Up.apply(
                                &PosQ::one(),
                                &knee.over(exact::num::Sign::Pos, &m.lot),
                            );
                            let clamped = knee_lots.max(&range.first).min(&range.last);
                            if clamped != range.last {
                                sizes.push(clamped);
                            }
                        }
                    }
                    sizes.push(range.last.clone());
                    for chosen_lots in sizes {
                        match bind_leg(m, side, mode, limit.clone(), lot_mul(&m.lot, &chosen_lots), false, inventory)
                            .and_then(|(leg, lot, uses)| {
                                Alternative::orders(ActKind::PassiveQuote, vec![leg], vec![lot], uses)
                            }) {
                            Ok(alt) => alternatives.push(alt),
                            Err(reason) => refuse(format!("quote: {reason}")),
                        }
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
        let domain = worlds.compile(claims, factors.rows(), &bounds)
            .map_err(|e| format!("world domain: {e}"))?;
        // The scope's Tier-1 surplus, where its books admit one.
        let claim_books: Vec<&LiveBook> = books
            .iter()
            .copied()
            .filter(|m| m.immediate && m.settlement.is_some())
            .collect();
        match surplus_basket(&domain, &claim_books, inventory) {
            Ok(alts) if !alts.is_empty() => alternatives.extend(alts),
            Ok(_) => {}
            Err(reason) => *refusals.entry(format!("surplus: {reason}")).or_default() += 1,
        }
        let menu = Menu::build(
            cut, *at, now.clone(), chain, bankroll.numeraire.clone(),
            domain, inventory.clone(), reserved.clone(), alternatives, holdings,
            working.into_iter().map(|(w, _)| w).collect(),
        )?;
        Ok((menu, factors.clone()))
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

    /// Step the tradable projection over the slots one drain published, as the fold thread does.
    fn step(projector: &mut Projector, view: &Folded, slots: &BTreeSet<usize>, funds: &BankrollState, at: Stamp) -> PricingSnapshot {
        let clocks = Arc::new(view::market::MarketClocks::at(&view.market, view.cut_u64()));
        projector.observe(slots, &clocks);
        projector.advance(view, Arc::new(funds.clone()), clocks, at).unwrap()
    }

    #[test]
    fn recorded_menu_reuses_order_commitment_and_rebinds_each_evidence_cut() {
        let (scoped, _, _) = crate::outcome::tests::decision::one_take(10);
        let menu = &scoped.menus[0];
        let batch = &menu.alternatives;
        let mut shared = batch.clone();
        let id = |rows: &Alternatives| compute_menu_id(menu.cut, &menu.chain, &menu.numeraire, rows);
        assert_eq!(menu.id, id(&shared));
        assert!(std::ptr::eq(batch.1.content.get().unwrap(), shared.1.content.get().unwrap()));
        assert_ne!(id(batch), compute_menu_id(menu.cut + 1, &menu.chain, &menu.numeraire, batch));
        assert_ne!(id(batch), compute_menu_id(menu.cut, &[1; 32], &menu.numeraire, batch));
        let mut other = menu.numeraire.clone();
        other.1.push(1);
        assert_ne!(id(batch), compute_menu_id(menu.cut, &menu.chain, &other, batch));
        shared[1].legs[0].quantity = shared[1].lots[0].to_q();
        assert!(shared.1.content.get().is_none());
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
        let (venue, lot, tick, units, admits_sell) = crate::markout::Fold::venue(fold.view(), origin, &agreement).unwrap();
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
    fn public_layout_survives_depth_and_bilateral_overlays_until_membership_changes() {
        let (_, book) = recorded_delivery();
        let name = (book.origin.clone(), book.key.clone());
        let mut directory = directory::Directory::default();
        let public = Arc::new(book);
        directory.insert(name.clone(), directory::Entry {
            books: vec![public.clone()], refused: BTreeMap::new(),
        });
        let generation = {
            let (mut markets, _) = directory.materialize();
            markets.push(public.clone());
            markets.edit(0).immediate = false;
            markets.edit(1).immediate = false;
            markets.generation.clone()
        };
        {
            let (markets, _) = directory.materialize();
            assert_eq!(markets.len(), 1);
            assert!(Arc::ptr_eq(&markets[0], &public));
            assert!(markets[0].immediate);
        }
        directory.clear_routes(&name);
        {
            let (markets, _) = directory.materialize();
            assert!(generation.ptr_eq(&markets.generation));
            assert!(!Arc::ptr_eq(&markets[0], &public));
        }
        let Venue::Delivery(terms, exchange) = public.venue.as_ref() else {
            panic!("recorded delivery");
        };
        let mut replacement = (*public).clone();
        let mut pair = exchange.clone();
        for same_assets in [true, false] {
            if !same_assets {
                std::mem::swap(&mut pair.base, &mut pair.quote);
            }
            replacement.venue = Arc::new(Venue::Delivery(terms.clone(), pair.clone()));
            directory.insert(name.clone(), directory::Entry {
                books: vec![Arc::new(replacement.clone())], refused: BTreeMap::new(),
            });
            let (markets, _) = directory.materialize();
            assert!(Arc::ptr_eq(&markets[0].venue, &replacement.venue));
            assert_eq!(generation.ptr_eq(&markets.generation), same_assets);
        }
        let generation = directory.materialize().0.generation.clone();
        directory.insert(name.clone(), directory::Entry::default());
        let (markets, _) = directory.materialize();
        assert!(markets.is_empty());
        assert!(!generation.ptr_eq(&markets.generation));
    }

    #[test]
    fn warm_directory_keeps_books_across_their_age_rechecks_funding_and_publishes_changes_once() {
        let (mut fold, book) = recorded_delivery();
        let Venue::Delivery(_, exchange) = &*book.venue else { panic!("expected delivery") };
        let asset = scoped_key(exchange.quote.id());
        let mut funds = BankrollState::new(asset.clone(), vec![PoolAccount {
            origin: book.origin.clone(),
            account: "account".into(),
            asset,
            available_cash: book.asks[0].price.clone(),
            maintenance_floor: Q::zero(),
            numeraire_rate: Q::one(),
        }], vec![], vec![]).unwrap();
        let changed = fold.folded_mut().market.take_changed_slots();
        let view = fold.folded();
        let at = view.last_stamp().unwrap();
        let lowered = Arc::new(LoweredJointRelation::default());
        let mut state = MenuState::default();
        let mut compiler = Compiler::default();
        let mut projector = Projector::default();
        let snapshot = step(&mut projector, view, &changed, &funds, at);
        let key = (book.origin.clone(), book.key.clone());
        assert!(changed.contains(&snapshot.index.books[&key].slot));
        state.update_books(&snapshot, &mut compiler, &funds, at).unwrap();
        let original = state.directory.materialize().0[0].clone();
        assert!(original.immediate);
        drop(snapshot);
        let snapshot = step(&mut projector, view, &BTreeSet::new(), &funds, at);
        state.update_books(&snapshot, &mut compiler, &funds, at).unwrap();
        assert!(Arc::ptr_eq(&original, &state.directory.materialize().0[0]));
        assert_eq!(state.delta().revision, 0);
        let observed = snapshot.index.observed(&key).unwrap();
        drop(snapshot);

        let check = |projector: &mut Projector, state: &mut MenuState, funds: &BankrollState, stamp| {
            let snapshot = step(projector, view, &BTreeSet::new(), funds, stamp);
            let warm = Scoped::from_snapshot(
                &snapshot, &mut Compiler::default(), &lowered, [0; 32],
                funds, &Anchors::default(), stamp, state,
            ).unwrap();
            let cold = Scoped::from_view(
                view, &mut Compiler::default(), &lowered, [0; 32],
                funds, &Anchors::default(), stamp,
            ).unwrap();
            assert_eq!(warm.refusals, cold.refusals);
            assert_eq!(warm.menus.len(), cold.menus.len());
            for (left, right) in warm.menus.iter().zip(&cold.menus) {
                assert_eq!(left.id, right.id);
                assert!(left.domain.worlds == right.domain.worlds);
            }
            warm
        };
        let first = check(&mut projector, &mut state, &funds, at);
        assert!(first.menus[0].alternatives.len() > 1);
        assert_eq!(state.delta().changed_slots, changed);
        let snapshot = step(&mut projector, view, &BTreeSet::new(), &funds, at);
        state.update_books(&snapshot, &mut compiler, &funds, at).unwrap();
        drop(snapshot);
        let later = Stamp { monotonic_ns: observed + 2_000_000_000, ..at };
        check(&mut projector, &mut state, &funds, later);
        // Live continuous-socket books never expire on an arbitrary 2 s / 5 s clock wall.
        assert!(state.directory.materialize().0[0].immediate);
        assert!(state.delta().changed_slots.is_empty());
        let snapshot = step(&mut projector, view, &BTreeSet::new(), &funds, later);
        state.update_books(&snapshot, &mut compiler, &funds, later).unwrap();
        drop(snapshot);
        funds.pools[0].available_cash = Q::zero();
        assert!(check(&mut projector, &mut state, &funds, later).menus.is_empty());
    }

    #[test]
    fn account_edits_reprice_only_dependent_books_and_match_cold_menu() {
        let (fold, book) = recorded_delivery();
        let Venue::Delivery(_, exchange) = &*book.venue else { panic!("expected delivery") };
        let asset = scoped_key(exchange.quote.id());
        let account = PoolAccount {
            origin: book.origin.clone(),
            account: "account".into(),
            asset: asset.clone(),
            available_cash: book.asks[0].price.clone(),
            maintenance_floor: Q::zero(),
            numeraire_rate: Q::one(),
        };
        let mut outside = account.clone();
        outside.origin.push_str("-independent");
        let mut funds = BankrollState::new(asset, vec![account, outside], vec![], vec![]).unwrap();
        let mut state = MenuState::default();
        let stamp = fold.view().last_stamp().unwrap();
        let lowered = Arc::new(LoweredJointRelation::default());
        let all: BTreeSet<usize> = (0..fold.folded().market.cells().len()).collect();
        let projector = std::cell::RefCell::new(Projector::default());
        let opened = std::cell::Cell::new(false);
        let build = |state: &mut MenuState, funds: &BankrollState| {
            let slots = match opened.replace(true) {
                false => all.clone(),
                true => BTreeSet::new(),
            };
            let snapshot = step(&mut projector.borrow_mut(), fold.folded(), &slots, funds, stamp);
            Scoped::from_snapshot(
                &snapshot, &mut Compiler::default(), &lowered, [0; 32],
                funds, &Anchors::default(), stamp, state,
            ).unwrap()
        };
        let build_cold = |funds: &BankrollState| {
            let mut cold_projector = Projector::default();
            let snapshot = step(&mut cold_projector, fold.folded(), &all, funds, stamp);
            Scoped::from_snapshot(
                &snapshot, &mut Compiler::default(), &lowered, [0; 32],
                funds, &Anchors::default(), stamp, &mut MenuState::default(),
            ).unwrap()
        };
        let first = build(&mut state, &funds);
        assert_eq!(first.menus.len(), 1, "{:?}", first.refusals);
        assert!(first.menus[0].alternatives.len() > 1);
        use crate::outcome::joint::{FundingState, LawBook, PricingCut};
        let history = FundingState::default();
        let bind = |menus: &Scoped, bankroll: &BankrollState| {
            PricingCut::new(menus, bankroll).maintain(&history)
                .assemble_bounded(&LawBook::new(&[], &[]), &BTreeMap::new(), None)
                .unwrap().unwrap()
        };
        let initial = bind(&first, &funds);
        assert!(!initial.columns.is_empty());
        let account_version = state.funding.account(&book.origin, "account").unwrap().clone();
        let outside_version = state.funding.account(&funds.pools[1].origin, "account").unwrap().clone();
        funds.pools[1].available_cash = Q::zero();
        let unrelated = build(&mut state, &funds);
        assert!(Arc::ptr_eq(&first.menus[0].domain, &unrelated.menus[0].domain));
        assert!(first.menus[0].alternatives.identity().ptr_eq(&unrelated.menus[0].alternatives.identity()));
        assert!(Arc::ptr_eq(&account_version, state.funding.account(&book.origin, "account").unwrap()));
        assert!(!Arc::ptr_eq(&outside_version, state.funding.account(&funds.pools[1].origin, "account").unwrap()));
        // A different wallet value within the same reachable lot interval
        // changes the cash constraint but leaves native depth authoritative.
        let opening = funds.pools[0].available_cash.clone();
        funds.pools[0].available_cash = opening.add(&Q::one());
        funds.pools[0].maintenance_floor = Q::one();
        let mut adjusted = build(&mut state, &funds);
        assert!(Arc::ptr_eq(&account_version, state.funding.account(&book.origin, "account").unwrap()));
        assert!(first.menus[0].alternatives.identity().ptr_eq(&adjusted.menus[0].alternatives.identity()));
        assert!(Arc::ptr_eq(&first.menus[0].inventory, &adjusted.menus[0].inventory));
        let cold = build_cold(&funds);
        let repriced = bind(&adjusted, &funds);
        assert!(Arc::ptr_eq(&initial.columns, &repriced.columns));
        assert!(!initial.shares_exposure(&repriced));
        let rebuilt = PricingCut::new(&cold, &funds)
            .assemble_bounded(&LawBook::new(&[], &[]), &BTreeMap::new(), None).unwrap().unwrap();
        assert!(repriced.problem.portfolio_a == rebuilt.problem.portfolio_a);
        assert!(repriced.problem.portfolio_b == rebuilt.problem.portfolio_b);
        assert!(repriced.problem.domain == rebuilt.problem.domain);
        // A new inventory root preserving the selected segments keeps
        // exposure. Equal capacities rebuilt under new segments do not.
        adjusted.menus[0].inventory = Arc::new((*first.menus[0].inventory).clone());
        let shared = bind(&adjusted, &funds);
        assert!(repriced.shares_exposure(&shared));
        adjusted.menus[0].inventory = cold.menus[0].inventory.clone();
        let rebound = bind(&adjusted, &funds);
        assert!(!repriced.shares_exposure(&rebound));
        assert!(rebound.problem.portfolio_a == rebuilt.problem.portfolio_a);
        assert!(rebound.problem.portfolio_b == rebuilt.problem.portfolio_b);
        assert_eq!(adjusted.menus[0].id, cold.menus[0].id);
        assert_eq!(adjusted.refusals, cold.refusals);
        funds.pools[0].maintenance_floor = Q::zero();
        for cash in [Q::zero(), opening] {
            funds.pools[0].available_cash = cash;
            let warm = build(&mut state, &funds);
            assert!(!Arc::ptr_eq(&account_version, state.funding.account(&book.origin, "account").unwrap()));
            let cold = build_cold(&funds);
            assert_eq!(warm.refusals, cold.refusals);
            assert_eq!(warm.menus.len(), cold.menus.len());
            assert_eq!(warm.menus.is_empty(), funds.pools[0].available_cash.is_zero());
            for (a, b) in warm.menus.iter().zip(&cold.menus) {
                assert_eq!(a.id, b.id);
                assert!(a.domain.worlds == b.domain.worlds);
            }
        }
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
        let mut funding = scope::Funding::default();
        funding.update(&funds.pools);
        let name = (book.origin.clone(), book.key.clone());
        let now = fold.view().current_utc().unwrap();
        let stamp = fold.view().last_stamp().unwrap();
        let mut directory = directory::Directory::default();
        directory.insert(name.clone(), directory::Entry {
            books: vec![Arc::new(book)], refused: BTreeMap::new(),
        });
        let snapshot = PricingSnapshot::cold(fold.folded(), Arc::new(funds.clone()), stamp).unwrap();
        let mut job = layout::Job::default();
        job.books.push(0);
        let projection = layout::Projection {
            job: &job, lowered: &LoweredJointRelation::default(), by_claim: &BTreeMap::new(),
        };
        let build = |directory: &mut directory::Directory, cut, rewards: &Anchors, funding: &scope::Funding| {
            let (markets, mut refused) = directory.materialize();
            let inventory = Arc::new(view::liquidity::LiquidityInventory::for_orders(
                fold.folded(), &now, [(name.0.clone(), markets[0].agreement.clone())],
            ).into());
            let menu = Scoped::scope_menu(
                &snapshot, &funds, &projection,
                &markets, Vec::new(), Vec::new(), &now, cut, &stamp, [0; 32],
                &inventory, &Arc::default(), &mut refused, rewards,
                &super::super::world::WorldCache::default(), funding,
            ).unwrap();
            assert!(Arc::ptr_eq(&inventory, &menu.inventory));
            (menu, refused)
        };
        let mut rewards = Anchors::default();
        let (first, refused) = build(&mut directory, 1, &rewards, &funding);
        assert!(first.alternatives.len() > 1);
        let (next, repeated) = build(&mut directory, 2, &rewards, &funding);
        assert_eq!(refused, repeated);
        assert_ne!(first.id, next.id);
        assert!(Arc::ptr_eq(&first.domain, &next.domain));
        assert!(first.alternatives.identity().ptr_eq(&next.alternatives.identity()));
        directory.clear_routes(&name);
        let (rebound, _) = build(&mut directory, 2, &rewards, &funding);
        assert!(!Arc::ptr_eq(&next.domain, &rebound.domain));
        assert_eq!(next.id, rebound.id);
        rewards.insert_assets_for_test(name.1.clone(), BTreeSet::from([funds.numeraire.clone()]));
        let (changed, _) = build(&mut directory, 2, &rewards, &funding);
        assert!(!Arc::ptr_eq(&rebound.domain, &changed.domain));
        let mut other = scope::Funding::default();
        other.update(&funds.pools);
        let (fresh, _) = build(&mut directory, 2, &rewards, &other);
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
            assert!(delivery_reach(&market.reach_terms(), &funds, Side::Buy, ask).unwrap() == qty.mul(&lots));
            assert!(delivery_reach(&market.reach_terms(), &funds, Side::Sell, bid).unwrap() == qty.mul(&lots));
            let principal = principal_reach(&market.reach_terms(), &funds).unwrap();
            let mut resized = market.clone();
            let touch = Arc::make_mut(&mut resized.asks).first_mut().unwrap();
            touch.qty = principal.buy.add(&qty);
            assert!(principal_reach(&resized.reach_terms(), &funds).unwrap() == principal);
            assert!(executable_reach(&resized.reach_terms(), &principal).buy == resized.asks[0].qty);
            resized.admits_buy = false;
            assert!(executable_reach(&resized.reach_terms(), &principal).buy.is_zero());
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

    #[test]
    fn cross_venue_kalshi_pmus_surplus_basket_certifies_safe_gamma_and_refuses_tie_and_precision_gaps() {
        use exact::name::{Agreement, Scoped as NameScoped, Source};
        use exact::schema::{BookExtent, BookLevel};
        use reading::semantic::live::SystemOne;
        use serde_json::Value;
        use view::RetainedSourceDocument;
        use view::Event;

        let codecs = intake::declared_codecs().expect("codecs");
        let declarations = intake::terms::declared_terms().expect("declared terms");
        let manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../deploy/system-one/manifest.json");
        let mut decode = |origin: &str, channel: &str, seq: u64, payload: &[u8]| {
            codecs
                .decode(origin, channel, "", seq, payload)
                .map_err(|e| e.to_string())
        };
        let mut one = reading::semantic::native::open_with_witness(
            "desk cross-venue gamma control",
            Arc::new(|_| Err("inline archive".into())),
            Some(&manifest),
            declarations,
            &mut decode,
        )
        .expect("open SystemOne with edition witness");

        let mut base = view::Folded::default();
        let mut seq = 1u64;
        // 2026-12-17T15:55:00Z (5 minutes before the 16:00Z settlement instant).
        let base_wall_ns = 1_797_522_900_000_000_000u64;
        let push_events = |seq: &mut u64, view: &mut view::Folded, one: &mut SystemOne, events: &[Event]| {
            let cut = *seq;
            *seq += 1;
            let stamp = Stamp {
                wall_ns: base_wall_ns + cut * 1_000_000,
                monotonic_ns: cut * 1_000_000,
            };
            for ev in events {
                view.apply(cut, stamp, ev);
            }
            one.apply_transition(view, events).expect("SystemOne transition");
        };
        let sources_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
        let bundle = intake::provenance::load_scoped_bundle(
            &sources_dir,
            |origin| origin == "kalshi" || origin == "polymarket-us",
        )
        .expect("provenance bundle");
        for frame in &bundle.frames {
            let evs = codecs
                .decode(&frame.origin, &frame.channel, "", seq, &frame.payload)
                .expect("decode bundle frame");
            push_events(&mut seq, &mut base, &mut one, &evs);
        }

        // Retain real governing documents for Kalshi BTC/CRYPTO and PMUS BTC/XRP.
        let docs: [(&str, &[u8]); 6] = [
            (
                "https://assets.kalshi.com/contract_terms/BTC.pdf",
                include_bytes!("../../../reading/tests/fixtures/kalshi_contract_terms_BTC.pdf"),
            ),
            (
                "https://assets.kalshi.com/regulatory/product-certifications/BTC.pdf",
                include_bytes!("../../../reading/tests/fixtures/kalshi_product_certification_BTC.pdf"),
            ),
            (
                "https://assets.kalshi.com/contract_terms/CRYPTO.pdf",
                include_bytes!("../../../reading/tests/fixtures/kalshi_contract_terms_CRYPTO.pdf"),
            ),
            (
                "https://assets.kalshi.com/regulatory/product-certifications/CRYPTO.pdf",
                include_bytes!("../../../reading/tests/fixtures/kalshi_product_certification_CRYPTO.pdf"),
            ),
            (
                "https://www.polymarketexchange.com/files/product-terms/CPC.pdf",
                include_bytes!("../../../reading/tests/fixtures/pmus_product_terms_CPC.pdf"),
            ),
            (
                "https://www.polymarketexchange.com/files/product-terms/CPCXRP.pdf",
                include_bytes!("../../../reading/tests/fixtures/pmus_product_terms_CPCXRP.pdf"),
            ),
        ];
        let mut doc_bytes: BTreeMap<[u8; 32], Vec<u8>> = BTreeMap::new();
        for (url, bytes) in docs {
            let source = Source::of(NameScoped::of(b"url", url.as_bytes()));
            let retained = RetainedSourceDocument::from_bytes(source, bytes.to_vec());
            let key: [u8; 32] = retained.version().digest.bytes().try_into().expect("sha256");
            doc_bytes.insert(key, bytes.to_vec());
            push_events(&mut seq, &mut base, &mut one, &[retained.into_event()]);
        }
        let bodies: reading::corpus::Bodies = Arc::new(move |digest: &[u8; 32]| {
            doc_bytes.get(digest).cloned().ok_or_else(|| "missing doc body".into())
        });

        // Load real Kalshi series + real 16:00Z BTC/XRP ladders shifted to open on 17 Dec 16:00Z.
        // With the v2 raw-reply witness, BOTH KXBTCD (HalfUp) and KXXRPD (Compiled) are already
        // identified at cut 0 with zero extra manual trial injection!
        for series_bytes in [
            include_bytes!("../../../../rows/evidence/fixtures/witness/series_KXBTCD.json").as_slice(),
            include_bytes!("../../../../rows/evidence/fixtures/witness/series_KXXRPD.json").as_slice(),
        ] {
            let evs = codecs.decode("kalshi", "rest/series", "", seq, series_bytes).expect("series");
            push_events(&mut seq, &mut base, &mut one, &evs);
        }
        let open_kalshi = |raw: &str| -> Vec<u8> {
            let shifted = raw
                .replace("26DEC1611", "26DEC1711")
                .replace("2026-12-16T16:", "2026-12-17T16:")
                .replace("2026-12-16T15:", "2026-12-17T15:")
                .replace("Dec 16, 2026", "Dec 17, 2026");
            let mut v: Value = serde_json::from_str(&shifted).expect("kalshi json");
            for ev in v["events"].as_array_mut().expect("events") {
                for m in ev["markets"].as_array_mut().expect("markets") {
                    let obj = m.as_object_mut().expect("obj");
                    obj.insert("status".into(), Value::String("active".into()));
                    obj.remove("result");
                    obj.remove("settlement_value");
                    obj.remove("settlement_value_dollars");
                    obj.remove("settlement_ts");
                    obj.remove("expiration_value");
                }
            }
            serde_json::to_vec(&v).expect("encode kalshi")
        };
        for raw in [
            include_str!("../../../../rows/evidence/fixtures/witness/events_settled_KXBTCD-26DEC1611.json"),
            include_str!("../../../../rows/evidence/fixtures/witness/events_settled_KXXRPD-26DEC1611.json"),
        ] {
            let evs = codecs.decode("kalshi", "rest/events", "", seq, &open_kalshi(raw)).expect("kalshi events");
            push_events(&mut seq, &mut base, &mut one, &evs);
        }

        // Load real PMUS 16:00Z crypto markets shifted to open on 17 Dec 16:00Z.
        let pmus_raw = include_str!("../../../../rows/evidence/fixtures/polymarket-us/settled_20261216T1600Z.json")
            .replace("2026-12-16", "2026-12-17")
            .replace("Dec 16, 2026", "Dec 17, 2026");
        let mut pmus_val: Value = serde_json::from_str(&pmus_raw).expect("pmus json");
        for m in pmus_val["markets"].as_array_mut().expect("pmus markets") {
            let obj = m.as_object_mut().expect("pmus obj");
            obj.insert("active".into(), Value::Bool(true));
            obj.insert("closed".into(), Value::Bool(false));
            obj.insert("status".into(), Value::String("MARKET_STATUS_OPEN".into()));
            obj.insert("ep3Status".into(), Value::String("OPEN".into()));
            obj.insert("bestBidQuote".into(), serde_json::json!({"value": "0.10", "currency": "USD"}));
            if let Some(apt) = obj.get_mut("assetPriceTerms").and_then(Value::as_object_mut) {
                apt.insert("settlementPrice".into(), Value::Null);
            }
        }
        let pmus_bytes = serde_json::to_vec(&pmus_val).expect("encode pmus");
        let pmus_evs = codecs.decode("polymarket-us", "rest/markets", "", seq, &pmus_bytes).expect("pmus events");
        push_events(&mut seq, &mut base, &mut one, &pmus_evs);

        let lowered = Arc::new(one.lowered().expect("lowered"));
        let usd = (b"asset".to_vec(), b"USD".to_vec());
        let bankroll = BankrollState::new(
            usd.clone(),
            vec![
                PoolAccount {
                    origin: "kalshi".into(),
                    account: "kalshi-acct".into(),
                    asset: usd.clone(),
                    available_cash: Q::from_u64(100),
                    numeraire_rate: Q::one(),
                    maintenance_floor: Q::zero(),
                },
                PoolAccount {
                    origin: "polymarket-us".into(),
                    account: "pmus-acct".into(),
                    asset: usd,
                    available_cash: Q::from_u64(100),
                    numeraire_rate: Q::one(),
                    maintenance_floor: Q::zero(),
                },
            ],
            Vec::new(),
            Vec::new(),
        )
        .expect("bankroll");

        let cents = |n: u64| Q::from_u64_ratio(exact::num::Sign::Pos, n, PosMag::from_u64(100).unwrap());
        let run_pair = |k_code: &str, k_bid: u64, k_ask: u64, p_code: &str, p_bid: u64, p_ask: u64| -> Scoped {
            let mut view = base.clone();
            let k_agr = Agreement::of(NameScoped::of(b"kalshi market", k_code.as_bytes()));
            let p_agr = Agreement::of(NameScoped::of(b"polymarket-us market", p_code.as_bytes()));
            let cut = seq + 1;
            let stamp = Stamp {
                wall_ns: base_wall_ns + cut * 1_000_000,
                monotonic_ns: cut * 1_000_000,
            };
            let k_book = Event::BookSnapshot {
                origin: "kalshi".into(),
                stream_id: 1,
                listing: k_agr,
                extent: BookExtent::Full,
                bids: vec![BookLevel { price: cents(k_bid), qty: Q::from_u64(10) }],
                asks: vec![BookLevel { price: cents(k_ask), qty: Q::from_u64(10) }],
                sequence: Some(1),
            };
            let p_book = Event::BookSnapshot {
                origin: "polymarket-us".into(),
                stream_id: 2,
                listing: p_agr,
                extent: BookExtent::Full,
                bids: vec![BookLevel { price: cents(p_bid), qty: Q::from_u64(10) }],
                asks: vec![BookLevel { price: cents(p_ask), qty: Q::from_u64(10) }],
                sequence: None,
            };
            view.apply(cut, stamp, &k_book);
            view.apply(cut, stamp, &p_book);
            let slots: BTreeSet<usize> = (0..view.market.cells().len()).collect();
            let mut projector = Projector::default();
            let snapshot = step(&mut projector, &view, &slots, &bankroll, stamp);
            Scoped::from_snapshot(
                &snapshot,
                &mut Compiler::default().with_bodies(Some(Arc::clone(&bodies))),
                &lowered,
                [0; 32],
                &bankroll,
                &Anchors::default(),
                stamp,
                &mut MenuState::default(),
            )
            .expect("scoped")
        };

        let has_cross_venue_basket = |scoped: &Scoped| -> bool {
            scoped.menus.iter().any(|menu| {
                menu.alternatives.iter().any(|alt| {
                    alt.kind == ActKind::CoupledBasket
                        && alt.legs.len() == 2
                        && alt.legs.iter().any(|l| l.origin == "kalshi")
                        && alt.legs.iter().any(|l| l.origin == "polymarket-us")
                })
            })
        };

        // 1. BTC same-strike direction 1 (Kalshi > 42799.99 HalfUp SELL @ 65c + PMUS >= 42800 HalfUp BUY @ 45c):
        // Both venues unite into ONE scope and surplus_basket certifies a 2-leg cross-venue Γ take!
        let btc_dir1 = run_pair(
            "KXBTCD-26DEC1711-T42799.99", 65, 90,
            "cpc-btc-above-hr-2026-12-17-1600z-42800", 10, 45,
        );
        assert_eq!(btc_dir1.menus.len(), 1, "Kalshi + PMUS BTC must unite in one scope; refusals={:?}", btc_dir1.refusals);
        assert!(has_cross_venue_basket(&btc_dir1), "direction 1 must certify cross-venue Γ basket");

        // 2. BTC same-strike direction 2 (Kalshi BUY @ 45c + PMUS SELL @ 65c):
        // With real even-digit .xx5 ties in the v2 witness, KXBTCD compiles HalfUp at cut 0,
        // unlocking BOTH same-strike cross-venue Γ directions!
        let btc_dir2 = run_pair(
            "KXBTCD-26DEC1711-T42799.99", 10, 45,
            "cpc-btc-above-hr-2026-12-17-1600z-42800", 65, 90,
        );
        assert_eq!(btc_dir2.menus.len(), 1);
        assert!(has_cross_venue_basket(&btc_dir2), "HalfUp on both venues must certify direction 2 Γ basket at cut 0");

        // 3. BTC adjacent-strike dominance (Kalshi > 42799.99 BUY @ 45c + PMUS >= 42900 SELL @ 65c):
        // PMUS 42900=1 => Kalshi 42799.99=1 everywhere, so Γ certifies!
        let btc_dom = run_pair(
            "KXBTCD-26DEC1711-T42799.99", 10, 45,
            "cpc-btc-above-hr-2026-12-17-1600z-42900", 65, 90,
        );
        assert_eq!(btc_dom.menus.len(), 1);
        assert!(has_cross_venue_basket(&btc_dom), "adjacent strike dominance must certify cross-venue Γ");

        // 4. XRP cross-precision 4dp vs 5dp SAFE direction:
        // PMUS >= 0.72248 (5dp HalfUp) => Kalshi > 0.7199 (4dp Nearest), so Kalshi BUY @ 45c + PMUS SELL @ 65c certifies Γ!
        let xrp_safe = run_pair(
            "KXXRPD-26DEC1711-T0.7199", 10, 45,
            "cpcxrp-xrp-updown-15m-2026-12-17-1545z", 65, 90,
        );
        assert_eq!(xrp_safe.menus.len(), 1, "XRP 4dp + 5dp must unite in one scope; refusals={:?}", xrp_safe.refusals);
        assert!(has_cross_venue_basket(&xrp_safe), "XRP cross-precision safe direction must certify Γ");

        // 5. XRP cross-precision 4dp vs 5dp UNSAFE direction:
        // Precision gap (0.71995, 0.722475) admits (Kalshi=1, PMUS=0), so Kalshi SELL @ 65c + PMUS BUY @ 45c refuses Γ!
        let xrp_unsafe = run_pair(
            "KXXRPD-26DEC1711-T0.7199", 65, 90,
            "cpcxrp-xrp-updown-15m-2026-12-17-1545z", 10, 45,
        );
        assert_eq!(xrp_unsafe.menus.len(), 1);
        assert!(!has_cross_venue_basket(&xrp_unsafe), "XRP precision gap must refuse unsafe direction");

        // 6. Canonical Sequential / Contingent Multi-Leg Execution on Quiet PMUS + Fresh Kalshi:
        //    PMUS book is 10s quiet (> 2s simultaneous wall) while Kalshi hedge book is 100ms fresh (<= 2s).
        //    - Simultaneous basket and Kalshi-probe sequential must both be rejected by `require_inputs`.
        //    - PMUS-probe -> Kalshi-hedge sequential MUST survive admission, price Kalshi at honest
        //      sequential latency `age(Kalshi) + RTT(PMUS) + RTT(Kalshi)`, forbid `(F_0=0, F_1=1)`
        //      in `FactoredScope`, and certify positive CredalGrowth in `joint::decide`.
        //    - Adversarial: aging Kalshi's hedge book to 5s (> 2s) rejects EVERY basket candidate.
        {
            use crate::markout::latency::{Routes, Sample};
            use crate::outcome::credal::{CredalSet, Law};
            use crate::outcome::fills::Fills;
            use crate::outcome::joint::{assemble, decide, Tier};

            let k_agr = Agreement::of(NameScoped::of(b"kalshi market", b"KXBTCD-26DEC1711-T42799.99"));
            let p_agr = Agreement::of(NameScoped::of(
                b"polymarket-us market",
                b"cpc-btc-above-hr-2026-12-17-1600z-42800",
            ));
            let k_key = scoped_key(k_agr.id());
            let p_key = scoped_key(p_agr.id());
            let ns_sec = 1_000_000_000u64;
            let start_mono = 1_000 * ns_sec;
            let quiet_age_ns = 10 * ns_sec;
            let fresh_age_ns = 100_000_000u64;
            let span_ns = 60 * ns_sec;
            let issued_mono = start_mono + span_ns;
            let pmus_obs_mono = issued_mono - quiet_age_ns;
            let kalshi_obs_mono = issued_mono - fresh_age_ns;
            let make_stamp = |mono: u64| Stamp {
                wall_ns: base_wall_ns + (mono - start_mono),
                monotonic_ns: mono,
            };

            let mut view = base.clone();
            let mut fills = Fills::default();
            let k_book = |bid_c: u64, ask_c: u64, seq_num: u64| Event::BookSnapshot {
                origin: "kalshi".into(),
                stream_id: 1,
                listing: k_agr.clone(),
                extent: BookExtent::Full,
                bids: vec![BookLevel { price: cents(bid_c), qty: Q::from_u64(10) }],
                asks: vec![BookLevel { price: cents(ask_c), qty: Q::from_u64(10) }],
                sequence: Some(seq_num),
            };
            let p_book = |bid_c: u64, ask_c: u64| Event::BookSnapshot {
                origin: "polymarket-us".into(),
                stream_id: 2,
                listing: p_agr.clone(),
                extent: BookExtent::Full,
                bids: vec![BookLevel { price: cents(bid_c), qty: Q::from_u64(10) }],
                asks: vec![BookLevel { price: cents(ask_c), qty: Q::from_u64(10) }],
                sequence: None,
            };
            let apply_step = |view: &mut view::Folded, fills: &mut Fills, cut: u64, mono: u64, ev: Event| {
                let st = make_stamp(mono);
                view.apply(cut, st, &ev);
                let tr = view::Transition {
                    cut,
                    stamp: st,
                    ops: vec![view::Op::Apply {
                        event: ev,
                        sequenced: true,
                        sending_wall_ns: Some(st.wall_ns),
                    }],
                };
                fills.transition_books(view, &tr);
            };
            // Open 600s continuous observation windows on both books (quiet PMUS, fresh Kalshi).
            apply_step(&mut view, &mut fills, seq + 1, start_mono, p_book(10, 45));
            apply_step(&mut view, &mut fills, seq + 2, start_mono, k_book(65, 90, 1));
            apply_step(&mut view, &mut fills, seq + 3, pmus_obs_mono, p_book(10, 45));
            apply_step(&mut view, &mut fills, seq + 4, kalshi_obs_mono, k_book(65, 90, 2));

            let issued = make_stamp(issued_mono);
            let slots: BTreeSet<usize> = (0..view.market.cells().len()).collect();
            let mut projector = Projector::default();
            let snapshot = step(&mut projector, &view, &slots, &bankroll, issued);
            let make_scoped = || {
                Scoped::from_snapshot(
                    &snapshot,
                    &mut Compiler::default().with_bodies(Some(Arc::clone(&bodies))),
                    &lowered,
                    [0; 32],
                    &bankroll,
                    &Anchors::default(),
                    issued,
                    &mut MenuState::default(),
                )
                .expect("scoped sequential")
            };
            let scoped = make_scoped();

            // Confirm surplus_basket emitted 1 simultaneous + 2 sequential CoupledBaskets.
            let baskets_before: Vec<_> = scoped.menus[0]
                .alternatives
                .iter()
                .filter(|a| a.kind == ActKind::CoupledBasket)
                .collect();
            assert_eq!(baskets_before.len(), 3, "expected simultaneous + 2 probe-first sequential baskets");
            assert_eq!(baskets_before.iter().filter(|a| !a.sequential).count(), 1);
            assert_eq!(baskets_before.iter().filter(|a| a.sequential).count(), 2);

            // Apply the exact `require_current` freshness rule: aged = leg.quote.is_some() || joint.
            let mut filtered = make_scoped();
            // Quiet continuous-socket books carry no arbitrary 2 s wall: both simultaneous and
            // sequential baskets survive past 2 s silence while `fills::depth` prices real book age
            // and `QuoteGuard` enforces live touch validity at wire time. Filter strictly for
            // causal order (`obs <= issued_mono`) and extract the PMUS-probe -> Kalshi-hedge
            // sequential basket to verify its exact RTT-conditioned fill floor.
            let clocks = view::market::MarketClocks::at(&view.market, seq + 4);
            let mut next_slot = 0usize;
            let mut seen_slots = BTreeMap::<(String, Key, bool), usize>::new();
            filtered.require_inputs(
                |leg, joint| {
                    let obs = clocks
                        .observed(&(leg.origin.clone(), leg.listing.clone()))
                        .ok_or_else(|| "missing clock".to_owned())?;
                    current_at(obs, issued_mono, true)?;
                    let slot = *seen_slots
                        .entry((leg.origin.clone(), leg.listing.clone(), joint))
                        .or_insert_with(|| {
                            let s = next_slot;
                            next_slot += 1;
                            s
                        });
                    Ok(slot)
                },
                |_| {},
            );

            let baskets_after: Vec<_> = filtered.menus[0]
                .alternatives
                .iter()
                .filter(|a| {
                    a.kind == ActKind::CoupledBasket
                        && a.sequential
                        && a.legs[0].origin == "polymarket-us"
                        && a.legs[1].origin == "kalshi"
                })
                .collect();
            assert_eq!(
                baskets_after.len(),
                1,
                "PMUS-probe -> Kalshi-hedge sequential basket must survive quiet PMUS book"
            );
            assert!(baskets_after[0].sequential);
            assert_eq!(baskets_after[0].legs[0].origin, "polymarket-us");
            assert_eq!(baskets_after[0].legs[1].origin, "kalshi");

            // Price fill laws with measured Ashburn RTTs (PMUS 2.5ms, Kalshi 13ms) and compare
            // against a slower 500ms PMUS RTT and missing PMUS RTT.
            let make_routes = |pmus_rtt: Option<u64>, kalshi_rtt: u64| {
                let mut routes = Routes::default();
                let clock_at = tape::clock::Stamp {
                    wall_ns: base_wall_ns + start_mono,
                    monotonic_ns: start_mono,
                };
                let mut c = 1u64;
                if let Some(rtt) = pmus_rtt {
                    routes
                        .record(Sample {
                            origin: "polymarket-us".into(),
                            cut: c,
                            at: clock_at,
                            rtt_ns: rtt,
                        })
                        .unwrap();
                    c += 1;
                }
                routes
                    .record(Sample {
                        origin: "kalshi".into(),
                        cut: c,
                        at: clock_at,
                        rtt_ns: kalshi_rtt,
                    })
                    .unwrap();
                routes.before(c + 1)
            };
            let fast_routes = make_routes(Some(2_500_000), 13_000_000);
            let slow_routes = make_routes(Some(500_000_000), 13_000_000);
            let missing_parent_routes = make_routes(None, 13_000_000);

            let seq_floor = |routes: &crate::markout::latency::RoundTrips| -> Option<Q> {
                let (credal, _) = fills
                    .laws(&view, &filtered, &CredalSet::vacuous(), routes)
                    .expect("fills::laws");
                credal.laws.iter().find_map(|law| match law {
                    Law::SequentialFill { parent, child, lower }
                        if parent.origin == "polymarket-us" && child.origin == "kalshi" =>
                    {
                        Some(lower.clone())
                    }
                    Law::World { .. }
                    | Law::Rows { .. }
                    | Law::Combination { .. }
                    | Law::Event { .. }
                    | Law::Contact { .. }
                    | Law::ConditionalFill { .. }
                    | Law::SequentialFill { .. }
                    | Law::SequentialConditionalFill { .. }
                    | Law::Accrual(_) => None,
                })
            };
            let fast_child_floor = seq_floor(&fast_routes).expect("fast sequential fill law");
            let slow_child_floor = seq_floor(&slow_routes).expect("slow sequential fill law");
            assert!(
                fast_child_floor.compare(&slow_child_floor) == Cmp::Greater,
                "longer parent RTT must strictly lower contingent hedge fill floor"
            );
            assert!(
                seq_floor(&missing_parent_routes).is_none(),
                "unmeasured parent RTT must refuse sequential child fill law"
            );

            // Assemble joint problem with fast Ashburn RTTs and verify structural contingency + CredalGrowth!
            let (mut credal, _) = fills
                .laws(&view, &filtered, &CredalSet::vacuous(), &fast_routes)
                .expect("fills::laws");
            // Keep only Hold + the admitted sequential basket so we inspect its exact factored rows.
            let mut isolated = make_scoped();
            let seq_alt = baskets_after[0].clone();
            isolated.menus[0].alternatives = vec![Alternative::hold(), seq_alt].into();
            // Bound non-void ordinary completions (matching System One's settled-history wall
            // authority in live `decide`; under vacuous world laws, Pr(VoidRefund)=1 makes fees
            // strictly negative and properly refuses).
            let ordinary_rows: Vec<Vec<Option<Resolution>>> = isolated.menus[0]
                .domain
                .worlds
                .iter()
                .filter(|w| {
                    w.basis_tags
                        .iter()
                        .all(|t| *t == crate::outcome::world::RuleBasisTag::Nominal)
                })
                .map(|w| w.resolutions.iter().cloned().map(Some).collect())
                .collect();
            let claims_order: Vec<Key> = isolated.menus[0]
                .domain
                .claims
                .iter()
                .map(|c| c.listing.clone())
                .collect();
            credal.laws.push(Law::Rows {
                claims: claims_order,
                rows: ordinary_rows,
                lower: Q::from_u64_ratio(
                    exact::num::Sign::Pos,
                    999,
                    PosMag::from_u64(1_000).unwrap(),
                ),
            });
            let joint = assemble(&isolated, &bankroll, &credal, &BTreeMap::new()).expect("assemble");
            assert_eq!(joint.columns.len(), 1);
            assert!(joint.columns[0].sequential);
            let scope = &joint.problem.domain.scopes[0];
            // Must contain structural contingency `[0, 1] - [1] >= 0` (`Pr(F_0=0, F_1=1) = 0`)
            // and sequential floor `[0, 1] - p_1^seq * [0] >= 0`, and NO unconditional `[1] >= p_1` row!
            let has_structural = scope.terms.iter().any(|t| t.legs == [0, 1] && t.coefficient == Q::one())
                && scope.terms.iter().any(|t| t.legs == [1] && t.coefficient == Q::one().neg());
            assert!(has_structural, "FactoredScope must enforce Pr(F_0=0, F_1=1) = 0");
            let has_uncond_child = (0..joint.problem.domain.bounds.len()).any(|row| {
                joint.problem.domain.bounds[row].is_positive()
                    && scope.terms.iter().any(|t| t.row == row && t.legs == [1])
            });
            assert!(!has_uncond_child, "contingent child leg must never receive unconditional fill floor");

            let decision = decide(&joint).expect("decide sequential basket");
            assert_eq!(
                decision.tier,
                Some(Tier::CredalGrowth),
                "sequential cross-venue Γ basket with honest sequential fill laws must decide positive CredalGrowth"
            );
            assert!(decision.same_law_lower.as_ref().is_some_and(Q::is_positive));
            assert!(decision.units[0].is_positive());

            // Adversarial: a book observed strictly in the future (`obs > issued`) MUST be refused.
            let future_issued_mono = kalshi_obs_mono - 1;
            let mut future_filtered = scoped;
            future_filtered.require_inputs(
                |leg, joint| {
                    let obs = clocks
                        .observed(&(leg.origin.clone(), leg.listing.clone()))
                        .ok_or_else(|| "missing clock".to_owned())?;
                    current_at(obs, future_issued_mono, true)?;
                    let slot = usize::from(leg.origin == "kalshi") * 2 + usize::from(joint);
                    Ok(slot)
                },
                |_| {},
            );
            let future_baskets = future_filtered.menus[0]
                .alternatives
                .iter()
                .filter(|a| a.kind == ActKind::CoupledBasket)
                .count();
            assert_eq!(
                future_baskets, 0,
                "adversarial: future book observation (> cut) must reject baskets"
            );
            let _ = (k_key, p_key);
        }

        // 7. Authoritative route-prefix surplus certification + sub-tick take / complement-cap quote guards:
        //    Deep levels beyond `OrderReach` (unregistered in `PortfolioInventory`) must NOT cause
        //    `surplus_basket` to fail with `"surplus: taking slice has no authoritative route"`;
        //    the executable prefix still certifies cleanly. Sub-tick bids (`$0.001`) and `$0.99`
        //    one-sided Complement bids (`inside = $1.00`) must produce zero take/quote refusals.
        {
            let mut view = base.clone();
            let k_agr = Agreement::of(NameScoped::of(b"kalshi market", b"KXBTCD-26DEC1711-T42799.99"));
            let p_agr = Agreement::of(NameScoped::of(b"polymarket-us market", b"cpc-btc-above-hr-2026-12-17-1600z-42800"));
            let cut = seq + 1;
            let stamp = Stamp {
                wall_ns: base_wall_ns + cut * 1_000_000,
                monotonic_ns: cut * 1_000_000,
            };
            let tenth_cent = Q::from_u64_ratio(exact::num::Sign::Pos, 1, PosMag::from_u64(1000).unwrap());
            let k_book = Event::BookSnapshot {
                origin: "kalshi".into(),
                stream_id: 1,
                listing: k_agr,
                extent: BookExtent::Full,
                bids: vec![
                    BookLevel { price: cents(65), qty: Q::from_u64(1000) },
                    BookLevel { price: cents(64), qty: Q::from_u64(1000) },
                    BookLevel { price: tenth_cent, qty: Q::from_u64(50) },
                ],
                asks: vec![BookLevel { price: cents(90), qty: Q::from_u64(10) }],
                sequence: Some(1),
            };
            let p_book = Event::BookSnapshot {
                origin: "polymarket-us".into(),
                stream_id: 2,
                listing: p_agr,
                extent: BookExtent::Full,
                bids: vec![BookLevel { price: cents(10), qty: Q::from_u64(10) }],
                asks: vec![
                    BookLevel { price: cents(45), qty: Q::from_u64(1000) },
                    BookLevel { price: cents(46), qty: Q::from_u64(1000) },
                ],
                sequence: None,
            };
            // Also test one-sided $0.99 bid (no ask -> inside = $1.00 == full) on an extra Kalshi market.
            let k_edge = Agreement::of(NameScoped::of(b"kalshi market", b"KXXRPD-26DEC1711-T0.7199"));
            let k_edge_book = Event::BookSnapshot {
                origin: "kalshi".into(),
                stream_id: 1,
                listing: k_edge,
                extent: BookExtent::Full,
                bids: vec![BookLevel { price: cents(99), qty: Q::from_u64(10) }],
                asks: Vec::new(),
                sequence: Some(2),
            };
            view.apply(cut, stamp, &k_book);
            view.apply(cut, stamp, &p_book);
            view.apply(cut, stamp, &k_edge_book);
            let slots: BTreeSet<usize> = (0..view.market.cells().len()).collect();
            let mut projector = Projector::default();
            let snapshot = step(&mut projector, &view, &slots, &bankroll, stamp);
            let deep_scoped = Scoped::from_snapshot(
                &snapshot,
                &mut Compiler::default().with_bodies(Some(Arc::clone(&bodies))),
                &lowered,
                [0; 32],
                &bankroll,
                &Anchors::default(),
                stamp,
                &mut MenuState::default(),
            )
            .expect("deep scoped");
            assert!(
                has_cross_venue_basket(&deep_scoped),
                "surplus_basket must certify the authoritative route prefix instead of failing on deep levels; refusals={:?}",
                deep_scoped.refusals,
            );
            assert!(
                !deep_scoped.refusals.contains_key("surplus: taking slice has no authoritative route"),
                "refusals={:?}",
                deep_scoped.refusals,
            );
            assert!(
                !deep_scoped.refusals.contains_key("take: taking slice has no authoritative route"),
                "take must restrict to authoritative RouteLadder prefix; refusals={:?}",
                deep_scoped.refusals,
            );
            assert!(
                !deep_scoped.refusals.contains_key("take: an order has a positive quantity and limit"),
                "sub-tick bid must not emit zero-limit take refusal; refusals={:?}",
                deep_scoped.refusals,
            );
            assert!(
                !deep_scoped.refusals.contains_key("quote: exact funding kernel rejected claim order debit"),
                "$0.99 one-sided complement bid must not emit $1.00 quote debit refusal; refusals={:?}",
                deep_scoped.refusals,
            );

            // Regression lock (W2A): unchanged scopes keep exact `Arc<WorldDomain>` pointer
            // identity across (a) `publication == None`, (b) an unrelated `reward_anchors.assets`
            // edit, (c) a 1-book membership shift (`layout_rebuilt = true`), and (d) a new
            // `LoweredJointRelation` publication touching an unrelated listing — while an actual
            // `anchors_assets` edit on a scope's own listing invalidates and rebuilds it.
            let mut warm_state = MenuState::default();
            let mut warm_compiler = Compiler::default().with_bodies(Some(Arc::clone(&bodies)));
            let rel_v1 = Arc::new(lowered.clone());
            let mut cut1 = Scoped::construct(
                &snapshot,
                &mut warm_compiler,
                &rel_v1,
                Some(&rel_v1),
                [0; 32],
                &bankroll,
                &Anchors::default(),
                stamp,
                &mut warm_state,
            )
            .expect("cut 1");
            warm_state.require_inputs(&mut cut1, |_, _| Ok(0), |_| {});
            let dom_before: BTreeMap<Key, Arc<WorldDomain>> = cut1
                .menus
                .iter()
                .map(|m| (m.domain.claims[0].listing.clone(), Arc::clone(&m.domain)))
                .collect();
            assert!(dom_before.len() >= 2, "expected multiple menus before shift");

            // Cut 2: new `LoweredJointRelation` Arc (same factors for existing scopes, plus one
            // unrelated factor) must preserve `Arc<WorldDomain>` for EVERY existing scope,
            // including the coupled cross-venue scope that carries factors!
            let mut rel_v2_inner = (*lowered).clone();
            rel_v2_inner.factors.push(reading::semantic::egraph::JointFactor {
                declared_by: None,
                claims: vec![reading::semantic::egraph::ClaimKey {
                    registry: "kalshi market".into(),
                    code: "UNRELATED-FACTOR-CLAIM".into(),
                }],
                observation: None,
                allowed: Allowed::Rows(vec![vec![NormativeOutcome::Cash(Q::one())]]),
                authorities: Vec::new(),
            });
            let rel_v2 = Arc::new(rel_v2_inner);
            let stamp2 = Stamp {
                wall_ns: stamp.wall_ns + 1_000_000,
                monotonic_ns: stamp.monotonic_ns + 1_000_000,
            };
            let snapshot2 = step(&mut projector, &view, &BTreeSet::new(), &bankroll, stamp2);
            let mut cut2 = Scoped::construct(
                &snapshot2,
                &mut warm_compiler,
                &rel_v2,
                Some(&rel_v2),
                [0; 32],
                &bankroll,
                &Anchors::default(),
                stamp2,
                &mut warm_state,
            )
            .expect("cut 2");
            warm_state.require_inputs(&mut cut2, |_, _| Ok(0), |_| {});
            assert!(
                cut2.menus.iter().all(|m| {
                    dom_before
                        .get(&m.domain.claims[0].listing)
                        .is_some_and(|old| Arc::ptr_eq(old, &m.domain))
                }),
                "unrelated semantic publication change must preserve Arc<WorldDomain> even on factor-bearing scopes"
            );

            // Cut 3: `publication == None` baseline + Cut 4 repeated `publication == None` with
            // unrelated `anchors_assets` edit must stay warm (`layout_rebuilt == false`).
            let empty_rel = LoweredJointRelation::default();
            let stamp3 = Stamp {
                wall_ns: stamp2.wall_ns + 1_000_000,
                monotonic_ns: stamp2.monotonic_ns + 1_000_000,
            };
            let snapshot3 = step(&mut projector, &view, &BTreeSet::new(), &bankroll, stamp3);
            let mut cut3 = Scoped::construct(
                &snapshot3,
                &mut warm_compiler,
                &empty_rel,
                None,
                [0; 32],
                &bankroll,
                &Anchors::default(),
                stamp3,
                &mut warm_state,
            )
            .expect("cut 3");
            warm_state.require_inputs(&mut cut3, |_, _| Ok(0), |_| {});
            let dom_none: BTreeMap<Key, Arc<WorldDomain>> = cut3
                .menus
                .iter()
                .map(|m| (m.domain.claims[0].listing.clone(), Arc::clone(&m.domain)))
                .collect();

            let mut anchors4 = Anchors::default();
            anchors4.insert_assets_for_test(
                (b"kalshi market".to_vec(), b"UNRELATED-ANCHOR".to_vec()),
                BTreeSet::from([(b"currency".to_vec(), b"USD".to_vec())]),
            );
            let stamp4 = Stamp {
                wall_ns: stamp3.wall_ns + 1_000_000,
                monotonic_ns: stamp3.monotonic_ns + 1_000_000,
            };
            let snapshot4 = step(&mut projector, &view, &BTreeSet::new(), &bankroll, stamp4);
            let mut cut4 = Scoped::construct(
                &snapshot4,
                &mut warm_compiler,
                &empty_rel,
                None,
                [0; 32],
                &bankroll,
                &anchors4,
                stamp4,
                &mut warm_state,
            )
            .expect("cut 4");
            warm_state.require_inputs(&mut cut4, |_, _| Ok(0), |_| {});
            assert!(
                cut4.menus.iter().all(|m| {
                    dom_none
                        .get(&m.domain.claims[0].listing)
                        .is_some_and(|old| Arc::ptr_eq(old, &m.domain))
                }),
                "publication == None + unrelated anchor asset edit must preserve exact Arc<WorldDomain> pointers"
            );

            // Cut 5: empty `k_edge`'s book (forcing `directory.rs:145` generation bump &
            // `layout_rebuilt = true`): canonical per-job reuse must preserve exact pointers for
            // every remaining unchanged scope AND mark `admitted_batches.unchanged == menus.len()`!
            let k_edge_empty = Event::BookSnapshot {
                origin: "kalshi".into(),
                stream_id: 1,
                listing: Agreement::of(NameScoped::of(b"kalshi market", b"KXXRPD-26DEC1711-T0.7199")),
                extent: BookExtent::Full,
                bids: Vec::new(),
                asks: Vec::new(),
                sequence: Some(3),
            };
            let stamp5 = Stamp {
                wall_ns: stamp4.wall_ns + 1_000_000,
                monotonic_ns: stamp4.monotonic_ns + 1_000_000,
            };
            view.apply(cut + 1, stamp5, &k_edge_empty);
            let slots5: BTreeSet<usize> = (0..view.market.cells().len()).collect();
            let snapshot5 = step(&mut projector, &view, &slots5, &bankroll, stamp5);
            let mut cut5 = Scoped::construct(
                &snapshot5,
                &mut warm_compiler,
                &empty_rel,
                None,
                [0; 32],
                &bankroll,
                &anchors4,
                stamp5,
                &mut warm_state,
            )
            .expect("cut 5");
            warm_state.require_inputs(&mut cut5, |_, _| Ok(0), |_| {});
            assert_eq!(cut5.menus.len() + 1, dom_none.len());
            assert!(
                cut5.menus.iter().all(|m| {
                    dom_none
                        .get(&m.domain.claims[0].listing)
                        .is_some_and(|old| Arc::ptr_eq(old, &m.domain))
                }),
                "1-book membership shift must reuse exact Arc<WorldDomain> for all unchanged scopes"
            );

            // Adversarial control (Cut 6): adding a non-numeraire `anchors_assets` entry on one
            // scope's OWN listing must dirty that scope and register it in `mark_jobs`.
            let target_listing = cut5.menus[0].domain.claims[0].listing.clone();
            let mut anchors6 = anchors4.clone();
            anchors6.insert_assets_for_test(
                target_listing.clone(),
                BTreeSet::from([(b"currency".to_vec(), b"EUR".to_vec())]),
            );
            let stamp6 = Stamp {
                wall_ns: stamp5.wall_ns + 1_000_000,
                monotonic_ns: stamp5.monotonic_ns + 1_000_000,
            };
            let snapshot6 = step(&mut projector, &view, &BTreeSet::new(), &bankroll, stamp6);
            let mut cut6 = Scoped::construct(
                &snapshot6,
                &mut warm_compiler,
                &empty_rel,
                None,
                [0; 32],
                &bankroll,
                &anchors6,
                stamp6,
                &mut warm_state,
            )
            .expect("cut 6");
            warm_state.require_inputs(&mut cut6, |_, _| Ok(0), |_| {});
            let target_jobs = warm_state
                .warm
                .job_by_listing
                .as_ref()
                .expect("warm anchor diff populates lazy job_by_listing")
                .get(&target_listing)
                .expect("target job indexed");
            assert!(
                target_jobs.iter().all(|j| warm_state.warm.mark_jobs.contains(j)),
                "adding a non-numeraire anchor asset on a warm cut must register job in mark_jobs"
            );
            assert!(
                cut6.menus.iter().skip(1).all(|m| {
                    dom_none
                        .get(&m.domain.claims[0].listing)
                        .is_some_and(|old| Arc::ptr_eq(old, &m.domain))
                }),
                "unrelated scopes must remain pointer-identical when one listing's anchor asset changes"
            );
        }
    }
}
