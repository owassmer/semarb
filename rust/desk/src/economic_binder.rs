//! Public market projection for a whole ordered roster. A member of ten
//! discovery groups is still one claim. A displayed alias is still one
//! physical level. Cash aggregates by exact asset only; no currency or
//! private funding estimate is an input to the observation population.
use super::*;
use crate::economic::valuation::{Frontier, Publications};
use exact::{liquidity::RouteUse, name::Scoped, num::Cmp};
use std::cell::OnceCell;
use view::liquidity::BookObservation;

#[path = "economic_roster.rs"]
mod search;

#[derive(Clone, PartialEq, Eq)]
pub struct Offer {
    pub origin: String,
    pub side: Side,
    pub book_seq: u64,
    /// Grid limit reaching the native level. The marginal price is separate.
    pub limit: Q,
    pub price: Q,
    pub capacity: Q,
    /// Total through this limit, including other levels rounding to the same tick.
    pub cumulative: Q,
    pub lot: Q,
    pub canonical: Key,
    pub resource_id: u64,
    pub route_id: u64,
}

/// Issuer-selected question on public source terms. A passive limit
/// joins its own side. Its size comes from the plan, never the queue.
#[derive(Clone, Copy)]
pub(crate) struct Registration {
    pub mode: LimitMode,
    pub lots: u64,
    pub sweep: bool,
    pub rest_until_ns: Option<u64>,
}

impl Registration {
    pub const SWEEP: Self = Self {
        mode: LimitMode::IOC,
        sweep: true,
        lots: 1,
        rest_until_ns: None,
    };

    pub fn passive(self) -> bool {
        self.mode.post_only || self.rest_until_ns.is_some()
    }
}

pub(crate) struct Grid {
    pub lot: exact::num::PosQ,
    pub tick: exact::num::PosQ,
    pub sell: bool,
    pub conditions: view::terms::OrderConditions,
}

impl Grid {
    /// Walk each native price once. Rounding may consolidate multiple
    /// physical levels at the same admissible limit.
    pub fn limits(
        &self,
        book: &view::liquidity::ExecutionBook<'_>,
        side: Side,
        registration: Registration,
    ) -> Result<Vec<(Q, exact::funding::LotRange)>, &'static str> {
        let mode = registration.mode;
        self.conditions.limit_mode(mode.post_only, mode.immediate())?;
        if side == Side::Sell && !self.sell {
            return Ok(Vec::new());
        }
        let passive = registration.passive();
        let offers_to_sell = (side == Side::Buy) != passive;
        let taking = if offers_to_sell { Side::Buy } else { Side::Sell };
        let rounding = if offers_to_sell { Rounding::Up } else { Rounding::Down };
        let (canonical, _) = book.canonical(taking, &Q::zero());
        let raw = match canonical {
            Side::Buy => book.authority.asks.iter(),
            Side::Sell => book.authority.bids.iter(),
        };
        let mut levels = raw.map(|level| {
            let (_, price) = book.canonical(canonical, &level.price);
            (rounding.apply(&self.tick, &price), &level.qty)
        }).peekable();
        let requested = Q::from_u64(registration.lots);
        let mut capacity = if passive { self.lot.to_q().mul(&requested) } else { Q::zero() };
        let against = if side == Side::Buy { Side::Sell } else { Side::Buy };
        let contra = book.touch(against);
        let mut limits = Vec::new();
        while let Some((limit, qty)) = levels.next() {
            if !passive {
                capacity = capacity.add(qty);
            }
            if levels.peek().is_some_and(|(p, _)| *p == limit) {
                continue;
            }
            if limit.is_negative() {
                return Err("negative native limit");
            }
            if passive && contra.as_ref().is_some_and(|(p, _)| match side {
                Side::Buy => limit.compare(p) != Cmp::Less,
                Side::Sell => limit.compare(p) != Cmp::Greater,
            }) {
                return Err("passive limit crosses authoritative depth");
            }
            let mut lots = self.conditions.lots(&self.lot, &limit, &capacity)?;
            if registration.sweep {
                if lots.contains(&lots.last) {
                    limits.push((limit, lots));
                }
            } else if lots.contains(&requested) {
                lots.first = requested.clone();
                lots.last = requested;
                limits.push((limit, lots));
                break;
            }
        }
        Ok(limits)
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct Request {
    pub listing: Key,
    pub origin: String,
    pub side: Side,
    pub quantity: Q,
    pub limit: Q,
}
type BookOrders = Result<Vec<(Request, u64)>, String>;

pub struct Roster {
    pub debits: BTreeMap<Key, Q>,
    pub books: Vec<u64>,
    pub evidence: Vec<u64>,
    pub publication: Option<Trigger>,
    pub receipt: Value,
}
#[derive(Default)]
struct Member {
    authority: OnceCell<Result<Vec<SourceVersion>, String>>,
    terms: BTreeMap<String, Result<ResolvedVenueTerms, String>>,
    offers: Vec<Offer>,
    grids: BTreeMap<String, Grid>,
}

pub struct Binder<'a> {
    pub(super) view: &'a View,
    pub(super) inventory: &'a LiquidityInventory,
    pub(super) publications: Publications<'a>,
    members: BTreeMap<Key, Member>,
}
fn agreement(k: &Key) -> Agreement {
    Agreement::of(Scoped::of(&k.0, &k.1))
}
fn seq(m: &Mag) -> Result<u64, String> {
    match m {
        Mag::Small { value } => Ok(*value),
        Mag::Wide { .. } => Err("record exceeds physical sequence".into()),
    }
}

impl<'a> Binder<'a> {
    pub fn new(view: &'a View, frontier: &'a Frontier) -> Result<Self, String> {
        if frontier.cut != view.cut_u64() {
            return Err("stale discovery cut".into());
        }
        let mut binder = Self::build(view, &frontier.inventory, Some(&frontier.exchanges))?;
        for root in frontier
            .domain
            .groups
            .keys()
            .filter(|a| a.kind == latent::discovery::Kind::Listing)
        {
            binder.members.entry(root.key.clone()).or_default();
        }
        Ok(binder)
    }
    pub(in crate::economic) fn from_inventory(
        view: &'a View,
        inventory: &'a LiquidityInventory,
    ) -> Result<Self, String> {
        Self::build(view, inventory, None)
    }
    fn build(
        view: &'a View,
        inventory: &'a LiquidityInventory,
        exchanges: Option<&BTreeMap<Key, crate::economic::shadow::Delivery>>,
    ) -> Result<Self, String> {
        let mut members = BTreeMap::<Key, Member>::new();
        for (origin, id) in inventory.eligible_listings() {
            let key = scoped_key(id.id());
            let listing = view.listing(id).ok_or("foreign offer")?;
            let member = members.entry(key.clone()).or_default();
            let resolved;
            let delivery = match exchanges {
                Some(all) => all.get(&key),
                None => {
                    resolved = match crate::economic::shadow::delivery(view, &listing) {
                        Ok(value) => value,
                        Err(reason) => {
                            member.terms.insert(origin.to_owned(), Err(reason));
                            continue;
                        }
                    };
                    resolved.as_ref()
                }
            }.filter(|d| d.origin == origin);
            if let Err(reason) = public_listing(view, &listing, delivery.is_some()) {
                member.terms.insert(origin.to_owned(), Err(reason));
                continue;
            }
            let terms = public_terms(view, origin, &listing, delivery.is_some());
            let grid = match (delivery, &terms) {
                (Some(x), _) => Some((&x.tick, &x.lot, x.admits_sell, &x.exchange.units)),
                (None, Ok(t)) => Some((&t.price_tick, &t.least_fill, t.admits_sell, &t.contract_size)),
                (None, Err(_)) => None,
            };
            if let Some((tick, lot, admits_sell, units)) = grid {
                let conditions = match view::terms::OrderConditions::read(&listing, units) {
                    Ok(value) => value,
                    Err(reason) => {
                        member.terms.insert(origin.to_owned(), Err(reason.to_owned()));
                        continue;
                    }
                };
                let at = view.current_utc().ok_or("missing public clock")?;
                let book = view
                    .execution_book(origin, id, &at)
                    .ok_or("retired quote authority")?;
                member.grids.insert(origin.to_owned(), Grid {
                    lot: lot.clone(),
                    tick: tick.clone(),
                    sell: admits_sell,
                    conditions,
                });
                let evidence = BookObservation::of(book.authority);
                let start = member.offers.len();
                for binding in inventory.routes_for(origin, id) {
                    let route = inventory
                        .route_capacity(binding.id)
                        .ok_or("route outside inventory")?;
                    if binding.authoritative != evidence
                        || binding.mirror.as_deref() != book.mirror.as_ref()
                    {
                        return Err("quote source changed".into());
                    }
                    let side = binding.key.side;
                    if side == Side::Sell && !admits_sell {
                        continue;
                    }
                    let limit = match side {
                        Side::Buy => Rounding::Up,
                        Side::Sell => Rounding::Down,
                    }
                    .apply(tick, &binding.key.price);
                    member.offers.push(Offer {
                        origin: origin.to_owned(),
                        side,
                        book_seq: evidence.cut,
                        limit,
                        price: binding.key.price.clone(),
                        capacity: route.capacity.clone(),
                        cumulative: Q::zero(),
                        lot: lot.to_q(),
                        canonical: scoped_key(binding.authoritative.listing.id()),
                        resource_id: route.resource_id,
                        route_id: route.id,
                    });
                }
                let levels = &mut member.offers[start..];
                levels.sort_by(|a, b| {
                    (a.side == Side::Sell)
                        .cmp(&(b.side == Side::Sell))
                        .then_with(|| {
                            let order = proposer::qmath::q_cmp(&a.price, &b.price);
                            if a.side == Side::Buy {
                                order
                            } else {
                                order.reverse()
                            }
                        })
                });
                // Matching a cut number alone cannot equate different tapes.
                // Check the priced side against its original canonical ladder,
                // including the actual quantity and physical resource index.
                for side in [Side::Buy, Side::Sell] {
                    if side == Side::Sell && !admits_sell {
                        continue;
                    }
                    let (canonical, _) = book.canonical(side, &Q::zero());
                    let mut source = match canonical {
                        Side::Buy => book.authority.asks.iter(),
                        Side::Sell => book.authority.bids.iter(),
                    };
                    for offer in levels.iter().filter(|o| o.side == side) {
                        let v = source.next().ok_or("extra physical level")?;
                        let (_, px) = book.canonical(side, &offer.price);
                        let index = usize::try_from(
                            offer
                                .resource_id
                                .checked_sub(1)
                                .ok_or("bad resource ordinal")?,
                        )
                        .map_err(|_| "resource index overflow")?;
                        let binding = inventory
                            .resource_bindings
                            .get(index)
                            .ok_or("missing resource binding")?;
                        let resource = inventory
                            .resources
                            .get(index)
                            .ok_or("missing resource capacity")?;
                        if px != v.price
                            || v.qty != offer.capacity
                            || resource.capacity != v.qty
                            || resource.id != offer.resource_id
                            || binding.id != resource.id
                            || binding.observation != evidence
                            || binding.key.origin != origin
                            || binding.key.canonical_listing != book.authority.listing
                            || binding.key.canonical_price != px
                            || binding.key.canonical_side != canonical
                        {
                            return Err("foreign physical liquidity".into());
                        }
                    }
                    if source.next().is_some() {
                        return Err("missing physical level".into());
                    }
                }
                let mut i = 0;
                let mut sum = Q::zero();
                while i < levels.len() {
                    if i > 0 && levels[i - 1].side != levels[i].side {
                        sum = Q::zero();
                    }
                    let mut j = i;
                    while j < levels.len()
                        && levels[j].side == levels[i].side
                        && levels[j].limit == levels[i].limit
                    {
                        sum = sum.add(&levels[j].capacity);
                        j += 1;
                    }
                    for level in &mut levels[i..j] {
                        level.cumulative = sum.clone();
                    }
                    i = j;
                }
            }
            member.terms.insert(origin.to_owned(), terms);
        }
        Ok(Self {
            view,
            inventory,
            publications: Publications::new(view),
            members,
        })
    }
    /// Missing routes never erase a public declaration. A caller can ask
    /// for its authority or the term error even before liquidity arrives.
    pub fn offers(&self, claim: &Key) -> &[Offer] {
        match self.members.get(claim) {
            Some(m) => &m.offers,
            None => &[],
        }
    }
    /// Each origin has its own signed grid. Resolve failures at that
    /// origin without discarding executable siblings.
    pub(crate) fn registrations<'b>(
        &'b self,
        claim: &'b Key,
        registration: Registration,
    ) -> impl Iterator<Item = (&'b str, BookOrders)> + 'b {
        self.members.get(claim).into_iter().flat_map(|m| &m.grids).map(move |(origin, grid)| {
            let candidates = || {
                let at = self.view.current_utc().ok_or("missing public clock")?;
                let book = self.view.execution_book(origin, &agreement(claim), &at)
                    .ok_or("retired quote authority")?;
                let mut orders = Vec::new();
                for side in [Side::Buy, Side::Sell] {
                    for (limit, lots) in grid.limits(&book, side, registration)? {
                        orders.push((Request {
                            listing: claim.clone(),
                            origin: origin.clone(),
                            side,
                            quantity: grid.lot.to_q().mul(&lots.last),
                            limit,
                        }, book.authority.cut));
                    }
                }
                Ok(orders)
            };
            (origin.as_str(), candidates())
        })
    }

    pub fn terms(&self, origin: &str, claim: &Key) -> Result<&ResolvedVenueTerms, String> {
        self.members
            .get(claim)
            .and_then(|m| m.terms.get(origin))
            .ok_or("no authoritative response book")?
            .as_ref()
            .map_err(Clone::clone)
    }
    pub fn authority(&self, claim: &Key) -> Result<&[SourceVersion], String> {
        self.members
            .get(claim)
            .ok_or("unregistered native claim")?
            .authority
            .get_or_init(|| {
                let l = self
                    .view
                    .listing(&agreement(claim))
                    .ok_or("unknown agreement")?;
                evidence(self.view, &l)
            })
            .as_deref()
            .map_err(Clone::clone)
    }
    /// Before publication, distinct joint native outcomes under the
    /// governing program. Never an observation or execution authority.
    pub fn ordinary(
        &self,
        claims: &[Key],
    ) -> Result<Option<crate::economic::valuation::Ordinary>, String> {
        self.publications.ordinary(claims)
    }
    /// Condition the whole native image once. A fixing is not a set of
    /// independent labels, even if it has several claim-specific uses.
    pub fn joint(
        &self,
        claims: &[Key],
    ) -> Result<Option<crate::economic::valuation::Joint>, String> {
        self.publications.joint(claims)
    }
    pub fn publication(&self, claims: &[Key]) -> Result<Option<Trigger>, String> {
        let Some(image) = self.publications.project(claims)? else {
            return Ok(None);
        };
        let mut laws = Vec::new();
        for key in claims {
            let listing = self
                .view
                .listing(&agreement(key))
                .ok_or("missing declared claim")?;
            laws.push(crate::economic::shadow::settlement(self.view, &listing)?);
        }
        let support = crate::economic::fixing::Support::new(&laws)?;
        Trigger::from(image)
            .checked(self.view, |row| support.accepts(row, false))
            .map(Some)
    }
    /// Full displayed quantity at the given limit, not a fill probability.
    pub fn bind(&self, requests: &[Request]) -> Result<Roster, String> {
        self.roster(requests, LimitMode::IOC)
    }
    /// Allows a remainder without pricing it as displayed; funds every unit.
    pub fn bind_resting(&self, requests: &[Request]) -> Result<Roster, String> {
        self.roster(requests, LimitMode::GTC)
    }
    pub(crate) fn roster(&self, requests: &[Request], mode: LimitMode) -> Result<Roster, String> {
        if requests.is_empty() {
            return Err("empty public roster".into());
        }
        let at = self.view.current_utc().ok_or("no current clock")?;
        let mut books = Vec::new();
        let mut evidence = BTreeSet::new();
        let mut claims = Vec::new();
        let mut targets = BTreeMap::new();
        let mut amounts = BTreeMap::<Key, Vec<Q>>::new();
        let mut uses = Vec::new();
        let mut orders = Vec::new();
        for request in requests {
            let key = &request.listing;
            let origin = &request.origin;
            let terms = self.terms(origin, key)?;
            let ids = crate::economic::funding_terms(terms, mode)?;
            let id = agreement(key);
            let book = self
                .view
                .execution_book(origin, &id, &at)
                .ok_or("retired offer")?;
            let listing = self.view.listing(&id).ok_or("missing native listing")?;
            let asset = scoped_key(quote_asset(&listing).ok_or("missing native unit")?.id());
            let (side, price) = book.canonical(request.side, &request.limit);
            let buy = side == Side::Buy;
            let target = (origin, scoped_key(book.authority.listing.id()));
            if targets
                .insert((target.clone(), buy), price.clone())
                .is_some()
                || targets.get(&(target, !buy)).is_some_and(|q| {
                    if buy {
                        price.compare(q) != Cmp::Less
                    } else {
                        price.compare(q) != Cmp::Greater
                    }
                })
            {
                return Err("split or self-crossing native order".into());
            }
            let cap = if terms.cash_claim() {
                order_debit(terms, request.side, &request.quantity, &request.limit, mode)?
            } else {
                let d = crate::economic::shadow::delivery(self.view, &listing)?
                    .filter(|d| d.origin == *origin && ids.contains(&d.term_id))
                    .ok_or("foreign public exchange")?;
                let spec = crate::economic::order_spec(terms, request.side, &request.quantity, &request.limit);
                // Public evidence cannot promise account-specific fee netting.
                let partition = crate::economic::delivery_partition(terms, &d.exchange, &spec, mode)?;
                if partition.reserve.base.is_positive() {
                    amounts.entry(scoped_key(d.exchange.base.id())).or_default().push(partition.reserve.base);
                }
                evidence.extend(d.records);
                partition.reserve.quote
            };
            amounts.entry(asset.clone()).or_default().push(cap.clone());
            let mut left = request.quantity.clone();
            for level in self
                .offers(key)
                .iter()
                .filter(|l| &l.origin == origin && l.side == request.side)
            {
                let crosses = match request.side {
                    Side::Buy => request.limit.compare(&level.price) != Cmp::Less,
                    Side::Sell => request.limit.compare(&level.price) != Cmp::Greater,
                };
                if !crosses || left.is_zero() {
                    break;
                }
                let take = left.min(&level.capacity);
                if take.is_positive() {
                    if mode.post_only {
                        return Err("post-only limit crosses authoritative depth".into());
                    }
                    if level.book_seq != book.authority.cut {
                        return Err("retired execution level".into());
                    }
                    uses.push(RouteUse {
                        route_id: level.route_id,
                        quantity: take.clone(),
                    });
                    left = left.sub(&take);
                }
            }
            if mode.immediate() && !left.is_zero() {
                return Err("not enough displayed size through limit".into());
            }
            if terms.cash_claim() {
                for src in self.authority(key)? {
                    evidence.insert(src.seq);
                }
            }
            for record in listing.records.iter().chain(&book.authority.records) {
                evidence.insert(seq(record)?);
            }
            if let Some(m) = &book.mirror {
                let canonical = self
                    .view
                    .listing(&m.canonical_listing)
                    .ok_or("missing authoritative claim")?;
                for r in m.records.iter().chain(&canonical.records) {
                    evidence.insert(seq(r)?);
                }
            }
            for term in &ids {
                for r in self.view.venue_term_records(origin, term) {
                    evidence.insert(seq(r)?);
                }
            }
            books.push(book.authority.cut);
            claims.push(key.clone());
            orders.push(json!({"origin":origin,"listing":key,"asset":asset,"buy":request.side==Side::Buy,"limit":qs(&request.limit),"quantity":qs(&request.quantity),"gross_debit":qs(&cap),"undisplayed":qs(&left),"book":book.authority.cut}));
        }
        super::super::checked(view::liquidity::check_inventory_uses(
            &self.inventory.resources,
            &self.inventory.routes,
            &[],
            &uses,
        ))?;
        let debits = amounts
            .into_iter()
            .map(|(asset, values)| (asset, exact::conservation::sum_postings(&values)))
            .collect::<BTreeMap<_, _>>();
        let mut receipt = json!({"cut":self.view.cut_u64(),"orders":orders,"gross_by_asset":debits.iter().map(|(k,v)|json!([k,qs(v)])).collect::<Vec<_>>()});
        let publication = match self.publication(&claims) {
            Ok(img) => img,
            Err(e) => {
                receipt["publication_refusal"] = json!(e);
                None
            }
        };
        if let Some(t) = &publication {
            evidence.extend(t.sources.iter().map(|s| s.seq));
        }
        if evidence.last().is_some_and(|s| *s >= self.view.cut_u64()) {
            return Err("future public receipt".into());
        }
        Ok(Roster {
            books,
            evidence: evidence.into_iter().collect(),
            debits,
            publication,
            receipt,
        })
    }
}
