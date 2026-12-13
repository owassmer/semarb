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
    conditions: std::sync::Arc<view::terms::OrderConditions>,
    pub canonical: Key,
    pub resource_id: u64,
    pub route_id: u64,
}

impl Offer {
    /// The depth at the limit and the largest admissible order need not
    /// agree. One lot can be a valid partial fill of an inadmissible size.
    pub fn marketable_size(&self, lots: Option<u64>) -> Result<Option<Q>, &'static str> {
        self.conditions.limit_mode(false, true)?;
        let Q::Of { sign: exact::num::Sign::Pos, size } = &self.lot else {
            return Err("nonpositive lot");
        };
        let range = self.conditions.lots(size, &self.limit, &self.cumulative)?;
        let count = match lots {
            Some(n) => Q::from_u64(n),
            None => range.last.clone(),
        };
        Ok(range.contains(&count).then(|| self.lot.mul(&count)))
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
                    Ok(value) => std::sync::Arc::new(value),
                    Err(reason) => {
                        member.terms.insert(origin.to_owned(), Err(reason.to_owned()));
                        continue;
                    }
                };
                let at = view.current_utc().ok_or("missing public clock")?;
                let book = view
                    .execution_book(origin, id, &at)
                    .ok_or("retired quote authority")?;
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
                        conditions: conditions.clone(),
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
        self.roster(requests, false)
    }
    /// Allows a remainder without pricing it as displayed; funds every unit.
    pub fn bind_resting(&self, requests: &[Request]) -> Result<Roster, String> {
        self.roster(requests, true)
    }
    fn roster(&self, requests: &[Request], resting: bool) -> Result<Roster, String> {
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
            terms.conditions.limit_mode(false, !resting)?;
            terms.conditions.check_limit(&terms.least_fill, &request.limit, &request.quantity)?;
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
                order_debit(terms, request.side, &request.quantity, &request.limit)?
            } else {
                let d = crate::economic::shadow::delivery(self.view, &listing)?
                    .filter(|d| d.origin == *origin && terms.term_ids_used.contains(&d.term_id))
                    .ok_or("foreign public exchange")?;
                let spec = crate::economic::order_spec(terms, request.side, &request.quantity, &request.limit);
                // Public evidence cannot promise account-specific fee netting.
                let partition = crate::economic::delivery_partition(terms, &d.exchange, &spec, false)?;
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
            if !resting && !left.is_zero() {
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
            for term in &terms.term_ids_used {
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
