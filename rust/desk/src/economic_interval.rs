//! Public, conditional discovery on a single declared measurement. This is
//! not a hard relation across contracts: review can pay each sibling a
//! different value, including interior amounts. The public choices carry no
//! keeper inputs and do not become actions except via a recorded issue.
use super::{qs, quote_asset};
use exact::{
    amount::Rounding,
    funding::{binary_order_debit, OrderSpec},
    name::Agreement,
    num::{Mag, Q},
    opt::Opt,
    payout::{End, Interval},
    schema::{ParamValue, Side},
};
use intake::forecast::{close, SourceVersion};
use proposer::interval_cover::{self as cover, Leg, Problem, Strip};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use view::{liquidity::LiquidityInventory, scoped_key, Key, Listing, ResolvedVenueTerms, View};

#[path = "economic_binder.rs"]
mod binder;
pub use binder::{Binder, Offer, Request, Roster};

#[cfg(test)]
#[path = "execution/interval_controls.rs"]
pub(in crate::economic) mod controls;

#[derive(Clone)]
pub struct Order {
    pub listing: Key,
    pub origin: String,
    pub side: Side,
    pub limit: Q,
    pub quantity: Q,
    pub book_seq: u64,
    pub event: Key,
    pub family: Option<Key>,
    pub asset: Key,
    pub close_ns: u64,
    pub authority: Vec<SourceVersion>,
    pub full: Q,
    /// The interval paying the *native* claim, before long/short orientation.
    pub pays: Interval,
}

/// A conditional public graph image at this prefix. No revision, failure,
/// or discretionary settlement world is excluded from hard funding.
#[derive(Clone)]
pub struct Trigger {
    pub seq: u64,
    pub sha256: [u8; 32],
    pub ordinary: Vec<Vec<Q>>,
    pub sources: Vec<SourceVersion>,
}

#[derive(Clone)]
pub struct Proposal {
    pub publication: Option<Trigger>,
    pub legs: Vec<Order>,
    /// Each row is aligned to the native claims in legs. Repeated rows
    /// can describe different cells; a caller assigning probability must
    /// aggregate identical payouts, not double count a cell boundary.
    pub ordinary: Vec<Vec<Q>>,
    pub cells: Vec<Interval>,
    pub receipt: Value,
}

impl From<super::valuation::Publication> for Trigger {
    fn from(image: super::valuation::Publication) -> Self {
        Self {
            seq: image.seq,
            sha256: image.sha256,
            ordinary: image.ordinary,
            sources: image.sources,
        }
    }
}
impl Trigger {
    /// The semantic reader alone links a measurement to the ordered
    /// claims. Here we bind its original public bytes at this exact prefix
    /// and project only onto named native outcomes. No unseen revision,
    /// private account document or fabricated complement is admissible.
    fn bind(self, view: &View, proposal: &Proposal) -> Result<Self, String> {
        self.checked(view, |row| {
            row.len() == proposal.legs.len() && proposal.ordinary.contains(row)
        })
    }
    fn checked(mut self, view: &View, accepts: impl Fn(&Vec<Q>) -> bool) -> Result<Self, String> {
        if self.ordinary.is_empty()
            || self.seq >= view.cut_u64()
            || !self
                .sources
                .iter()
                .any(|s| s.seq == self.seq && s.sha256 == self.sha256)
        {
            return Err("no retained measurement at the proposed trigger".into());
        }
        for s in &self.sources {
            let id = exact::name::Source::of(exact::name::Scoped::of(&s.registry, &s.code));
            let served = view.source_lineage(&id).is_some_and(|l| {
                !l.has_conflict()
                    && l.revisions.iter().any(|r| {
                        r.observed_cut == s.seq
                            && r.version.digest.bytes() == s.sha256
                            && r.has_body()
                    })
            });
            if s.seq >= view.cut_u64()
                || (!served && !view.has_inline_source_receipt(&id, &s.sha256, s.seq))
            {
                return Err("trigger source outside retained public evidence".into());
            }
        }
        let mut unique = Vec::new();
        for row in self.ordinary {
            if !accepts(&row) {
                return Err("graph and native measurement cells disagree".into());
            }
            if !unique.contains(&row) {
                unique.push(row);
            }
        }
        self.ordinary = unique;
        Ok(self)
    }
}

fn published(
    view: &View,
    publications: &super::valuation::Publications<'_>,
    p: &Proposal,
) -> Result<Option<Trigger>, String> {
    let claims = p.legs.iter().map(|o| o.listing.clone()).collect::<Vec<_>>();
    let Some(image) = publications.project(&claims)? else {
        return Ok(None);
    };
    Trigger::from(image).bind(view, p).map(Some)
}

pub fn discover(view: &View) -> Result<Vec<Proposal>, String> {
    Ok(scan(view)?.proposals)
}

pub struct Scan {
    pub proposals: Vec<Proposal>,
    pub reports: Vec<Value>,
}

fn field<'a>(l: &'a Listing, k: &[u8]) -> Result<Option<&'a ParamValue>, String> {
    let mut vals = l
        .params
        .iter()
        .filter(|p| p.quantity.id().code() == k)
        .map(|p| &p.value);
    let first = vals.next();
    if vals.any(|p| Some(p) != first) {
        return Err(format!("conflicting public {}", String::from_utf8_lossy(k)));
    }
    Ok(first)
}
fn label<'a>(l: &'a Listing, k: &[u8]) -> Result<Option<&'a [u8]>, String> {
    match field(l, k)? {
        None => Ok(None),
        Some(ParamValue::Quantity { quantity }) => Ok(Some(quantity.id().code())),
        Some(_) => Err("non-symbolic public label".into()),
    }
}
fn strike(l: &Listing, k: &[u8]) -> Result<Q, String> {
    match field(l, k)? {
        Some(ParamValue::Scalar { value }) => Ok(value.clone()),
        _ => Err("non-numeric strike".into()),
    }
}
fn invert(end: &End) -> End {
    match end {
        End::Open { value } => End::Closed {
            value: value.clone(),
        },
        End::Closed { value } => End::Open {
            value: value.clone(),
        },
        End::Unbounded => End::Unbounded,
    }
}
fn opposite(p: &Interval) -> Vec<Interval> {
    let mut out = Vec::new();
    if !matches!(p.low, End::Unbounded) {
        out.push(Interval {
            low: End::Unbounded,
            high: invert(&p.low),
        });
    }
    if !matches!(p.high, End::Unbounded) {
        out.push(Interval {
            low: invert(&p.high),
            high: End::Unbounded,
        });
    }
    out
}
fn native_interval(l: &Listing) -> Result<Interval, String> {
    let up = |value: Q, closed: bool| Interval {
        low: if closed {
            End::Closed { value }
        } else {
            End::Open { value }
        },
        high: End::Unbounded,
    };
    let down = |value: Q, closed: bool| Interval {
        low: End::Unbounded,
        high: if closed {
            End::Closed { value }
        } else {
            End::Open { value }
        },
    };
    let yes = match label(l, b"strike type")? {
        Some(b"greater") => up(strike(l, b"floor strike")?, false),
        Some(b"greater_or_equal") => up(strike(l, b"floor strike")?, true),
        Some(b"less") => down(strike(l, b"cap strike")?, false),
        Some(b"less_or_equal") => down(strike(l, b"cap strike")?, true),
        Some(b"between") => Interval {
            low: End::Closed {
                value: strike(l, b"floor strike")?,
            },
            high: End::Closed {
                value: strike(l, b"cap strike")?,
            },
        },
        _ => return Err("no ordered strike predicate".into()),
    };
    match label(l, b"side")? {
        None | Some(b"YES") => Ok(yes),
        Some(b"NO") => match opposite(&yes).as_slice() {
            [no] => Ok(no.clone()),
            _ => Err("native inverse needs disjoint strips".into()),
        },
        _ => Err("unknown native payout orientation".into()),
    }
}
pub(crate) fn evidence(view: &View, l: &Listing) -> Result<Vec<SourceVersion>, String> {
    let mut versions = Vec::new();
    for param in &l.params {
        let v = match &param.value {
            ParamValue::Inline { source, text } => {
                let sha256 = tape::blob::sha256_bytes(text.bytes());
                let seq = l
                    .records
                    .iter()
                    .find_map(|m| match m {
                        Mag::Small { value }
                            if view.has_inline_source_receipt(source, &sha256, *value) =>
                        {
                            Some(*value)
                        }
                        Mag::Small { .. } | Mag::Wide { .. } => None,
                    })
                    .ok_or("inline authority lacks receipt")?;
                let (registry, code) = scoped_key(source.id());
                SourceVersion {
                    registry,
                    code,
                    seq,
                    sha256,
                }
            }
            ParamValue::Source { source } => {
                let Some(rev) = view
                    .source_lineage(source)
                    .and_then(|line| line.active())
                    .filter(|r| r.has_body())
                else {
                    continue;
                };
                let (registry, code) = scoped_key(source.id());
                SourceVersion {
                    registry,
                    code,
                    seq: rev.observed_cut,
                    sha256: rev
                        .version
                        .digest
                        .bytes()
                        .try_into()
                        .map_err(|_| "source digest")?,
                }
            }
            ParamValue::Scalar { .. }
            | ParamValue::Instant { .. }
            | ParamValue::Asset { .. }
            | ParamValue::Quantity { .. }
            | ParamValue::Flag { .. }
            | ParamValue::Legs { .. }
            | ParamValue::Agreement { .. } => continue,
        };
        if !versions.contains(&v) {
            versions.push(v);
        }
    }
    if versions.is_empty() {
        return Err("no recorded public authority".into());
    }
    Ok(versions)
}

struct Route {
    order: Order,
    terms: ResolvedVenueTerms,
    id: u64,
    canonical: Key,
    audit: std::sync::Arc<Value>,
}
fn debit(terms: &ResolvedVenueTerms, leg: &Order) -> Result<Q, String> {
    order_debit(terms, leg.side, &leg.quantity, &leg.limit)
}
fn order_debit(
    terms: &ResolvedVenueTerms,
    side: Side,
    quantity: &Q,
    limit: &Q,
) -> Result<Q, String> {
    if !quantity.is_positive()
        || (side == Side::Sell && !terms.admits_sell)
        || Rounding::Down.apply(&terms.price_tick, limit) != *limit
    {
        return Err("unsupported side or off-grid public limit".into());
    }
    let spec = OrderSpec {
        quantity: quantity.clone(),
        limit: limit.clone(),
        side,
        least_fill: terms.least_fill.clone(),
        price_tick: terms.price_tick.clone(),
    };
    let schedules = std::iter::once(terms.taker_fee.clone())
        .chain(terms.maker_fee.clone())
        .collect::<Vec<_>>();
    match binary_order_debit(&spec, &terms.full_payout, &schedules, &terms.balance_grid) {
        Opt::Some { value } => Ok(value),
        Opt::None => Err("native order partition is not funded".into()),
    }
}

fn public_terms(view: &View, origin: &str, l: &Listing) -> Result<ResolvedVenueTerms, String> {
    let at = view.current_utc().ok_or("no public clock")?;
    let close_ns = close(view, &l.agreement)?;
    if view.last_stamp().is_none_or(|s| s.wall_ns >= close_ns) {
        return Err("retired offer".into());
    }
    if matches!(
        field(l, b"publication restricted")?,
        Some(ParamValue::Flag { value: true })
    ) || matches!(
        field(l, b"publication ready")?,
        Some(ParamValue::Flag { value: false })
    ) {
        return Err("publisher restriction".into());
    }
    // Empty account forces refusal of an account-tier rate, never a private
    // feature or a zero fee. Actual custody resolves terms per account.
    let terms = crate::decide::venue_terms_at(view, origin, "", l, &at)?;
    if !terms.is_binary || terms.short_unbounded {
        return Err("unbounded or nonbinary grade".into());
    }
    Ok(terms)
}

fn routes(binder: &Binder<'_>, origin: &str, id: &Agreement) -> Result<Vec<Route>, String> {
    let view = binder.view;
    let l = view.listing(id).ok_or("missing public listing")?;
    let close_ns = close(view, id)?;
    let Some(ParamValue::Agreement { agreement }) = field(&l, b"event")? else {
        return Err("missing price coordinate".into());
    };
    let event = scoped_key(agreement.id());
    let family = match (field(&l, b"series")?, field(&l, b"product_conid")?) {
        (Some(ParamValue::Agreement { agreement }), _) => Some(scoped_key(agreement.id())),
        (_, Some(ParamValue::Scalar { value })) => {
            Some((b"product_conid".to_vec(), qs(value).into_bytes()))
        }
        _ => label(&l, b"symbol")?.map(|s| (b"symbol".to_vec(), s.to_vec())),
    };
    let pays = native_interval(&l)?;
    let asset = scoped_key(quote_asset(&l).ok_or("missing currency")?.id());
    let key = scoped_key(id.id());
    let authority = binder.authority(&key)?;
    let terms = binder.terms(origin, &key)?;
    let mut out = Vec::new();
    let audit = std::sync::Arc::new(reading::governing::question::audit(&l, &pays));
    for route in binder.offers(&key).iter().filter(|r| r.origin == origin) {
        let side = route.side;
        let limit = route.limit.clone();
        let order = Order {
            listing: scoped_key(id.id()),
            origin: origin.to_owned(),
            side,
            limit,
            quantity: route.lot.clone(),
            book_seq: route.book_seq,
            event: event.clone(),
            family: family.clone(),
            asset: asset.clone(),
            close_ns,
            authority: authority.to_vec(),
            full: terms.full_payout.clone(),
            pays: pays.clone(),
        };
        out.push(Route {
            order,
            terms: terms.clone(),
            id: route.route_id,
            canonical: route.canonical.clone(),
            audit: audit.clone(),
        });
    }
    Ok(out)
}

fn empty() -> Problem {
    Problem {
        domain: vec![Interval {
            low: End::Unbounded,
            high: End::Unbounded,
        }],
        legs: Vec::new(),
        resources: Vec::new(),
        routes: Vec::new(),
        reserved: Vec::new(),
        limits: Vec::new(),
        exceptions: Vec::new(),
    }
}
fn gross(o: &Order) -> Vec<Strip> {
    let intervals = if o.side == Side::Buy {
        vec![o.pays.clone()]
    } else {
        opposite(&o.pays)
    };
    intervals
        .into_iter()
        .map(|interval| Strip {
            interval,
            payout: o.full.clone(),
        })
        .collect()
}
fn program(legs: Vec<Order>, debits: Vec<Q>, source: &str) -> Result<Proposal, String> {
    let mut grades = empty();
    for (i, leg) in legs.iter().enumerate() {
        let id = u64::try_from(i).map_err(|_| "order index")?;
        grades.legs.push(Leg {
            id,
            route_id: id,
            cash: Q::zero(),
            strips: vec![Strip {
                interval: leg.pays.clone(),
                payout: leg.full.clone(),
            }],
        });
    }
    let (cells, ordinary): (Vec<_>, Vec<Vec<Q>>) = cover::payout_rows(&grades)
        .map_err(|e| e.to_string())?
        .into_iter()
        .unzip();
    let receipt = json!({"producer":source,"scope":"ordinary grades conditional on a shared fixing; independent review, late and singleton losses remain funded", "orders":legs.iter().zip(&debits).map(|(o,d)|json!({"origin":o.origin,"listing":o.listing,"buy":o.side==Side::Buy,"book":o.book_seq,"limit":qs(&o.limit),"quantity":qs(&o.quantity),"gross_debit":qs(d),"review_range":["0",qs(&o.full)]})).collect::<Vec<_>>(),"gross_draw":qs(&exact::conservation::sum_postings(&debits)),"native_grades":ordinary.iter().map(|row|row.iter().map(qs).collect::<Vec<_>>()).collect::<Vec<_>>()});
    Ok(Proposal {
        publication: None,
        legs,
        ordinary,
        cells,
        receipt,
    })
}

/// Turn selected physical level quantities into one native limit per side.
/// Re-sweep the book in price priority. Never infer marginal resources from
/// the LP after rounding or allow a self-cross on a shared clearing book.
fn submit(
    scan: &mut Scan,
    menu: &[Route],
    inventory: &LiquidityInventory,
    quantities: &BTreeMap<u64, Q>,
    source: &str,
) -> Result<(), String> {
    let mut sizes = BTreeMap::<(Key, bool), Q>::new();
    for route in menu {
        if let Some(q) = quantities.get(&route.id).filter(|q| q.is_positive()) {
            let quantity = sizes
                .entry((route.order.listing.clone(), route.order.side == Side::Buy))
                .or_insert_with(Q::zero);
            *quantity = quantity.add(q);
        }
    }
    if sizes.is_empty() {
        return Ok(());
    }
    let mut legs = Vec::new();
    let mut debits = Vec::new();
    let mut uses = Vec::new();
    let mut canonical = BTreeSet::new();
    for ((listing, buy), quantity) in sizes {
        let mut levels = menu
            .iter()
            .filter(|r| r.order.listing == listing && (r.order.side == Side::Buy) == buy)
            .collect::<Vec<_>>();
        levels.sort_by(|a, b| {
            if buy {
                proposer::qmath::q_cmp(&a.order.limit, &b.order.limit)
            } else {
                proposer::qmath::q_cmp(&b.order.limit, &a.order.limit)
            }
        });
        let best = *levels.first().ok_or("missing offer")?;
        if !canonical.insert(&best.canonical) {
            return Err("same physical book on two instructions".into());
        }
        let mut order = best.order.clone();
        if !quantity.is_positive()
            || Rounding::Down.apply(&best.terms.least_fill, &quantity) != quantity
        {
            return Err("off-grid group quantity".into());
        }
        order.quantity = quantity;
        let mut left = order.quantity.clone();
        for r in levels {
            let cap = inventory
                .route_capacity(r.id)
                .ok_or("unknown execution route")?;
            let take = left.min(&cap.capacity);
            if take.is_positive() {
                uses.push(exact::liquidity::RouteUse {
                    route_id: r.id,
                    quantity: take.clone(),
                });
                order.limit = r.order.limit.clone();
                left = left.sub(&take);
            }
            if left.is_zero() {
                break;
            }
        }
        if !left.is_zero() {
            return Err("sweep exceeds depth".into());
        }
        debits.push(debit(&best.terms, &order)?);
        legs.push(order);
    }
    super::checked(view::liquidity::check_inventory_uses(
        &inventory.resources,
        &inventory.routes,
        &[],
        &uses,
    ))?;
    let mut candidate = program(legs, debits, source)?;
    for (index, leg) in candidate.legs.iter().enumerate() {
        let route = menu
            .iter()
            .find(|r| r.order.listing == leg.listing)
            .ok_or("missing reading")?;
        candidate.receipt["orders"][index]["question"] = (*route.audit).clone();
    }
    scan.proposals.push(candidate);
    Ok(())
}

fn analyze(
    scan: &mut Scan,
    menu: &[Route],
    inventory: &LiquidityInventory,
) -> Result<Value, String> {
    let mut p = empty();
    let mut resources = BTreeSet::new();
    for r in menu {
        let unit = proposer::qmath::q_div(&debit(&r.terms, &r.order)?, &r.order.quantity)
            .map_err(|e| e.to_string())?;
        p.legs.push(Leg {
            id: r.id,
            route_id: r.id,
            cash: unit.neg(),
            strips: gross(&r.order),
        });
        let route = inventory
            .route_capacity(r.id)
            .ok_or("missing public route")?;
        p.routes.push(route.clone());
        if resources.insert(route.resource_id) {
            p.resources.push(
                inventory.resources
                    [usize::try_from(route.resource_id - 1).map_err(|_| "resource id")?]
                .clone(),
            );
        }
    }
    let lots = menu
        .iter()
        .map(|r| (r.id, r.terms.least_fill.to_q()))
        .collect();
    let result = cover::solve_grid(&p, &lots).map_err(|e| e.to_string())?;
    cover::verify_grid(&p, &lots, &result).map_err(|e| e.to_string())?;
    let mut rejected = Vec::new();
    if result.lower.is_positive() {
        if let Err(e) = submit(
            scan,
            menu,
            inventory,
            &result.quantities,
            "ordinary interval cover",
        ) {
            rejected.push(e);
        }
    }
    // An ordinary zero floor says nothing about the value of a particular
    // middle. Retain both overlaps and holes as joint risk candidates, even
    // when the maximin solution is to hold. The index of each level stays
    // local to this problem and cannot be presented as an order identifier.
    let mut distinct = BTreeMap::new();
    for r in menu {
        distinct
            .entry((&r.order.listing, r.order.side == Side::Buy))
            .or_insert(r);
    }
    let legs = distinct.into_values().collect::<Vec<_>>();
    for (i, a) in legs.iter().enumerate() {
        // A published change can reprice just one claim. Its paid quantum
        // competes on its own; it need not be paired with another strike.
        let single = BTreeMap::from([(a.id, a.order.quantity.clone())]);
        if let Err(e) = submit(scan, menu, inventory, &single, "native quantum") {
            rejected.push(e);
        }
        for b in &legs[i + 1..] {
            if a.canonical == b.canonical {
                continue;
            }
            let quantities = BTreeMap::from([
                (a.id, a.order.quantity.clone()),
                (b.id, b.order.quantity.clone()),
            ]);
            if let Err(e) = submit(scan, menu, inventory, &quantities, "ordered siblings") {
                rejected.push(e);
            }
        }
    }
    Ok(
        json!({"event":menu[0].order.event,"origin":menu[0].order.origin,"levels":menu.len(),"physical_resources":resources.len(),"screen":"ordinary only; linear per-lot partition debit, no assertion of execution or common settlement","grid":[qs(&result.lower),qs(&result.upper)],"rejected":rejected}),
    )
}

/// Keep discovery independent of account state: no portfolio, private tier,
/// paid trial, reservation or operator limit can change this population.
pub fn scan(view: &View) -> Result<Scan, String> {
    let at = view.current_utc().ok_or("no current clock")?;
    let origins = view
        .books()
        .keys()
        .map(|k| k.0.clone())
        .collect::<BTreeSet<_>>();
    let mut quotes = Vec::new();
    for l in view.resolved_listings() {
        if super::listing_param(&l, b"strike type").is_none() {
            continue;
        }
        for o in &origins {
            if view.execution_book(o, &l.agreement, &at).is_some() {
                quotes.push((o.clone(), l.agreement.clone()));
            }
        }
    }
    let inventory = LiquidityInventory::for_quotes(view, &at, quotes);
    Binder::from_inventory(view, &inventory)?.scan()
}
impl Binder<'_> {
    pub fn scan(&self) -> Result<Scan, String> {
        let view = self.view;
        let inventory = self.inventory;
        let mut scan = Scan {
            proposals: vec![],
            reports: vec![],
        };
        let mut groups = BTreeMap::new();
        for (origin, id) in inventory.eligible_listings() {
            match routes(self, origin, id) {
                Ok(routes) => {
                    for r in routes {
                        groups
                            .entry((
                                origin,
                                r.order.event.clone(),
                                r.order.asset.clone(),
                                r.order.close_ns,
                            ))
                            .or_insert_with(Vec::new)
                            .push(r);
                    }
                }
                Err(e) => scan
                    .reports
                    .push(json!({"origin":origin,"listing":scoped_key(id.id()),"reason":e})),
            }
        }
        for ((origin, event, _, _), menu) in groups {
            let report = match analyze(&mut scan, &menu, inventory) {
                Ok(r) => r,
                Err(e) => json!({"origin":origin,"event":event,"reason":e}),
            };
            scan.reports.push(report);
        }
        // All overlapping rosters share a single read of the public reports
        // and one compilation per claim. The borrow ends with this exact cut.
        for proposal in &mut scan.proposals {
            match published(view, &self.publications, proposal) {
                Ok(Some(image)) => {
                    proposal.receipt["publication"] = json!({"seq":image.seq,"sha256":image.sha256,"sources":image.sources,"conditional_native_grades":image.ordinary.iter().map(|row|row.iter().map(qs).collect::<Vec<_>>()).collect::<Vec<_>>()});
                    proposal.publication = Some(image);
                }
                Ok(None) => {}
                Err(e) => proposal.receipt["publication_refusal"] = json!(e),
            }
        }
        Ok(scan)
    }
}
