//! Index the registered quantity lattice by the physical book and the
//! receipt it cites. Each limit still names its original ordinal in the
//! sealed manifest. An account fee, a replacement book or a venue term
//! change applies to the whole affected column at the decision cut.
use crate::economic::interval::{Grid, Registration};
use exact::schema::Side;
use exact::{
    name::Agreement,
    num::Q,
};
use intake::forecast::{number, NativeDomain, PublicDelivery, PublicMenu};
use proposer::q_to_ratio_string as ratio;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use view::liquidity::BookObservation;
use view::{scoped_key, View};

#[path = "economic_conversion.rs"]
mod conversion;

#[derive(Clone)]
pub(in crate::economic) struct Ticket {
    pub lot: Q,
    pub lots: exact::funding::LotRange,
}

pub(in crate::economic) struct Column<'a> {
    pub claim: usize,
    pub origin: &'a str,
    pub book: u64,
    pub group: usize,
    mirrored: bool,
    grid: Option<Grid>,
    pub delivery: Option<&'a PublicDelivery>,
}

impl Grid {
    fn ticket(&self, limit: &Q, size: &Q, mode: super::LimitMode) -> Result<Ticket, String> {
        self.conditions.limit_mode(mode.post_only, mode.immediate())?;
        let lots = self.conditions.lots(&self.lot, limit, size)?;
        if !lots.contains(&lots.last) || lots.last.mul(&self.lot.to_q()) != *size {
            return Err("issued size outside permitted lot interval".into());
        }
        Ok(Ticket {
            lot: self.lot.to_q(),
            lots,
        })
    }
}

pub(in crate::economic) struct Ladders<'a> {
    pub members: Vec<Agreement>,
    pub columns: Vec<Column<'a>>,
    pub slots: Vec<usize>,
    registration: Registration,
}

impl<'a> Ladders<'a> {
    pub fn bind(
        view: &View,
        domain: &NativeDomain,
        menu: &'a PublicMenu,
        registration: Registration,
    ) -> Result<Self, String> {
        let sweep = registration.sweep;
        let members = menu.members(domain).collect::<Vec<_>>();
        let at = view.current_utc().ok_or("missing portfolio time")?;
        let mut ids = BTreeMap::new();
        let mut books = Vec::new();
        let mut columns = Vec::<Column>::new();
        let mut slots = Vec::with_capacity(menu.orders.len());
        let claims = domain.claims().count();
        for (index, order) in menu.orders.iter().enumerate() {
            if menu.alternatives.get(index).is_none_or(|v| v != &[index]) {
                return Err("original ticket lacks singleton witness".into());
            }
            let key = (order.claim, order.origin.as_str());
            let slot = match ids.entry(key) {
                std::collections::btree_map::Entry::Occupied(e) => *e.get(),
                std::collections::btree_map::Entry::Vacant(e) => {
                    let claim = members.get(order.claim).ok_or("unknown portfolio column")?;
                    let native = view
                        .execution_book(&order.origin, claim, &at)
                        .ok_or("issued portfolio book missing at original cut")?;
                    let delivery = order
                        .claim
                        .checked_sub(claims)
                        .and_then(|i| menu.deliveries.get(i));
                    let grid = if let Some(d) = delivery {
                        let listing = view
                            .listing(claim)
                            .ok_or("missing issued delivery listing")?;
                        let source = crate::economic::shadow::delivery(view, &listing)?
                            .ok_or("no delivery authority at issue")?;
                        if d.origin != order.origin || &source.public(&scoped_key(claim.id())) != d
                        {
                            return Err("delivery disagrees with original source terms".into());
                        }
                        sweep.then_some(Grid {
                            lot: source.lot,
                            tick: source.tick,
                            sell: source.admits_sell,
                            conditions: view::terms::OrderConditions::read(
                                &listing,
                                &source.exchange.units,
                            )?,
                        })
                    } else if sweep {
                        let listing = view
                            .listing(claim)
                            .ok_or("missing issued lot declaration")?;
                        let terms =
                            crate::decide::venue_terms_at(view, &order.origin, "", &listing, &at)?;
                        Some(Grid {
                            lot: terms.least_fill,
                            tick: terms.price_tick,
                            sell: terms.admits_sell,
                            conditions: terms.conditions,
                        })
                    } else {
                        None
                    };
                    books.push((
                        order.origin.clone(),
                        scoped_key(native.authority.listing.id()),
                        delivery.and_then(|d| d.book.clone()),
                    ));
                    let n = columns.len();
                    columns.push(Column {
                        claim: order.claim,
                        origin: &order.origin,
                        group: 0,
                        mirrored: native.mirror.is_some(),
                        book: native.authority.cut,
                        grid,
                        delivery,
                    });
                    *e.insert(n)
                }
            };
            if columns[slot].book != order.book_seq {
                return Err("issued ticket differs from its own evidence".into());
            }
            slots.push(slot);
        }
        for (column, group) in columns
            .iter_mut()
            .zip(crate::economic::shadow::book_groups(&books))
        {
            column.group = group;
        }
        Ok(Self {
            members,
            columns,
            slots,
            registration,
        })
    }

    pub fn choice(&self, index: usize, buy: bool) -> Result<usize, String> {
        let col = &self.columns[self.slots[index]];
        crate::economic::shadow::book_choice(
            col.group, self.registration.passive(), buy, col.mirrored,
        )
    }

    pub fn quantities(
        &self,
        index: usize,
        order: &intake::forecast::PublicOrder,
    ) -> Result<Ticket, String> {
        let maximum = number(&order.quantity)?;
        let col = &self.columns[self.slots[index]];
        if !maximum.is_positive() {
            return Err("empty quantity range".into());
        }
        match &col.grid {
            Some(grid) => grid.ticket(&number(&order.limit)?, &maximum, self.registration.mode),
            None => Ok(Ticket {
                lot: maximum,
                lots: exact::funding::LotRange {
                    first: Q::one(),
                    last: Q::one(),
                },
            }),
        }
    }
}

pub(crate) fn physical_retirement(
    original: &View,
    current: &View,
    claim: &Agreement,
    origin: &str,
    cut: u64,
) -> Result<Option<&'static str>, String> {
    let then = original.current_utc().ok_or("no issue clock")?;
    let now = current.current_utc().ok_or("no current market clock")?;
    let prior = original
        .execution_book(origin, claim, &then)
        .ok_or("missing original book")?;
    if prior.authority.cut != cut {
        return Err("foreign issuance receipt".into());
    }
    let Some(book) = current.execution_book(origin, claim, &now) else {
        return Ok(Some("book retired"));
    };
    if book.authority.cut != cut {
        return Ok(Some("book replaced"));
    }
    if BookObservation::of(book.authority) != BookObservation::of(prior.authority)
        || book.mirror != prior.mirror
        || book.authority.records != prior.authority.records
        || book.authority.bids.iter().ne(prior.authority.bids.iter())
        || book.authority.asks.iter().ne(prior.authority.asks.iter())
    {
        return Ok(Some("physical authority changed"));
    }
    Ok(None)
}

pub(in crate::economic) fn retirement(
    original: &View,
    current: &View,
    claim: &Agreement,
    origin: &str,
    cut: u64,
    delivery: Option<&PublicDelivery>,
) -> Result<Option<&'static str>, String> {
    if let Some(reason) = physical_retirement(original, current, claim, origin, cut)? {
        return Ok(Some(reason));
    }
    if let Some(declared) = delivery {
        let listing = current.listing(claim).ok_or("retired delivery")?;
        match crate::economic::shadow::delivery(current, &listing) {
            Ok(Some(d)) if &d.public(&scoped_key(claim.id())) == declared => {}
            _ => return Ok(Some("delivery authority, asset or grid changed")),
        }
    }
    Ok(None)
}

struct Level {
    price: Q,
    index: usize,
}

#[derive(Default)]
struct Range {
    sequences: Vec<usize>,
}

struct Ladder {
    levels: Vec<Limit>,
    first: usize,
    minimum: Q,
    count: Q,
}

struct Limit {
    index: usize,
    price: Q,
    lots: exact::funding::LotRange,
}

/// Reconstruct the issue from its physical book, limit mode and size rule.
/// Every registered level must agree in both directions.
impl Range {
    fn verify(
        &self,
        menu: &PublicMenu,
        grid: &Grid,
        book: &view::liquidity::ExecutionBook<'_>,
        buy: bool,
        registration: Registration,
    ) -> Result<Option<Ladder>, String> {
        let side = if buy { Side::Buy } else { Side::Sell };
        let limits = grid.limits(book, side, registration)?;
        let mut points = self
            .sequences
            .iter()
            .map(|&index| {
                Ok(Level {
                    price: number(&menu.orders[index].limit)?,
                    index,
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        points.sort_by(|a, b| {
            let cmp = proposer::qmath::q_cmp(&a.price, &b.price);
            if buy != registration.passive() {
                cmp
            } else {
                cmp.reverse()
            }
        });
        let mut registered = points.iter();
        let mut ladder: Option<Ladder> = None;
        for (limit, lots) in limits {
            let level = registered.next().ok_or("omitted executable sweep limit")?;
            if level.price != limit {
                return Err("registered limits differ from executable sweep".into());
            }
            let size = number(&menu.orders[level.index].quantity)?;
            if size != lots.last.mul(&grid.lot.to_q()) {
                return Err("registered size differs from reachable maximum".into());
            }
            let summary = ladder.get_or_insert_with(|| Ladder {
                levels: Vec::with_capacity(points.len()),
                first: level.index,
                minimum: lots.first.mul(&grid.lot.to_q()),
                count: Q::zero(),
            });
            summary.count = summary.count.add(&lots.count());
            summary.levels.push(Limit {
                index: level.index,
                price: limit,
                lots,
            });
        }
        if registered.next().is_some() {
            return Err("extra or duplicate sweep limit".into());
        }
        Ok(ladder)
    }
}

impl Ladders<'_> {
    /// The all-unresolved joint law is a counterexample for the entire
    /// family, including registered maxima. Evaluate its cover directly
    /// from the manifest. Each book contributes a skip and one choice at
    /// each positive size on each side. Group before multiplying.
    pub fn cover(
        &self,
        original: &View,
        current: &View,
        menu: &PublicMenu,
        opportunity: &Q,
        scenario: Option<&super::ChargeScenario>,
    ) -> Result<Value, String> {
        let mut counts = self
            .columns
            .iter()
            .map(|_| [Range::default(), Range::default()])
            .collect::<Vec<_>>();
        let mut retired = Vec::new();
        for column in &self.columns {
            retired.push(retirement(
                original,
                current,
                &self.members[column.claim],
                column.origin,
                column.book,
                column.delivery,
            )?);
        }
        for (i, o) in menu.orders.iter().enumerate() {
            counts[self.slots[i]][usize::from(!o.buy)].sequences.push(i);
        }
        let mut declared = 0usize;
        let mut seen = BTreeSet::new();
        let mut composites = BTreeSet::new();
        for (index, seed) in menu.alternatives.iter().enumerate() {
            if seed.is_empty() || seed.windows(2).any(|p| p[0] >= p[1]) {
                return Err("invalid registered ticket set".into());
            }
            if index >= menu.orders.len() && (seed.len() == 1 || !composites.insert(seed)) {
                return Err("duplicate registered incumbent".into());
            }
            let mut live = true;
            seen.clear();
            for &i in seed {
                let slot = *self.slots.get(i).ok_or("unknown ticket in seed")?;
                if !seen.insert(self.choice(i, menu.orders[i].buy)?) {
                    return Err("seed double counts a canonical direction".into());
                }
                live &= retired[slot].is_none();
            }
            declared += usize::from(live);
        }
        let mut books = BTreeMap::new();
        let mut rows = Vec::new();
        let mut network = conversion::Network::default();
        let then = original.current_utc().ok_or("no issue clock")?;
        for (slot, column) in self.columns.iter().enumerate() {
            let claim = &self.members[column.claim];
            let book = original
                .execution_book(column.origin, claim, &then)
                .ok_or("retired original book")?;
            let grid = column.grid.as_ref().ok_or("missing sweep grid")?;
            let mut sides = Vec::new();
            for (side, range) in counts[slot].iter().enumerate() {
                let Some(range) = range.verify(menu, grid, &book, side == 0, self.registration)? else {
                    continue;
                };
                let order = &menu.orders[range.first];
                let choice = self.choice(range.first, order.buy)?;
                let totals = books.entry(choice).or_insert_with(|| (Q::one(), Q::one()));
                totals.0 = totals.0.add(&range.count);
                if retired[slot].is_none() {
                    totals.1 = totals.1.add(&range.count);
                }
                let mut detail = json!({"buy":order.buy,"choice_group":choice,"tickets":range.levels.len(),
                    "quantity_choices":ratio(&range.count),"best_limit":order.limit,"at":range.first});
                if let (None, Some(d)) = (retired[slot], column.delivery) {
                    let exchange = crate::economic::surface::physical::Exchange::bind(
                        current,
                        claim,
                        d,
                        opportunity,
                        self.registration.mode,
                    )?;
                    detail["minimum_order"] = exchange.point(order, &range.minimum)?;
                    let maximum = number(&order.quantity)?;
                    network.add(column.group, order, &exchange.source, range.levels)?;
                    if maximum != range.minimum {
                        detail["through_best"] = exchange.point(order, &maximum)?;
                    }
                }
                sides.push(detail);
            }
            rows.push(
                json!({"claim":column.claim,"listing":scoped_key(claim.id()),
                "origin":column.origin,"book":column.book,"book_group":column.group,
                "lot":ratio(&grid.lot.to_q()), "tick":ratio(&grid.tick.to_q()),
                "retired":retired[slot],"sides":sides}),
            );
        }
        let mut issued = Q::one();
        let mut active = Q::one();
        for (all, current) in books.values() {
            issued = issued.mul(all);
            active = active.mul(current);
        }
        let original_count = issued.sub(&Q::one());
        let current_count = active.sub(&Q::one());
        let declared = Q::from_u64(declared.try_into().map_err(|_| "seed count exceeds u64")?);
        let additional = crate::economic::checked(exact::conservation::remaining_commitment(
            &current_count,
            &declared,
        ))?;
        Ok(
            json!({"ladders":rows,"sweep":true,
            "physical_books":self.columns.iter().map(|c| c.group).collect::<BTreeSet<_>>().len(),
            "conversion":network.surface(current, menu, opportunity, scenario)?,
            "rule":if self.registration.passive() {
                "One posted limit or skip per canonical side. Join same-side levels up to the registered lot count and venue maximum. Queue quantity supplies no fills."
            } else {
                "One admissible lot count at a registered limit or skip per physical book. Intersect venue size rules with cumulative contra depth."
            },
            "coverage":{"original":ratio(&original_count),"retired":ratio(&original_count.sub(&current_count)),
            "current":ratio(&current_count),"declared":ratio(&declared),"declared_bounded":ratio(&declared),
            "additional_visited":"0","additional_bounded":ratio(&additional),"additional_without_transfer":"0"}}),
        )
    }
}
