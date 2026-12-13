//! Invert the current public action family before any model or paid trial
//! exists. The cash calculation is a read-only economic report. No private
//! coordinate enters the population, observation plan or forecast.
use super::interval::{Binder, Request};
use super::{checked, opt, order_debit, qs, quote_asset};
use exact::conservation::{claim_value, remaining_commitment, sum_postings};
use exact::funding::least_fills;
use exact::logarithm::LogInterval;
use exact::name::{Agreement, Asset};
use exact::num::Q;
use exact::schema::Side;
use intake::forecast::{number, NativeDomain, PublicMenu};
use proposer::growth::surface::{RankRequirement, Surface};
use proposer::qmath::q_cmp;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use view::liquidity::LiquidityInventory;
use view::{scoped_key, Key, ResolvedVenueTerms, View};

#[path = "economic_ladder.rs"]
pub(super) mod ladder;
pub(crate) use ladder::physical_retirement;
#[path = "economic_delivery.rs"]
pub(super) mod physical;

/// Exact cardinality and inverse boundaries for a registered sweep.
/// Every level and size is indexed by its original manifest ordinal.
pub fn sweep(
    original: &View,
    current: &View,
    domain: &NativeDomain,
    menu: &PublicMenu,
    displacement: &str,
) -> Result<Value, String> {
    let opportunity = number(displacement)?;
    if opportunity.is_negative() {
        return Err("negative displacement".into());
    }
    ladder::Ladders::bind(original, domain, menu, true)?.cover(
        original,
        current,
        menu,
        &opportunity,
    )
}

fn interval(x: &LogInterval) -> Value {
    json!([qs(&x.lower), qs(&x.upper)])
}

fn contrast(
    opening: &Q,
    debit: &Q,
    opportunity: &Q,
    credits: &[Q],
    seconds: &Q,
    grades: &Grades<'_>,
) -> Result<Value, String> {
    if !opening.sub(debit).is_positive() {
        return Ok(json!({"requires_opening_strictly_above":qs(debit),
            "shortfall":qs(&debit.sub(opening))}));
    }
    let surface =
        Surface::price(opening, debit, opportunity, credits).map_err(|e| e.to_string())?;
    let at_best = surface
        .rate(&vec![Q::one(); surface.steps.len()], seconds)
        .map_err(|e| e.to_string())?;
    let thresholds = surface.steps.iter().map(|step| {
        json!({"usable_credit_at_least":qs(&step.credit),"log_increment":interval(&step.increment),
            "sole_event_can_beat_hold":step.boundary.is_some(),
            "sole_event_joint_mass_strictly_above":step.boundary.as_ref().map(|(lo,hi)|[qs(lo),qs(hi)])})
    }).collect::<Vec<_>>();
    let mut result = json!({"opening":qs(opening),"unresolved_cash":qs(&opening.sub(debit)),
        "deficit_nats":interval(&surface.deficit),"credit_tails":thresholds,
        "best_grade_log_per_second":interval(&at_best)});
    result["settlement"] = grades.requirement(&surface, credits, seconds)?;
    Ok(result)
}

struct Grades<'a> {
    ordinary: &'a BTreeSet<usize>,
    contamination: Option<Q>,
}

impl Grades<'_> {
    fn requirement(&self, surface: &Surface, credits: &[Q], seconds: &Q) -> Result<Value, String> {
        let Some(min) = self
            .ordinary
            .iter()
            .map(|&i| &credits[i])
            .min_by(|a, b| q_cmp(a, b))
        else {
            return Ok(json!({"requires":"identified ordinary grades"}));
        };
        let mut rows = Vec::new();
        let mut premium = Q::zero();
        for step in &surface.steps {
            let grades = self
                .ordinary
                .iter()
                .copied()
                .filter(|&i| !credits[i].sub(&step.credit).is_negative())
                .collect::<Vec<_>>();
            if grades.is_empty() || step.credit.sub(min).is_negative() {
                continue;
            }
            let mut row = json!({"credit":qs(&step.credit),"ordinary_grades_at_least":grades,
                "best_case_contamination_strictly_below":step.boundary.as_ref().map(|(lo,hi)|
                    [qs(&Q::one().sub(hi)),qs(&Q::one().sub(lo))])});
            if let Some(eps) = &self.contamination {
                let floor = surface
                    .rank_requirement(min, &step.credit, eps, &Q::one())
                    .map_err(|e| e.to_string())?;
                row["at_certain_completion"] = match floor {
                    RankRequirement::BaseSuffices => json!({"ordinary_minimum_suffices":true}),
                    RankRequirement::NoHigherCredit => json!({"ordinary_minimum_suffices":false}),
                    RankRequirement::StrictlyAbove(x) => {
                        json!({"ordinary_mass_strictly_above":interval(&x),
                        "out_of_reach":!x.lower.sub(&Q::one()).is_negative()})
                    }
                };
                let eligible = Q::one().sub(eps);
                let tails = surface
                    .steps
                    .iter()
                    .map(|s| {
                        if step.credit.sub(&s.credit).is_negative() {
                            Q::zero()
                        } else {
                            eligible.clone()
                        }
                    })
                    .collect::<Vec<_>>();
                let gain = surface
                    .adverse_rate(&tails, &Q::one(), seconds)
                    .map_err(|e| e.to_string())?;
                row["all_ordinary_at_target_log_per_second"] = interval(&gain);
                premium = premium.max(&gain.upper);
            }
            rows.push(row);
        }
        Ok(
            json!({"ordinary_minimum":qs(min),"contamination":self.contamination.as_ref().map(qs),
            "perfect_rank_positive_rate_ceiling":self.contamination.as_ref().map(|_|qs(&premium)),
            "targets":rows,"credit_rule":"allocate adverse completion to the smallest credits first, charging one contamination budget across the basket"}),
        )
    }
}

fn spendable(view: &View, ledger: &view::AccountLedger) -> Result<Q, String> {
    let cash = ledger
        .attested_available
        .as_ref()
        .ok_or("missing available cash")?;
    let settled = ledger
        .attested_total_cash
        .as_ref()
        .ok_or("missing total cash")?;
    let held = super::sum(
        view.open_reserves()
            .values()
            .filter(|r| {
                r.origin == ledger.origin && r.account == ledger.account && r.asset == ledger.asset
            })
            .map(|r| r.worst_debit.clone()),
    );
    checked(remaining_commitment(&cash.min(settled), &held))
}

struct Basis {
    covered: Result<Q, String>,
    scenario: Option<Q>,
}

impl Basis {
    fn at(view: &View, asset: &Asset) -> Self {
        let covered = intake::admission::funding_basis(view, asset).and_then(|ledgers| {
            let amounts = ledgers
                .iter()
                .map(|l| spendable(view, l))
                .collect::<Result<Vec<_>, String>>()?;
            Ok(sum_postings(&amounts))
        });
        let scenario = view
            .word()
            .filter(|w| w.bound_asset == *asset)
            .map(|w| w.bound_loss.clone());
        Self { covered, scenario }
    }
    fn clocks(
        &self,
        debit: &Q,
        opportunity: &Q,
        credits: &[Q],
        seconds: &Q,
        grades: &Grades<'_>,
    ) -> Result<Value, String> {
        let mut result = Value::Object(serde_json::Map::new());
        match &self.covered {
            Ok(cash) => {
                result["covered_cash"] =
                    contrast(cash, debit, opportunity, credits, seconds, grades)?
            }
            Err(reason) => result["funding_requirement"] = json!(reason),
        }
        if let Some(reference) = &self.scenario {
            result["word_bound_as_hypothetical_opening"] =
                contrast(reference, debit, opportunity, credits, seconds, grades)?;
        }
        Ok(result)
    }
}

struct Face<'a> {
    id: &'a Agreement,
    request: Request,
    terms: &'a ResolvedVenueTerms,
    asset: Asset,
    unit_credit: Vec<Q>,
    principal: Q,
    book: u64,
    delivery: Option<super::shadow::Delivery>,
}

impl Face<'_> {
    fn partition(
        &self,
        qty: &Q,
        limit: &Q,
    ) -> Result<Option<exact::funding::SpotPartition>, String> {
        let Some(d) = &self.delivery else {
            return Ok(None);
        };
        let spec = super::order_spec(self.terms, self.request.side, qty, limit);
        super::delivery_partition(self.terms, &d.exchange, &spec, false).map(Some)
    }

    fn debit(&self, qty: &Q, limit: &Q) -> Result<Q, String> {
        match self.partition(qty, limit)? {
            Some(p) => Ok(p.reserve.quote),
            None => order_debit(self.terms, self.request.side, qty, limit),
        }
    }

    fn credits(&self, qty: &Q, n: usize) -> Result<Vec<Q>, String> {
        match self.partition(qty, &self.request.limit)? {
            Some(p) => Ok(vec![p.recovered_quote; n]),
            None => Ok(self.unit_credit.iter().map(|c| c.mul(qty)).collect()),
        }
    }
    fn endpoint(&self, qty: &Q, opportunity: &Q) -> Result<Value, String> {
        if let Some(d) = &self.delivery {
            return super::physical_threshold(
                self.terms,
                &d.exchange,
                self.request.side,
                qty,
                &self.request.limit,
                opportunity,
            );
        }
        let tick = &self.terms.price_tick;
        let best = self
            .unit_credit
            .iter()
            .cloned()
            .max_by(q_cmp)
            .ok_or("empty payout support")?;
        let ceiling = best.mul(qty).sub(opportunity);
        let (first, total) = super::price_lattice(self.terms, qty, &ceiling)?;
        let (strict, rejected) = super::lattice_boundary(first, total.clone(), |rank| {
            let ticks = if self.request.side == Side::Buy {
                rank.clone()
            } else {
                total.sub(rank)
            };
            let price = ticks.mul(&tick.to_q());
            let debit = self.debit(qty, &price)?;
            Ok((
                ceiling.sub(&debit).is_positive(),
                json!({"limit":qs(&price),"debit":qs(&debit)}),
            ))
        })?;
        Ok(json!({"last_strict":strict,"first_non_strict":rejected}))
    }
}

struct Market<'a> {
    view: &'a View,
    domain: &'a NativeDomain,
    menu: &'a PublicMenu,
    binder: &'a Binder<'a>,
    members: Vec<Agreement>,
    payouts: Vec<Vec<intake::forecast::measured::Cash>>,
    grades: Grades<'a>,
    opportunity: Q,
    seconds: Q,
    bases: BTreeMap<Key, Basis>,
}
impl Market<'_> {
    fn displayed(&self, i: usize) -> Result<(&Agreement, Request), String> {
        let order = self.menu.orders.get(i).ok_or("foreign order")?;
        let id = self
            .members
            .get(order.claim)
            .ok_or("missing market member")?;
        let key = scoped_key(id.id());
        let side = if order.buy { Side::Buy } else { Side::Sell };
        let limit = number(&order.limit)?;
        let quantity = number(&order.quantity)?;
        if !self.binder.offers(&key).iter().any(|o| {
            o.origin == order.origin
                && o.side == side
                && o.book_seq == order.book_seq
                && o.limit == limit
                && !o.cumulative.sub(&quantity).is_negative()
        }) {
            return Err("book, size or native price changed at inspection".into());
        }
        Ok((
            id,
            Request {
                listing: key,
                origin: order.origin.clone(),
                side,
                quantity,
                limit,
            },
        ))
    }
    fn face(&self, i: usize) -> Result<Face<'_>, String> {
        let (id, request) = self.displayed(i)?;
        let listing = self.view.listing(id).ok_or("retired market")?;
        let asset = quote_asset(&listing).ok_or("missing native quote")?;
        let order = &self.menu.orders[i];
        let side = request.side;
        let key = &request.listing;
        let limit = &request.limit;
        let terms = self.binder.terms(&order.origin, key)?;
        let delivery = self.menu.delivery(self.domain, order.claim);
        let (delivery, principal, unit_credit) = if let Some(public) = delivery {
            let source =
                super::shadow::delivery(self.view, &listing)?.ok_or("absent delivery agreement")?;
            if &source.public(key) != public
                || source.origin != order.origin
                || !terms.term_ids_used.contains(&source.term_id)
                || source.exchange.quote != asset
                || source.lot != terms.least_fill
                || source.tick != terms.price_tick
            {
                return Err("physical issuance and governing terms disagree".into());
            }
            let principal = opt(
                exact::funding::spot_exchange(side, &Q::one(), &source.exchange.units, limit),
                "invalid physical principal",
            )?;
            (
                Some(source),
                principal.quote.neg().max(&Q::zero()),
                Vec::new(),
            )
        } else {
            let claim = checked(terms.award_funding()?.position(side, &Q::one()))?;
            let principal = opt(
                terms.award_funding()?.outlay(side, limit),
                "invalid native limit",
            )?;
            let unit_credit = self
                .payouts
                .iter()
                .map(|row| {
                    Ok(claim_value(
                        &claim,
                        row.get(order.claim)
                            .ok_or("unbound payout column")?
                            .adverse(side)?,
                    ))
                })
                .collect::<Result<Vec<_>, String>>()?;
            (None, principal, unit_credit)
        };
        Ok(Face {
            id,
            request,
            terms,
            asset,
            unit_credit,
            principal,
            book: order.book_seq,
            delivery,
        })
    }
    fn ticket(&self, i: usize) -> Result<Value, String> {
        let order = self.menu.orders.get(i).ok_or("foreign ticket")?;
        if let Some(delivery) = self.menu.delivery(self.domain, order.claim) {
            let (id, request) = self.displayed(i)?;
            let exchange = physical::Exchange::bind(self.view, id, delivery, &self.opportunity)?;
            let lot = delivery.lot_size()?;
            let count = opt(
                least_fills(&request.quantity, &lot),
                "invalid delivery quantity",
            )?;
            let mut points = vec![exchange.point(order, &lot.to_q())?];
            if count != Q::one() {
                points.push(exchange.point(order, &request.quantity)?);
            }
            return Ok(
                json!({"member":request.listing,"origin":request.origin,"book":order.book_seq,
                "buy":order.buy,"limit":order.limit,"tick":delivery.tick,"lot":delivery.lot,
                "lots_through_limit":qs(&count),"points":points}),
            );
        }
        let leg = self.face(i)?;
        let qty = &leg.request.quantity;
        let lot = leg.terms.least_fill.to_q();
        let count = opt(least_fills(qty, &leg.terms.least_fill), "off-grid quantity")?;
        let basis = self
            .bases
            .get(&scoped_key(leg.asset.id()))
            .ok_or("missing cash basis")?;
        let mut sizes = vec![lot.clone(), qty.clone()];
        for cash in basis.covered.iter().chain(basis.scenario.iter()) {
            let (last, _) = super::lattice_boundary(Q::one(), count.clone(), |n| {
                let amount = lot.mul(n);
                let draw = leg.debit(&amount, &leg.request.limit)?;
                Ok((cash.sub(&draw).is_positive(), amount))
            })?;
            sizes.extend(last);
        }
        sizes.sort_by(q_cmp);
        sizes.dedup();
        let mut points = Vec::new();
        for q in sizes {
            let debit = leg.debit(&q, &leg.request.limit)?;
            let credits = leg.credits(&q, self.payouts.len())?;
            let principal = leg.principal.mul(&q);
            let point = json!({"quantity":qs(&q),"principal":qs(&principal),
                "partition_charge_and_rounding":qs(&debit.sub(&principal)), "debit":qs(&debit),
                "perfect_recovery_price":leg.endpoint(&q, &self.opportunity)?,
                "growth":basis.clocks(&debit,&self.opportunity,&credits,&self.seconds,&self.grades)?});
            points.push(point);
        }
        Ok(
            json!({"member":scoped_key(leg.id.id()),"origin":leg.request.origin,"book":leg.book,
            "unit":scoped_key(leg.asset.id()),"buy":leg.request.side == Side::Buy,
            "limit":qs(&leg.request.limit),"tick":qs(&leg.terms.price_tick.to_q()),
            "lot":qs(&lot),"lots_through_limit":qs(&count),
            "credit_per_unit_by_grade":leg.unit_credit.iter().map(qs).collect::<Vec<_>>(),
            "terms":leg.terms.term_ids_used,"points":points}),
        )
    }
    fn basket(&self, ids: &[usize]) -> Result<Value, String> {
        let legs = ids
            .iter()
            .map(|&i| self.face(i))
            .collect::<Result<Vec<_>, _>>()?;
        let requests = legs.iter().map(|l| l.request.clone()).collect::<Vec<_>>();
        let roster = self.binder.bind(&requests)?;
        if roster.books.iter().ne(legs.iter().map(|l| &l.book)) {
            return Err("retired portfolio book".into());
        }
        let unit = scoped_key(legs.first().ok_or("empty basket")?.asset.id());
        let debit = roster.debits.get(&unit).ok_or("missing quote debit")?;
        if roster.debits.len() != 1
            || legs
                .iter()
                .any(|l| scoped_key(l.asset.id()) != unit || l.delivery.is_some())
        {
            let mut deliveries = Vec::new();
            for leg in &legs {
                if leg.delivery.is_some() {
                    deliveries.push(leg.endpoint(&leg.request.quantity, &Q::zero())?);
                }
            }
            return Ok(json!({"native":roster.receipt,"deliveries":deliveries,
                "requires":"owned-lot basis and a joint conversion into the spendable unit"}));
        }
        let basis = self.bases.get(&unit).ok_or("missing shared cash basis")?;
        let mut credits = vec![Q::zero(); self.payouts.len()];
        for leg in &legs {
            for (total, credit) in credits
                .iter_mut()
                .zip(leg.credits(&leg.request.quantity, self.payouts.len())?)
            {
                *total = total.add(&credit);
            }
        }
        let minimum = self
            .grades
            .ordinary
            .iter()
            .map(|&i| &credits[i])
            .min_by(|a, b| q_cmp(a, b));
        Ok(json!({"unit":unit,"debit":qs(debit), "books":roster.books,
            "ordinary_min_credit":minimum.map(qs),
            "credits_by_grade":credits.iter().map(qs).collect::<Vec<_>>(),
            "growth":basis.clocks(debit,&self.opportunity,&credits,&self.seconds,&self.grades)?}))
    }
}

/// Cover every issued market column and every declared joint seed. Payoff
/// columns stay aligned so arbitrary joint quantities use the same grade
/// rather than multiplying marginal chances. The funded selector binds
/// per-pool capacity, settlement laws and prior reservations independently.
pub fn at(
    view: &View,
    domain: &NativeDomain,
    menu: &PublicMenu,
    ordinary: &BTreeSet<usize>,
    horizon_ns: u64,
    displacement: Option<&str>,
    contamination: Option<&str>,
) -> Result<Value, String> {
    if menu.orders.is_empty() {
        return Ok(json!({"orders":[], "seeds":[]}));
    }
    let payouts = domain.cash_bounds()?;
    let epsilon = contamination.map(number).transpose()?;
    if epsilon
        .as_ref()
        .is_some_and(|x| x.is_negative() || x.sub(&Q::one()).is_positive())
    {
        return Err("contamination outside the probability simplex".into());
    }
    if ordinary.iter().any(|&i| i >= payouts.len()) {
        return Err("foreign ordinary grade".into());
    }
    let seconds = proposer::q_ratio_u64(horizon_ns, 1_000_000_000).map_err(|e| e.to_string())?;
    let opportunity = match displacement {
        Some(q) => number(q)?,
        None => Q::zero(),
    };
    if !seconds.is_positive() || opportunity.is_negative() {
        return Err("invalid recovery horizon or displacement".into());
    }
    let members = menu.members(domain).collect::<Vec<_>>();
    let mut bases = BTreeMap::new();
    let mut scope = Vec::new();
    for order in &menu.orders {
        let id = members.get(order.claim).ok_or("order outside market")?;
        if let Some(asset) = view.listing(id).as_ref().and_then(quote_asset) {
            bases
                .entry(scoped_key(asset.id()))
                .or_insert_with(|| Basis::at(view, &asset));
        }
        scope.push((order.origin.clone(), id.clone()));
    }
    let now = view.current_utc().ok_or("missing economic clock")?;
    let inventory = LiquidityInventory::for_quotes(view, &now, scope);
    let binder = Binder::from_inventory(view, &inventory)?;
    let market = Market {
        view,
        domain,
        menu,
        binder: &binder,
        members,
        payouts,
        grades: Grades {
            ordinary,
            contamination: epsilon,
        },
        opportunity,
        seconds,
        bases,
    };
    let row = |x: Result<Value, String>| match x {
        Ok(value) => value,
        Err(reason) => json!({"requires":reason}),
    };
    let orders = (0..menu.orders.len())
        .map(|i| row(market.ticket(i)))
        .collect::<Vec<_>>();
    let seeds = menu
        .alternatives
        .iter()
        .map(|ids| {
            let surface = match ids.as_slice() {
                [index]
                    if menu
                        .orders
                        .get(*index)
                        .is_some_and(|o| menu.delivery(domain, o.claim).is_some()) =>
                {
                    orders[*index].clone()
                }
                _ => row(market.basket(ids)),
            };
            json!({"orders":ids,"surface":surface})
        })
        .collect::<Vec<_>>();
    let source = tape::blob::sha256_bytes(
        &serde_json::to_vec(&(
            view.cut_u64(),
            domain,
            menu,
            ordinary,
            horizon_ns,
            displacement,
            contamination,
        ))
        .map_err(|e| e.to_string())?,
    );
    Ok(
        json!({"cut":view.cut_u64(),"market_sha256":source,"recovery_ns":horizon_ns,
        "displacement":qs(&market.opportunity),"registered_displacement":displacement.is_some(),
        "criterion":"sum of joint usable-credit tail masses times successive log increments strictly above deficit plus competing log rate times elapsed seconds",
        "scope":"cash-only hold, stated quantity, public partition bounds, full debit on failure, all observations and funding still required",
        "orders":orders,"seeds":seeds}),
    )
}

/// Recover the union of support in the registered ordinary bases. Each
/// block adds the same epsilon once, on a different settlement row.
/// Reading one vertex alone would mistake the arbitrary contamination
/// coordinate for ordinary probability.
pub(super) fn issued(
    view: &View,
    r: &crate::settlement::response::Responses<'_>,
    menu: &PublicMenu,
    epsilon: Option<&Q>,
) -> Result<Value, String> {
    let assessment = r.assessment();
    let domain = &assessment.issue().manifest.domain;
    let mut ordinary = BTreeSet::new();
    let n = domain.rows.len();
    if n == 0 {
        return Err("empty settlement support".into());
    }
    let mut bases = Vec::new();
    for h in assessment.survivors() {
        let p = &h.domain.projection;
        let width = p.first().ok_or("absent settlement grades")?.len();
        if p.len() != n || width == 0 || p.iter().any(|row| row.len() != width) {
            return Err("invalid joint projection".into());
        }
        let stride = if epsilon.is_some() { n } else { 1 };
        if !width.is_multiple_of(stride) {
            return Err("incomplete review simplex".into());
        }
        for slot in (0..width).step_by(stride) {
            let mut weights = Vec::new();
            for (grade, values) in p.iter().enumerate() {
                let mut q = values[slot].clone();
                if let Some(e) = epsilon {
                    if grade == 0 {
                        q = q.sub(e);
                    }
                    if q.is_negative()
                        || (0..n).any(|j| {
                            let expected = if j == grade { q.add(e) } else { q.clone() };
                            values[slot + j] != expected
                        })
                    {
                        return Err("foreign contamination budget".into());
                    }
                }
                if q.is_positive() {
                    ordinary.insert(grade);
                }
                weights.push(qs(&q));
            }
            bases.push(json!({"law":h.id,"column":slot,"ordinary_mass_by_grade":weights}));
        }
    }
    let contamination = epsilon.map(qs);
    let mut result = at(
        view,
        domain,
        menu,
        &ordinary,
        r.horizon_ns,
        r.transfer.as_ref().map(|t| t.opportunity_cost.as_str()),
        contamination.as_deref(),
    )?;
    result["issued_settlement_bases"] = json!(bases);
    result["settlement_evidence_cut"] = json!(assessment.issue().manifest.cut);
    Ok(result)
}
