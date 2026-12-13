//! Action-conditional path forecasts. A forecast plan commits the entire design
//! (including the conditional measure) before the recorder timestamps the issue.
//! Recover the plan from the checked assessment, never from a caller at valuation.
//! A settlement test licenses **neither** this execution model nor its support.
//! Completeness, fee rules, reserve paths, successor correspondence and admission
//! belong to the economic compiler. No account coordinate enters this read.
use super::observation::Program;
use crate::decide::ShadowAssessment;
use exact::num::{Cmp, Sign, Q};
use exact::schema::Side;
use intake::forecast::{number, NativeDomain};
use serde::Deserialize;
use std::collections::BTreeSet;
use intake::admission::LimitMode;
use view::{scoped_key, Key, TermRole, View};

mod completion;
mod portfolio;
pub(super) use portfolio::Portfolio;
#[cfg(test)]
pub(crate) fn check_roster_evidence(
    portfolio: &serde_json::Value,
    view: &View,
    domain: &NativeDomain,
    menu: &intake::forecast::PublicMenu,
    condition: &str,
) -> Result<(), String> {
    let plan: Portfolio = serde_json::from_value(portfolio.clone()).map_err(|e| e.to_string())?;
    let expanded = plan
        .realize_roster(menu, domain, condition)?
        .ok_or("missing design")?;
    let original = expanded.book_evidence(view, domain)?;
    let evidence =
        |m: &intake::forecast::PublicMenu| plan.roster_evidence(view, domain, m, condition);
    let at = view.current_utc().ok_or("no test clock")?;
    let members = menu.members(domain).collect::<Vec<_>>();
    let mut expected = BTreeSet::new();
    for order in &menu.orders {
        let mut source = view
            .execution_book(&order.origin, &members[order.claim], &at)
            .ok_or("missing test book")?;
        let book = source.authority;
        assert_eq!(book.cut, order.book_seq);
        expected.insert(book.cut);
        for record in &book.records {
            expected.insert(super::journal::ordinal(record)?);
        }
        if let Some(mirror) = &mut source.mirror {
            for record in &mirror.records {
                expected.insert(super::journal::ordinal(record)?);
            }
            // A canonical citation cannot license the mirror by itself.
            let mut cited = BookEvidence::default();
            let canonical = view
                .execution_book(&book.origin, &book.listing, &at)
                .ok_or("missing canonical book")?;
            assert!(canonical.mirror.is_none());
            cited.cite(&canonical, Some(book.cut))?;
            mirror.records.clear();
            assert!(cited.cite(&source, Some(book.cut)).is_err());
        }
    }
    assert_eq!(original, expected.into_iter().collect::<Vec<_>>());
    assert_eq!(original, evidence(menu)?);
    let mut larger = menu.clone();
    larger.orders.reverse();
    assert_eq!(original, evidence(&larger)?);
    let mut ticket = larger.orders[0].clone();
    let index = larger.orders.len();
    larger.alternatives.push(vec![index]);
    larger.orders.push(ticket.clone());
    assert_eq!(original, evidence(&larger)?);
    larger.orders[index].book_seq = view.cut_u64();
    assert!(evidence(&larger).is_err());
    larger.orders[index] = ticket.clone();
    larger.orders[index].quantity = "0".into();
    assert!(evidence(&larger).is_err());
    let passive = LimitMode::parse(condition)?.post_only || plan.rest_until_ns.is_some();
    let side = if ticket.buy == passive {
        Side::Sell
    } else {
        Side::Buy
    };
    let (price, _) = view
        .execution_book(&ticket.origin, &members[ticket.claim], &at)
        .and_then(|book| book.touch(side))
        .ok_or("missing opposite test touch")?;
    ticket.limit = proposer::q_to_ratio_string(&price);
    larger.orders[index] = ticket;
    assert!(evidence(&larger).is_err());
    Ok(())
}
pub mod outer;
pub mod persistence;
pub(crate) mod transport;
pub use completion::HoldCompletion;
mod trajectory;
pub(crate) use trajectory::compile as compile_strategy;
pub use trajectory::{Clock, Cursor, Mark, Report, Step, Strategy, Transition};

/// All prices are native book coordinates (not complementary outlay). Times
/// are nanoseconds since the physical issuance receipt, not since a book tick.
pub struct Fill {
    pub quantity: Q,
    pub price: Q,
    pub elapsed_ns: u64,
    pub role: TermRole,
}
/// Price relative to the actual contra touch, not the tag, historical
/// maker/taker flag, or time in force. The window is an observation
/// deadline relative to publication, NOT a cancel or a cash receipt.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Liquidity {
    Marketable,
    Resting { through_ns: Option<u64> },
}

pub struct Leg {
    pub liquidity: Liquidity,
    pub origin: String,
    pub listing: Key,
    pub side: Side,
    pub limit: Q,
    pub quantity: Q,
    pub condition: String,
    /// A disposal of owned units is not an acquisition of the complement.
    pub reduce_only: bool,
    /// Physical authority's book.cut, including for an inverse native wire.
    pub book_seq: Option<u64>,
}
pub struct Path {
    /// None means no event history was committed. Some(empty) commits to no
    /// transitions; it cannot stand for a filled or canceled instruction.
    pub trajectory: Option<Vec<Step>>,
    /// One sequence per leg. An empty inner sequence explicitly means no fill.
    pub fills: Vec<Vec<Fill>>,
    pub settlement_row: usize,
    pub elapsed_ns: u64,
    /// Forecast of release, not an attestation. False means right-censoring;
    /// the observation horizon must NOT be used as capital recovery time.
    pub released: bool,
    pub successor: String,
}
pub struct Basket {
    pub tag: String,
    pub legs: Vec<Leg>,
    pub outcomes: Vec<Path>,
}
pub struct Law {
    pub id: [u8; 32],
    pub vertex: usize,
    /// Basket, then whole path; including structural zeroes. The same (id,
    /// vertex) indexes every action. Do not re-mix per leg or per action.
    pub probabilities: Vec<Vec<Q>>,
}
pub struct Responses<'a> {
    assessment: &'a ShadowAssessment,
    pub(crate) transfer: Option<transport::Transfer>,
    pub(crate) recovery_drift: Option<Q>,
    pub(crate) horizon_ns: u64,
    actions: Vec<Basket>,
    pub(crate) unavailable: Vec<Unavailable>,
    laws: Vec<Law>,
}
impl<'a> Responses<'a> {
    pub fn assessment(&self) -> &'a ShadowAssessment {
        self.assessment
    }
    pub fn actions(&self) -> &[Basket] {
        &self.actions
    }
    pub fn laws(&self) -> &[Law] {
        &self.laws
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Design {
    /// Historical estimation provenance; not itself a license to act.
    estimator_sha256: [u8; 32],
    transport: Option<transport::Transfer>,
    recovery_drift: Option<String>,
    horizon_ns: u64,
    baskets: Vec<Offer>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Offer {
    tag: String,
    legs: Vec<Order>,
    outcomes: Vec<Scenario>,
}
#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct Order {
    // Bound exclusively by the issued menu, never supplied by a plan.
    #[serde(skip)]
    delivery: Option<intake::forecast::PublicDelivery>,
    origin: String,
    claim: usize,
    buy: bool,
    limit: String,
    quantity: String,
    condition: String,
    rest_until_ns: Option<u64>,
    #[serde(default)]
    reduce_only: bool,
}
#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct Scenario {
    trajectory: Option<Vec<Step>>,
    fills: Vec<Vec<Execution>>,
    settlement_row: usize,
    elapsed_ns: u64,
    released: bool,
    successor: String,
    /// Nonnegative measure, normalized *within* each (basket, settlement row).
    weight: String,
}
#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct Execution {
    quantity: String,
    price: String,
    elapsed_ns: u64,
    maker: bool,
}

struct Kernel {
    action: Basket,
    given_row: Vec<Q>,
}
impl Kernel {
    fn joint(&self, vertex: &[Q]) -> Vec<Q> {
        self.action
            .outcomes
            .iter()
            .zip(&self.given_row)
            .map(|(p, q)| q.mul(&vertex[p.settlement_row]))
            .collect()
    }
}

/// One cut and one native route determine both executable touches.
struct RouteQuote {
    seq: u64,
    bid: Option<Q>,
    ask: Option<Q>,
    admits_sell: bool,
}

impl RouteQuote {
    fn bind<'a>(
        view: &'a View,
        origin: &str,
        listing: &exact::name::Agreement,
        delivery: Option<&intake::forecast::PublicDelivery>,
    ) -> Result<(Self, view::liquidity::ExecutionBook<'a>), String> {
        if origin.is_empty() || view.is_in_maintenance(origin) || view.payout_fix(listing).is_some()
        {
            return Err("invalid response action".into());
        }
        let admits_sell = if let Some(expected) = delivery {
            let declaration = view.listing(listing).ok_or("retired delivery")?;
            let current = crate::economic::shadow::delivery(view, &declaration)?
                .ok_or("lost delivery terms")?;
            if current.public(&expected.listing) != *expected || origin != current.origin {
                return Err("changed delivery or inadmissible side".into());
            }
            current.admits_sell
        } else {
            true
        };
        let at = view.current_utc().ok_or("no pricing time")?;
        let quote = view
            .execution_book(origin, listing, &at)
            .ok_or("no authoritative response book")?;
        let b = quote.authority;
        let bid = quote.touch(Side::Buy);
        let ask = quote.touch(Side::Sell);
        if bid.iter().chain(&ask).any(|(_, qty)| !qty.is_positive())
            || bid
                .as_ref()
                .zip(ask.as_ref())
                .is_some_and(|((p, _), (q, _))| p.compare(q) != Cmp::Less)
            || b.cut >= view.cut_u64()
        {
            return Err("unusable response book".into());
        }
        let route = Self {
            seq: b.cut,
            bid: bid.map(|(price, _)| price),
            ask: ask.map(|(price, _)| price),
            admits_sell,
        };
        Ok((route, quote))
    }

    fn crosses(&self, buy: bool, limit: &Q) -> Result<bool, String> {
        if !buy && !self.admits_sell {
            return Err("changed delivery or inadmissible side".into());
        }
        let touch = if buy { &self.ask } else { &self.bid };
        Ok(touch.as_ref().is_some_and(|price| {
            if buy {
                limit.compare(price) != Cmp::Less
            } else {
                price.compare(limit) != Cmp::Less
            }
        }))
    }
}

impl Order {
    fn listing(&self, domain: &NativeDomain) -> Result<exact::name::Agreement, String> {
        if let Some(d) = &self.delivery {
            return Ok(exact::name::Agreement::of(exact::name::Scoped::of(
                &d.listing.0,
                &d.listing.1,
            )));
        }
        domain
            .claims()
            .nth(self.claim)
            .ok_or_else(|| "foreign response leg".into())
    }

    fn at(&self, view: &View, domain: &NativeDomain) -> Result<Leg, String> {
        let listing = self.listing(domain)?;
        let quantity = number(&self.quantity)?;
        if self.condition.is_empty() || !quantity.is_positive() {
            return Err("invalid response action".into());
        }
        let (quote, _) = RouteQuote::bind(view, &self.origin, &listing, self.delivery.as_ref())?;
        let limit = match self.limit.as_str() {
            "bid" => quote.bid.as_ref().ok_or("no bid")?.clone(),
            "ask" => quote.ask.as_ref().ok_or("no ask")?.clone(),
            fixed => number(fixed)?,
        };
        let mode = LimitMode::parse(&self.condition)?;
        let crosses = quote.crosses(self.buy, &limit)?;
        let liquidity = if crosses {
            if mode.post_only {
                return Err("post-only limit crosses authoritative depth".into());
            }
            if self.rest_until_ns.is_some() {
                return Err("marketable order requested a resting observation".into());
            }
            Liquidity::Marketable
        } else {
            if mode.immediate() {
                return Err("nonmarketable immediate order cannot rest".into());
            }
            Liquidity::Resting {
                through_ns: self.rest_until_ns,
            }
        };
        Ok(Leg {
            liquidity,
            origin: self.origin.clone(),
            listing: scoped_key(listing.id()),
            side: if self.buy { Side::Buy } else { Side::Sell },
            limit,
            quantity,
            condition: self.condition.clone(),
            reduce_only: self.reduce_only,
            book_seq: Some(quote.seq),
        })
    }
}

pub(crate) fn check_role(mode: LimitMode, role: TermRole) -> Result<(), String> {
    match role {
        TermRole::Maker if mode.immediate() => Err("immediate order filled as maker".into()),
        TermRole::Taker if mode.post_only => Err("post-only order filled as taker".into()),
        TermRole::Maker | TermRole::Taker => Ok(()),
    }
}

fn sequence(leg: &Leg, fills: &[Execution], end: u64) -> Result<Vec<Fill>, String> {
    let mode = LimitMode::parse(&leg.condition)?;
    let mut at = 0;
    let mut left = leg.quantity.clone();
    fills
        .iter()
        .map(|f| {
            let price = if f.price == "limit" {
                leg.limit.clone()
            } else {
                number(&f.price)?
            };
            let quantity = number(&f.quantity)?;
            let improvement = match leg.side {
                Side::Buy => leg.limit.sub(&price),
                Side::Sell => price.sub(&leg.limit),
            };
            left = left.sub(&quantity);
            if f.elapsed_ns < at
                || f.elapsed_ns > end
                || !quantity.is_positive()
                || left.is_negative()
                || improvement.is_negative()
            {
                return Err("invalid response execution path".into());
            }
            at = f.elapsed_ns;
            let role = if f.maker { TermRole::Maker } else { TermRole::Taker };
            check_role(mode, role)?;
            Ok(Fill {
                quantity,
                price,
                elapsed_ns: at,
                role,
            })
        })
        .collect()
}

impl Offer {
    /// Both issuance and replayed observation bind the identical order.
    fn bind(
        &self,
        view: &View,
        domain: &NativeDomain,
        transfer: Option<&transport::Transfer>,
        horizon: u64,
    ) -> Result<Vec<Leg>, String> {
        self.legs
            .iter()
            .map(|order| {
                let leg = order.at(view, domain)?;
                if let Liquidity::Resting { through_ns } = leg.liquidity {
                    if let Some(t) = transfer {
                        let end = through_ns.ok_or("resting transport requires rest_until_ns")?;
                        if end <= t.arrival_ns || end >= horizon {
                            return Err(
                                "resting observation must follow arrival and precede cash horizon"
                                    .into(),
                            );
                        }
                    }
                }
                Ok(leg)
            })
            .collect()
    }
}

#[derive(serde::Serialize)]
pub(crate) struct Unavailable {
    tag: String,
    leg: usize,
    listing: Key,
    origin: String,
    reason: &'static str,
}
struct Menu {
    kernels: Vec<Kernel>,
    unavailable: Vec<Unavailable>,
}
fn check_transport(
    transport: Option<&transport::Transfer>,
    horizon_ns: u64,
    recovery_drift: Option<&str>,
) -> Result<(), String> {
    if let Some(t) = transport {
        t.check(horizon_ns)?;
    }
    if let Some(s) = recovery_drift {
        let x = number(s)?;
        if transport.is_none() || x.is_negative() || x.sub(&Q::one()).is_positive() {
            return Err("invalid keeper transfer bound".into());
        }
    }
    Ok(())
}

impl Design {
    // The settlement population is fixed by public declarations, not by
    // the success of a particular account route. Preserve failed starts
    // (including the entire basket) under their original registered tags.
    // Panel::step independently counts the whole precommitted population.
    /// Resolve transitive aliases across the complete issued roster before
    /// projecting any subset. An omitted bridge can join two selected legs.
    fn book_groups(
        &self,
        view: &View,
        domain: &NativeDomain,
    ) -> Result<std::collections::BTreeMap<String, usize>, String> {
        let now = view.current_utc().ok_or("missing exposure clock")?;
        let mut tags = Vec::new();
        let mut books = Vec::new();
        for basket in &self.baskets {
            let [order] = basket.legs.as_slice() else {
                continue;
            };
            let listing = order.listing(domain)?;
            let Some(book) = view.execution_book(&order.origin, &listing, &now) else {
                continue;
            };
            books.push((
                order.origin.clone(),
                scoped_key(book.authority.listing.id()),
                order.delivery.as_ref().and_then(|d| d.book.clone()),
            ));
            let mode = LimitMode::parse(&order.condition)?;
            let passive = mode.post_only || order.rest_until_ns.is_some();
            tags.push((basket.tag.clone(), passive, order.buy, book.mirror.is_some()));
        }
        tags.into_iter()
            .zip(crate::economic::shadow::book_groups(&books))
            .map(|((tag, passive, buy, mirrored), group)| {
                let choice = crate::economic::shadow::book_choice(group, passive, buy, mirrored)?;
                Ok((tag, choice))
            })
            .collect()
    }

    fn compile(&self, view: &View, domain: &NativeDomain) -> Result<Menu, String> {
        check_transport(self.transport.as_ref(), self.horizon_ns, self.recovery_drift.as_deref())?;
        let mut tags = BTreeSet::new();
        if self.estimator_sha256 == [0; 32]
            || self.horizon_ns == 0
            || self.baskets.iter().filter(|a| a.legs.is_empty()).count() != 1
            || self.baskets.len() < 2
            || domain.rows.is_empty()
        {
            return Err(
                "response requires provenance, a horizon, alternatives and one hold".into(),
            );
        }
        let mut menu = Menu {
            kernels: Vec::new(),
            unavailable: Vec::new(),
        };
        let at = view.current_utc().ok_or("missing decision clock")?;
        for offer in &self.baskets {
            if offer.tag.is_empty() || !tags.insert(&offer.tag) {
                return Err("ambiguous action tag".into());
            }
            let previous = menu.unavailable.len();
            for (leg, o) in offer.legs.iter().enumerate() {
                let listing = o.listing(domain)?;
                if o.origin.is_empty() || !number(&o.quantity)?.is_positive() {
                    return Err("invalid portfolio instruction".into());
                }
                LimitMode::parse(&o.condition)?;
                let side = match o.limit.as_str() {
                    "bid" => Some(Side::Buy),
                    "ask" => Some(Side::Sell),
                    q => {
                        number(q)?;
                        None
                    }
                };
                let reason = match view.execution_book(&o.origin, &listing, &at) {
                    None => Some("no authoritative execution book"),
                    Some(b) if side.is_some_and(|s| b.touch(s).is_none()) => {
                        Some("no requested native touch")
                    }
                    Some(_) => None,
                };
                if let Some(reason) = reason {
                    menu.unavailable.push(Unavailable {
                        tag: offer.tag.clone(),
                        leg,
                        listing: scoped_key(listing.id()),
                        origin: o.origin.clone(),
                        reason,
                    });
                }
            }
            if menu.unavailable.len() != previous {
                continue;
            }
            let legs = offer.bind(view, domain, self.transport.as_ref(), self.horizon_ns)?;
            let mut totals = vec![Q::zero(); domain.rows.len()];
            let mut weights = Vec::new();
            let mut outcomes = Vec::new();
            for s in &offer.outcomes {
                let weight = number(&s.weight)?;
                if weight.is_negative()
                    || s.fills.len() != legs.len()
                    || s.successor.is_empty()
                    || s.elapsed_ns == 0
                    || s.elapsed_ns > self.horizon_ns
                    || ((!s.released || legs.is_empty()) && s.elapsed_ns != self.horizon_ns)
                {
                    return Err("invalid response outcome".into());
                }
                let total = totals
                    .get_mut(s.settlement_row)
                    .ok_or("foreign response outcome")?;
                *total = total.add(&weight);
                weights.push(weight);
                let fills = legs
                    .iter()
                    .zip(&s.fills)
                    .map(|(leg, f)| sequence(leg, f, s.elapsed_ns))
                    .collect::<Result<_, _>>()?;
                outcomes.push(Path {
                    trajectory: s.trajectory.clone(),
                    fills,
                    settlement_row: s.settlement_row,
                    elapsed_ns: s.elapsed_ns,
                    released: s.released,
                    successor: s.successor.clone(),
                });
            }
            trajectory::validate(&outcomes)?;
            if totals.iter().any(|t| !t.is_positive()) {
                return Err("response omits a conditional distribution".into());
            }
            let given_row = weights
                .iter()
                .zip(&outcomes)
                .map(|(q, s)| {
                    let Q::Of {
                        sign: Sign::Pos,
                        size,
                    } = &totals[s.settlement_row]
                    else {
                        return Err("invalid response mass".to_owned());
                    };
                    Ok(q.over(Sign::Pos, size))
                })
                .collect::<Result<_, _>>()?;
            menu.kernels.push(Kernel {
                action: Basket {
                    tag: offer.tag.clone(),
                    legs,
                    outcomes,
                },
                given_row,
            });
        }
        Ok(menu)
    }

    pub(super) fn book_evidence(
        &self,
        view: &View,
        domain: &NativeDomain,
    ) -> Result<Vec<u64>, String> {
        self.bind_books(view, domain).map(|(receipts, _)| receipts)
    }

    /// Every leg uses its native book lineage, including snapshots and
    /// intervening deltas. No evidence can be supplied by a different leg.
    pub(super) fn bind_books(
        &self,
        view: &View,
        domain: &NativeDomain,
    ) -> Result<(Vec<u64>, Vec<Unavailable>), String> {
        let menu = self.compile(view, domain)?;
        let mut evidence = BookEvidence::default();
        for kernel in menu.kernels {
            for leg in kernel.action.legs {
                let native = exact::name::Agreement::of(exact::name::Scoped::of(
                    &leg.listing.0,
                    &leg.listing.1,
                ));
                let at = view.current_utc().ok_or("no pricing time")?;
                let source = view
                    .execution_book(&leg.origin, &native, &at)
                    .ok_or("missing response book")?;
                evidence.cite(&source, leg.book_seq)?;
            }
        }
        Ok((evidence.receipts.into_iter().collect(), menu.unavailable))
    }
}

#[derive(Default)]
struct BookEvidence {
    authorities: BTreeSet<view::BookKey>,
    receipts: BTreeSet<u64>,
}

impl BookEvidence {
    fn cite(
        &mut self,
        source: &view::liquidity::ExecutionBook<'_>,
        expected: Option<u64>,
    ) -> Result<(), String> {
        let book = source.authority;
        if Some(book.cut) != expected || book.records.is_empty() {
            return Err("missing original book evidence".into());
        }
        // Every native route needs its own mirror rule even if another
        // listing already cited this physical snapshot and its deltas.
        if let Some(mirror) = &source.mirror {
            if mirror.records.is_empty() {
                return Err("missing shared book authority".into());
            }
            for record in &mirror.records {
                self.receipts.insert(super::journal::ordinal(record)?);
            }
        }
        let key = (book.origin.clone(), scoped_key(book.listing.id()));
        if self.authorities.insert(key) {
            self.receipts.insert(book.cut);
            for record in &book.records {
                self.receipts.insert(super::journal::ordinal(record)?);
            }
        }
        Ok(())
    }
}

/// Lift each surviving settlement vertex with the precommitted conditional
/// measure on *whole* action paths. Marginalizing back recovers the exact
/// vertex. Assumes the action does not change the fixing law; self-impact on
/// the fixing itself requires a separately issued interventional hypothesis.
pub fn issued(assessment: &ShadowAssessment) -> Result<Responses<'_>, String> {
    if assessment.issue().manifest.observation.is_none() {
        return Err("no observation plan".into());
    }
    committed(assessment)?.ok_or_else(|| "no precommitted response".into())
}

/// Absence of a response commitment is a distinct experiment, not a failed
/// retrieval. A corrupt registered design must never downgrade to settlement-only.
pub fn committed(assessment: &ShadowAssessment) -> Result<Option<Responses<'_>>, String> {
    match Registered::load(assessment)? {
        None => Ok(None),
        Some(family) => family.declared().map(Some),
    }
}

/// Bind immutable source bytes and the original seed design once per issue,
/// never reopen the archive or rebuild unrelated alternatives at each leaf.
pub(crate) struct Registered<'a> {
    assessment: &'a ShadowAssessment,
    design: Design,
    native: bool,
    sweep: bool,
    books: std::collections::BTreeMap<String, usize>,
}
impl<'a> Registered<'a> {
    pub(crate) fn load(assessment: &'a ShadowAssessment) -> Result<Option<Self>, String> {
        let m = &assessment.issue().manifest;
        let Some(obs) = m.observation.as_ref() else {
            return Ok(None);
        };
        let bytes = assessment
            .desk()
            .blob_store()
            .get_verified(&obs.plan_sha256)
            .map_err(|e| e.to_string())?;
        let program = Program::parse(&bytes)?;
        let native = program.native_menu();
        let sweep = program.sweep();
        let Some(design) = program.responses(obs, &m.domain)? else {
            return Ok(None);
        };
        let books = if native {
            design.book_groups(assessment.view(), &m.domain)?
        } else {
            Default::default()
        };
        Ok(Some(Self {
            assessment,
            design,
            native,
            sweep,
            books,
        }))
    }
    pub(crate) fn declared(&self) -> Result<Responses<'a>, String> {
        compile_committed(self.assessment, &self.design)
    }
    /// Reconstruct one member, indexed by original precommitted ticket
    /// slots. A smaller lot cannot change price, clock or canonical book.
    pub(crate) fn joint(
        &self,
        indices: &[usize],
        quantities: &[Q],
    ) -> Result<Responses<'a>, String> {
        let assessment = self.assessment;
        let m = &assessment.issue().manifest;
        let obs = m.observation.as_ref().ok_or("missing joint plan")?;
        let sweep = self.sweep;
        if !self.native
            || indices.is_empty()
            || indices.len() != quantities.len()
            || indices.windows(2).any(|p| p[0] >= p[1])
        {
            return Err("not a registered native subset".into());
        }
        let menu = obs.menu.as_ref().ok_or("no registered public orders")?;
        if menu.residual_grade.is_some() {
            return Err("not an additional native alternative".into());
        }
        let design = &self.design;
        let mut legs = Vec::new();
        let mut tags = Vec::new();
        let mut sized = Vec::new();
        let mut at_max = true;
        let view = assessment.view();
        let at = view.current_utc().ok_or("no original decision clock")?;
        let mut books = BTreeSet::new();
        for (&index, quantity) in indices.iter().zip(quantities) {
            if menu.alternatives.get(index).is_none_or(|v| v != &[index]) {
                return Err("missing native singleton".into());
            }
            let ticket = design.baskets.get(index + 1).ok_or("unknown constituent")?;
            let [leg] = ticket.legs.as_slice() else {
                return Err("non-atomic ticket".into());
            };
            let cap = number(&leg.quantity)?;
            if !quantity.is_positive()
                || cap.sub(quantity).is_negative()
                || (!sweep && *quantity != cap)
            {
                return Err("quantity outside registered ticket".into());
            }
            let claim = leg.listing(&m.domain)?;
            if !books.insert(
                self.books
                    .get(&ticket.tag)
                    .ok_or("missing original authority")?,
            ) {
                return Err("split or self-crossing issued depth".into());
            }
            let mut order = leg.clone();
            if sweep {
                let lot = if let Some(d) = &leg.delivery {
                    d.lot_size()?
                } else {
                    let listing = view.listing(&claim).ok_or("retired ticket")?;
                    crate::decide::venue_terms_at(view, &leg.origin, "", &listing, &at)?.least_fill
                };
                if !matches!(
                    exact::funding::least_fills(quantity, &lot),
                    exact::opt::Opt::Some { .. }
                ) {
                    return Err("off-grid public quantity".into());
                }
                order.quantity = proposer::q_to_ratio_string(quantity);
                sized.push((ticket.tag.clone(), order.quantity.clone()));
            }
            at_max &= *quantity == cap;
            tags.push(ticket.tag.clone());
            legs.push(order);
        }
        if at_max && menu.alternatives.iter().any(|v| v == indices) {
            return Err("duplicate original portfolio".into());
        }
        let hold = design.baskets.first().ok_or("missing comparator")?;
        if !hold.legs.is_empty()
            || hold
                .outcomes
                .iter()
                .any(|o| o.trajectory.is_some() || o.released || !o.fills.is_empty())
        {
            return Err("ineligible generated action law".into());
        }
        let mut outcomes = hold.outcomes.clone();
        for o in &mut outcomes {
            o.fills.resize_with(legs.len(), Vec::new);
        }
        let tag = if sweep {
            transport::sized_tag(&sized)?
        } else {
            transport::joint_tag(&tags)?
        };
        let joint = Design {
            estimator_sha256: design.estimator_sha256,
            horizon_ns: design.horizon_ns,
            transport: design.transport.clone(),
            recovery_drift: design.recovery_drift.clone(),
            baskets: vec![
                Offer {
                    tag: hold.tag.clone(),
                    legs: vec![],
                    outcomes: hold.outcomes.clone(),
                },
                Offer {
                    tag,
                    legs,
                    outcomes,
                },
            ],
        };
        compile_committed(assessment, &joint)
    }
}

fn compile_committed<'a>(
    assessment: &'a ShadowAssessment,
    design: &Design,
) -> Result<Responses<'a>, String> {
    let m = &assessment.issue().manifest;
    let Menu {
        kernels,
        unavailable,
    } = design.compile(assessment.view(), &m.domain)?;
    if kernels
        .iter()
        .flat_map(|k| &k.action.legs)
        .filter_map(|l| l.book_seq)
        .any(|s| m.evidence_seqs.binary_search(&s).is_err())
    {
        return Err("response book not bound by issue".into());
    }
    let mut laws = Vec::new();
    for h in assessment.survivors() {
        let projection = &h.domain.projection;
        let n = projection.first().ok_or("empty response projection")?.len();
        if n == 0
            || projection.len() != m.domain.rows.len()
            || projection.iter().any(|r| r.len() != n)
        {
            return Err("invalid response projection".into());
        }
        for vertex in 0..n {
            let p = projection
                .iter()
                .map(|row| row[vertex].clone())
                .collect::<Vec<_>>();
            laws.push(Law {
                id: h.id,
                vertex,
                probabilities: kernels.iter().map(|k| k.joint(&p)).collect(),
            });
        }
    }
    if laws.is_empty() {
        return Err("no surviving response law".into());
    }
    Ok(Responses {
        assessment,
        transfer: design.transport.clone(),
        recovery_drift: design.recovery_drift.as_deref().map(number).transpose()?,
        horizon_ns: design.horizon_ns,
        actions: kernels.into_iter().map(|k| k.action).collect(),
        unavailable,
        laws,
    })
}
