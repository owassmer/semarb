//! Action-conditional path forecasts. A forecast plan commits the entire design
//! (including the conditional measure) before the recorder timestamps the issue.
//! Recover the plan from the checked assessment, never from a caller at valuation.
//! A settlement test licenses **neither** this execution model nor its support.
//! Completeness, fee rules, reserve paths, successor correspondence and admission
//! belong to the economic compiler. No account coordinate enters this read.
use super::observation::Program;
use crate::decide::ShadowAssessment;
use exact::num::{Sign, Q};
use exact::schema::Side;
use intake::forecast::{number, NativeDomain};
use serde::Deserialize;
use std::collections::BTreeSet;
use view::{scoped_key, Key, TermRole, View};

mod completion;
mod portfolio;
pub(super) use portfolio::Portfolio;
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

pub(crate) fn time_in_force(condition: &str) -> Result<intake::order_wire::TimeInForce, String> {
    use intake::order_wire::TimeInForce;
    match condition {
        "limit_ioc" => Ok(TimeInForce::ImmediateOrCancel),
        "limit_gtc" => Ok(TimeInForce::GoodTillCanceled),
        _ => Err("unsupported native instruction condition".into()),
    }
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

impl Order {
    fn at(&self, view: &View, domain: &NativeDomain) -> Result<Leg, String> {
        let listing = domain
            .claims()
            .nth(self.claim)
            .ok_or("foreign response leg")?;
        let quantity = number(&self.quantity)?;
        if self.origin.is_empty()
            || self.condition.is_empty()
            || !quantity.is_positive()
            || view.is_in_maintenance(&self.origin)
            || view.payout_fix(&listing).is_some()
        {
            return Err("invalid response action".into());
        }
        let at = view.current_utc().ok_or("no pricing time")?;
        let quote = view.execution_book(&self.origin, &listing, &at).ok_or("no authoritative response book")?;
        let b = quote.authority;
        let bid = quote.touch(Side::Buy);
        let ask = quote.touch(Side::Sell);
        if bid.iter().chain(&ask).any(|(_,qty)| !qty.is_positive())
            || bid.as_ref().zip(ask.as_ref()).is_some_and(|((p,_),(q,_))| !q.sub(p).is_positive())
            || b.cut >= view.cut_u64()
        {
            return Err("unusable response book".into());
        }
        let limit = match self.limit.as_str() {
            "bid" => bid.as_ref().ok_or("no bid")?.0.clone(),
            "ask" => ask.as_ref().ok_or("no ask")?.0.clone(),
            fixed => number(fixed)?,
        };
        let tif = time_in_force(&self.condition)?;
        let crosses = if self.buy {
            ask.is_some_and(|(p,_)| !limit.sub(&p).is_negative())
        } else {
            bid.is_some_and(|(p,_)| !p.sub(&limit).is_negative())
        };
        let liquidity = if crosses {
            if self.rest_until_ns.is_some() {
                return Err("marketable order requested a resting observation".into());
            }
            Liquidity::Marketable
        } else {
            if tif != intake::order_wire::TimeInForce::GoodTillCanceled {
                return Err("nonmarketable immediate order cannot rest".into());
            }
            Liquidity::Resting {
                through_ns: self.rest_until_ns,
            }
        };
        let book_seq = Some(b.cut);
        Ok(Leg {
            liquidity,
            origin: self.origin.clone(),
            listing: scoped_key(listing.id()),
            side: if self.buy { Side::Buy } else { Side::Sell },
            limit,
            quantity,
            condition: self.condition.clone(),
            reduce_only: self.reduce_only,
            book_seq,
        })
    }
}

fn sequence(leg: &Leg, fills: &[Execution], end: u64) -> Result<Vec<Fill>, String> {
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
            Ok(Fill {
                quantity,
                price,
                elapsed_ns: at,
                role: if f.maker {
                    TermRole::Maker
                } else {
                    TermRole::Taker
                },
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

impl Design {
    fn compile(&self, view: &View, domain: &NativeDomain) -> Result<Vec<Kernel>, String> {
        if let Some(t) = &self.transport {
            t.check(self.horizon_ns)?;
        }
        if let Some(s)=&self.recovery_drift {
            let x=number(s)?;
            if self.transport.is_none() || x.is_negative() || x.sub(&Q::one()).is_positive(){return Err("invalid keeper transfer bound".into());}
        }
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
        self.baskets
            .iter()
            .map(|offer| {
                if offer.tag.is_empty() || !tags.insert(&offer.tag) {
                    return Err("ambiguous action tag".into());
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
                Ok(Kernel {
                    action: Basket {
                        tag: offer.tag.clone(),
                        legs,
                        outcomes,
                    },
                    given_row,
                })
            })
            .collect()
    }

    /// Every leg uses its native book lineage, including snapshots and
    /// intervening deltas. No evidence can be supplied by a different leg.
    pub(super) fn book_evidence(
        &self,
        view: &View,
        domain: &NativeDomain,
    ) -> Result<Vec<u64>, String> {
        let mut receipts = BTreeSet::new();
        for kernel in self.compile(view, domain)? {
            for leg in kernel.action.legs {
                let native = exact::name::Agreement::of(exact::name::Scoped::of(&leg.listing.0,&leg.listing.1));
                let at = view.current_utc().ok_or("no pricing time")?;
                let source = view.execution_book(&leg.origin,&native,&at).ok_or("missing response book")?;
                if let Some(m) = source.mirror {
                    for record in &m.records { receipts.insert(super::journal::ordinal(record)?); }
                }
                let book = source.authority;
                if Some(book.cut) != leg.book_seq || book.records.is_empty() {
                    return Err("missing original book evidence".into());
                }
                receipts.insert(book.cut);
                for r in &book.records {
                    receipts.insert(super::journal::ordinal(r)?);
                }
            }
        }
        Ok(receipts.into_iter().collect())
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
    let m = &assessment.issue().manifest;
    let Some(obs) = &m.observation else {
        return Ok(None);
    };
    let bytes = assessment
        .desk()
        .blob_store()
        .get_verified(&obs.plan_sha256)
        .map_err(|e| e.to_string())?;
    let Some(design) = Program::parse(&bytes)?.responses(&obs.role)? else {
        return Ok(None);
    };
    let kernels = design.compile(assessment.view(), &m.domain)?;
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
    Ok(Some(Responses {
        assessment,
        transfer: design.transport,
        recovery_drift: design.recovery_drift.as_deref().map(number).transpose()?,
        horizon_ns: design.horizon_ns,
        actions: kernels.into_iter().map(|k| k.action).collect(),
        laws,
    }))
}
