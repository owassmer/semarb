//! Issue, train and replay the same question about an order. A payment
//! describes the claim even when none of the order traded. The observation
//! and intervention are frozen together before seeing either answer.
use super::credal::{JointRead, OrderRef};
use crate::markout::{Action, ActionId, Source};
use exact::{
    num::{Mag, PosMag, Sign, Q},
    schema::Side,
};
use intake::{forecast::number as parse_ratio, order_wire::format_ratio};
use latent::world::{
    Award, Basis as WorldBasis, Epistemic, Intervention, MarginalAnchor, Native, Observation,
    OrderContext, Trainer,
};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, io::Write, sync::Arc};
use view::Key;

pub mod calibration;
pub mod direct;
pub mod grids;
pub mod joint;
pub mod reader;
pub mod sample;

/// A delivery's first final grade is the one that could have entered
/// training. Repeating that price does not repair a subsequent dispute.
#[derive(Default)]
pub struct Finals {
    accepted: BTreeMap<Key, u64>,
    pub disputes: Arc<Disputes>,
}

/// Immutable receipt-local exclusions for coefficients frozen earlier.
/// The live decision can observe a dispute before the spool has caught up.
#[derive(Clone, Default)]
pub struct Disputes(BTreeMap<Key, (u64, u64)>);

impl Disputes {
    pub fn affects(&self, cut: u64) -> bool {
        self.0.values().any(|&(first, at)| first <= cut && cut < at)
    }

    fn disputed(&self, support: &std::collections::BTreeSet<Key>) -> bool {
        self.0.keys().any(|key| support.contains(key))
    }
}

impl Finals {
    pub fn advance(&mut self, view: &view::View, t: &view::Transition) -> Vec<(Key, u64)> {
        let mut withdrawn = Vec::new();
        for event in t.events() {
            if let view::Event::Determination { listing, .. }
            | view::Event::SettlementFinalized { listing } = event
            {
                let Some(fix) = view.payout_fix(listing) else {
                    continue;
                };
                let key = view::scoped_key(listing.id());
                if fix.disputed {
                    if let Some(first) = self.accepted.remove(&key) {
                        Arc::make_mut(&mut self.disputes)
                            .0
                            .insert(key.clone(), (first, t.cut));
                        withdrawn.push((key, first));
                    }
                } else if !fix.preliminary {
                    self.accepted.entry(key).or_insert(t.cut);
                }
            }
        }
        withdrawn
    }
}

pub type Digest = [u8; 32];
pub const CELLS: [(bool, bool); 4] = [(true, true), (true, false), (false, true), (false, false)];

/// A hypothetical trade through a price, a displayed book and a keeper
/// report make distinct statements about execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Basis {
    Displayed,
    TradedThrough,
    Venue,
}

/// Serialized exact order-relative execution coordinates attached to `Subject` (Pillar 3).
#[derive(Clone, Copy, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExecutionContext {
    pub has_same_touch: bool,
    pub has_opp_touch: bool,
    pub has_full_depth: bool,
    pub limit_vs_same_touch_ticks: f32,
    pub limit_vs_opp_touch_ticks: f32,
    pub queue_ahead_qty: f32,
    pub queue_ahead_ratio: f32,
    pub executable_opp_qty: f32,
    pub executable_ratio: f32,
    pub order_vs_touch_ratio: f32,
    pub order_vs_flow_ratio: f32,
}

impl From<OrderContext> for ExecutionContext {
    fn from(c: OrderContext) -> Self {
        Self {
            has_same_touch: c.has_same_touch,
            has_opp_touch: c.has_opp_touch,
            has_full_depth: c.has_full_depth,
            limit_vs_same_touch_ticks: c.limit_vs_same_touch_ticks,
            limit_vs_opp_touch_ticks: c.limit_vs_opp_touch_ticks,
            queue_ahead_qty: c.queue_ahead_qty,
            queue_ahead_ratio: c.queue_ahead_ratio,
            executable_opp_qty: c.executable_opp_qty,
            executable_ratio: c.executable_ratio,
            order_vs_touch_ratio: c.order_vs_touch_ratio,
            order_vs_flow_ratio: c.order_vs_flow_ratio,
        }
    }
}

impl From<ExecutionContext> for OrderContext {
    fn from(c: ExecutionContext) -> Self {
        Self {
            has_same_touch: c.has_same_touch,
            has_opp_touch: c.has_opp_touch,
            has_full_depth: c.has_full_depth,
            limit_vs_same_touch_ticks: c.limit_vs_same_touch_ticks,
            limit_vs_opp_touch_ticks: c.limit_vs_opp_touch_ticks,
            queue_ahead_qty: c.queue_ahead_qty,
            queue_ahead_ratio: c.queue_ahead_ratio,
            executable_opp_qty: c.executable_opp_qty,
            executable_ratio: c.executable_ratio,
            order_vs_touch_ratio: c.order_vs_touch_ratio,
            order_vs_flow_ratio: c.order_vs_flow_ratio,
        }
    }
}

/// Serialized out-of-support epistemic novelty coordinates persisted on every `Issue` (Pillar 6).
#[derive(Clone, Copy, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EpistemicRecord {
    pub mahalanobis_z: f32,
    pub recall_max_sim: f32,
    pub head_tv_spread: f32,
    pub missing_sources: u32,
}

impl From<Epistemic> for EpistemicRecord {
    fn from(e: Epistemic) -> Self {
        Self {
            mahalanobis_z: e.mahalanobis_z,
            recall_max_sim: e.recall_max_sim,
            head_tv_spread: e.head_tv_spread,
            missing_sources: e.missing_sources,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Subject {
    pub action_id: ActionId,
    pub origin: String,
    pub listing: Key,
    pub book: u64,
    pub buy: bool,
    pub immediate: bool,
    pub post_only: bool,
    pub limit: String,
    pub quantity: String,
    pub arrival_ns: Option<u64>,
    pub horizon_ns: u64,
    pub basis: Basis,
    pub one_in: u64,
    #[serde(default)]
    pub context: Option<ExecutionContext>,
    /// Strictly ex-ante scheduled time-to-expiry at issuance (`None` if unscheduled or early-closable),
    /// used by `Calibration` to isolate fast 5m/15m/1h martingales from long-dated contracts.
    #[serde(default)]
    pub ex_ante_tte_ns: Option<u64>,
}

impl Subject {
    pub fn of(action: &Action, horizon_ns: u64) -> Result<Self, String> {
        Self::of_with_context(action, horizon_ns, None)
    }

    pub fn with_ex_ante_tte(mut self, ex_ante_tte_ns: Option<u64>) -> Self {
        self.ex_ante_tte_ns = ex_ante_tte_ns;
        self
    }

    pub fn of_with_context(
        action: &Action,
        horizon_ns: u64,
        context: Option<OrderContext>,
    ) -> Result<Self, String> {
        if action.horizons.binary_search(&horizon_ns).is_err() {
            return Err("joint query outside registered horizons".into());
        }
        let immediate = action.mode.immediate();
        let basis = match &action.source {
            Source::Own { .. } => Basis::Venue,
            Source::Counterfactual | Source::CounterfactualJoint { .. } if immediate => {
                Basis::Displayed
            }
            Source::Counterfactual | Source::CounterfactualJoint { .. } => Basis::TradedThrough,
        };
        Ok(Self {
            action_id: action.id(),
            origin: action.origin.clone(),
            listing: action.listing.clone(),
            book: action.book_seq,
            buy: action.side == Side::Buy,
            immediate,
            post_only: action.mode.post_only,
            limit: format_ratio(&action.limit),
            quantity: format_ratio(&action.quantity),
            arrival_ns: action.arrival_ns,
            horizon_ns,
            basis,
            one_in: action.one_in,
            context: context.map(ExecutionContext::from),
            ex_ante_tte_ns: None,
        })
    }

    /// Funding identity is chosen by the consumer after model evaluation.
    pub fn order(&self) -> Result<OrderRef, String> {
        let limit = parse_ratio(&self.limit)?;
        let quantity = parse_ratio(&self.quantity)?;
        if self.origin.is_empty()
            || self.listing.0.is_empty()
            || self.listing.1.is_empty()
            || self.immediate && self.post_only
            || self.one_in == 0
            || self.horizon_ns == 0
            || !quantity.is_positive()
            || format_ratio(&limit) != self.limit
            || format_ratio(&quantity) != self.quantity
            || matches!(self.basis, Basis::Displayed) && !self.immediate
            || matches!(self.basis, Basis::TradedThrough) && self.immediate
        {
            return Err("invalid public joint intervention".into());
        }
        Ok(OrderRef {
            solicitation: None,
            origin: self.origin.clone(),
            account: None,
            closing: false,
            listing: self.listing.clone(),
            buy: self.buy,
            immediate: self.immediate,
            post_only: self.post_only,
            limit,
            quantity,
        })
    }

    fn awards(&self) -> Result<[Award; 4], String> {
        let order = self.order()?;
        let flag = |yes: bool| Q::from_u64(u64::from(yes));
        let world_basis = match self.basis {
            Basis::Displayed => WorldBasis::Displayed,
            Basis::TradedThrough => WorldBasis::TradedThrough,
            Basis::Venue => WorldBasis::Venue,
        };
        let ctx: OrderContext = match self.context {
            Some(c) => c.into(),
            None => OrderContext::default(),
        };
        let intervention = Intervention {
            side: if self.buy { Side::Buy } else { Side::Sell },
            price: order.limit.clone(),
            quantity: order.quantity.clone(),
            arrival_ns: self.arrival_ns,
            immediate: self.immediate,
            post_only: self.post_only,
            basis: world_basis,
            one_in: self.one_in,
            context: ctx,
        };
        let mut terms = vec![
            flag(self.buy),
            flag(self.immediate),
            flag(self.post_only),
            order.limit,
            order.quantity,
            flag(self.arrival_ns.is_some()),
            match self.arrival_ns {
                Some(delay) => Q::from_u64(delay),
                None => Q::zero(),
            },
            Q::from_u64(self.horizon_ns),
            flag(self.basis == Basis::Displayed),
            flag(self.basis == Basis::TradedThrough),
            flag(self.basis == Basis::Venue),
        ];
        // A distinct joint feature allows an adverse selection interaction
        // even with no separable effect of either marginal, while `MarginalAnchor`
        // decomposes log P(whole, paid) = log P_fill^surv + log P_settle^anc + psi_theta - log Z.
        Ok(CELLS.map(|(whole, paid)| {
            let n = terms.len();
            terms.extend([flag(whole), flag(paid), flag(whole && paid)]);
            let award = Award {
                amount: None,
                due_after_ns: None,
                asset_matches_quote: false,
                terms: terms.clone(),
                marginal: Some(MarginalAnchor::OrderPayoff {
                    intervention: intervention.clone(),
                    horizon_ns: self.horizon_ns,
                    whole,
                    paid,
                }),
            };
            terms.truncate(n);
            award
        }))
    }
}

/// Enumerate *outcomes*, never independent probabilities. The network
/// scores each entire alternative once with one softmax over the domain.
pub fn domain(scope: &[Arc<Observation>], orders: &[Subject]) -> Result<Native, String> {
    if scope.is_empty() || scope.len() != orders.len() {
        return Err("joint intervention scope mismatch".into());
    }
    let mut outcomes = vec![Vec::new()];
    for (observation, order) in scope.iter().zip(orders) {
        if observation.origin != order.origin
            || observation.listing != order.listing
            || observation.book_seq != Some(order.book)
        {
            return Err("intervention differs from its issue observation".into());
        }
        let awards = order.awards()?;
        let mut next = Vec::new();
        next.try_reserve_exact(
            outcomes
                .len()
                .checked_mul(awards.len())
                .ok_or("joint support overflow")?,
        )
        .map_err(|e| e.to_string())?;
        for prefix in outcomes {
            for award in &awards {
                let mut row = prefix.clone();
                row.push(award.clone());
                next.push(row);
            }
        }
        outcomes = next;
    }
    let result = Native {
        scope: scope.to_vec(),
        outcomes,
    };
    result.cut()?;
    Ok(result)
}

/// Convert each IEEE binary32 softmax result to an integer in common
/// units of 2^-149, then normalize *once*. No rounding residue is assigned
/// to a distinguished cell and subnormal mass survives.
pub fn normalized(probabilities: &[f32]) -> Result<Vec<Q>, String> {
    let mut weights = Vec::with_capacity(probabilities.len());
    let mut total = Mag::from_u64(0);
    for &p in probabilities {
        if !(0.0..=1.0).contains(&p) {
            return Err("invalid native event probability".into());
        }
        let bits = p.to_bits();
        // classified(wire_fact): IEEE binary32 has 23 explicit significand bits.
        let exponent = (bits >> 23) & 255;
        let fraction = bits & ((1 << 23) - 1);
        let (significand, shift) = match exponent {
            0 => (fraction, 0),
            e => (fraction | (1 << 23), e - 1),
        };
        let factor = Mag::from_u128(1u128.checked_shl(shift).ok_or("invalid binary scale")?);
        let weight = Mag::from_u64(u64::from(significand)).mul(&factor);
        total = total.add(&weight);
        weights.push(weight);
    }
    let denom = PosMag::from_mag(total).ok_or("zero mass across joint support")?;
    Ok(weights
        .into_iter()
        .map(|w| Q::from_ratio(Sign::Pos, w, denom.clone()))
        .collect())
}

#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Model {
    pub tape: Digest,
    pub trained_through: u64,
    pub weights_sha256: Digest,
    pub prior_sha256: Option<Digest>,
    #[serde(default)]
    pub max_maturity_wall_ns: Option<u64>,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Issue {
    pub monotonic_ns: u64,
    #[serde(default)]
    pub wall_ns: Option<u64>,
    pub evidence: u64,
    pub chain: Digest,
    pub model: Model,
    pub orders: Vec<Subject>,
    pub cells: Vec<(Vec<(bool, bool)>, String)>,
    pub lineage: Vec<Vec<Digest>>,
    pub missing_sources: Vec<usize>,
    #[serde(default)]
    pub epistemic: Option<EpistemicRecord>,
}

impl Issue {
    pub fn predict(
        trainer: &Trainer,
        model: &Model,
        chain: Digest,
        scope: &[Arc<Observation>],
        orders: Vec<Subject>,
    ) -> Result<Self, String> {
        let question = domain(scope, &orders)?;
        let evidence = question.cut()?;
        let same_tape = scope[0].tape == model.tape || scope[0].tape == [0; 32];
        let causal_ok = if same_tape {
            evidence > model.trained_through
                && trainer.lineage().through == Some(model.trained_through)
        } else {
            model
                .max_maturity_wall_ns
                .is_some_and(|max_wall| scope[0].at.wall_ns > max_wall)
                && trainer.lineage().max_maturity_wall_ns == model.max_maturity_wall_ns
        };
        if !causal_ok {
            return Err("joint read overlaps training or has foreign weights".into());
        }
        let (probs, epistemic) = trainer.distribution_with_epistemic(&question)?;
        let masses = normalized(&probs)?;
        if masses.len() != question.outcomes.len() {
            return Err("native score count differs from support".into());
        }
        let cells = masses
            .into_iter()
            .enumerate()
            .map(|(mut index, p)| {
                let mut outcome = Vec::with_capacity(orders.len());
                for _ in &orders {
                    outcome.push(CELLS[index % CELLS.len()]);
                    index /= CELLS.len();
                }
                outcome.reverse();
                (outcome, format_ratio(&p))
            })
            .collect();
        Ok(Self {
            monotonic_ns: scope[0].at.monotonic_ns,
            wall_ns: Some(scope[0].at.wall_ns),
            evidence,
            chain,
            model: model.clone(),
            orders,
            cells,
            lineage: scope
                .iter()
                .map(|o| o.sources.iter().map(|s| s.key).collect())
                .collect(),
            missing_sources: scope.iter().map(|o| o.missing_sources).collect(),
            epistemic: Some(EpistemicRecord::from(epistemic)),
        })
    }

    pub fn read(&self, radius: Q) -> Result<JointRead, String> {
        let cross_tape_future = match (self.wall_ns, self.model.max_maturity_wall_ns) {
            (Some(w), Some(max_w)) => w > max_w,
            (Some(_), None) | (None, Some(_)) | (None, None) => false,
        };
        if (self.evidence <= self.model.trained_through && !cross_tape_future)
            || self.model.weights_sha256 == [0; 32]
            || self.chain == [0; 32]
            || self.orders.iter().any(|s| s.book > self.evidence)
            || self.orders.len() != self.lineage.len()
            || self.orders.len() != self.missing_sources.len()
        {
            return Err("invalid issue frontier or source scope".into());
        }
        let read = JointRead {
            cut: self.evidence,
            orders: self
                .orders
                .iter()
                .map(Subject::order)
                .collect::<Result<_, _>>()?,
            cells: self
                .cells
                .iter()
                .map(|(bits, mass)| {
                    let p = parse_ratio(mass)?;
                    if format_ratio(&p) != *mass {
                        return Err("noncanonical joint probability".to_string());
                    }
                    Ok((bits.clone(), p))
                })
                .collect::<Result<_, String>>()?,
            radius,
        };
        read.validate()?;
        Ok(read)
    }
}

/// The same length-framed spool carries named scalar questions and native
/// joint ones. Its order is the order of publication, independent of cut.
pub fn append(writer: &mut impl Write, row: &impl Serialize) -> Result<(), String> {
    let data = serde_json::to_vec(row).map_err(|e| e.to_string())?;
    let len = u64::try_from(data.len()).map_err(|_| "oversized forecast")?;
    writer
        .write_all(&len.to_le_bytes())
        .and_then(|()| writer.write_all(&data))
        .map_err(|e| e.to_string())
}

/// Corrections name the original settlement notice. A single notice can
/// resolve many interventions and remains one determination for inference.
#[derive(Clone, Serialize, Deserialize)]
#[serde(tag = "kind", content = "body", deny_unknown_fields)]
pub enum Publication {
    #[serde(rename = "whole_paid")]
    Issue(Issue),
    #[serde(rename = "whole_paid.outcome")]
    Outcome {
        evidence: u64,
        action: ActionId,
        horizon_ns: u64,
        fill: Digest,
        settlement: Digest,
        whole: bool,
        paid: bool,
    },
    #[serde(rename = "whole_paid.censored")]
    Censored {
        evidence: u64,
        action: ActionId,
        horizon_ns: u64,
        label: Digest,
    },
    /// A final award in the frozen training prefix was withdrawn.
    #[serde(rename = "whole_paid.invalidate")]
    Invalidate {
        evidence: u64,
        model: Model,
        claim: Key,
        first: u64,
    },
    #[serde(rename = "whole_paid.retract")]
    Retract { evidence: u64, settlement: Digest },
}

impl Publication {
    pub fn evidence(&self) -> u64 {
        match self {
            Self::Issue(issue) => issue.evidence,
            Self::Outcome { evidence, .. }
            | Self::Censored { evidence, .. }
            | Self::Invalidate { evidence, .. }
            | Self::Retract { evidence, .. } => *evidence,
        }
    }
}

#[cfg(test)]
mod tests;
