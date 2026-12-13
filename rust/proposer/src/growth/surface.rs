//! Inverse spendable growth on one physical clock. For ordered credits
//! 0 = c₀ < ... < cₙ, the realized log contrast is the unresolved contrast
//! plus the successive log increments for every cleared threshold. No
//! independence between grade, fill and usable recovery is required.
use crate::qmath::{q_cmp, q_div, ProposerError};
use exact::logarithm::{log_interval, LogInterval};
use exact::num::Q;
use exact::opt::Opt;

mod hull;
pub use hull::{Boundary, CompletionCut, PaidPrefix};

type Result<T> = std::result::Result<T, ProposerError>;

#[derive(Clone, PartialEq, Eq)]
pub struct CreditStep {
    pub credit: Q,
    /// Multiply by Pr(recovered credit ≥ credit by the specified horizon).
    pub increment: LogInterval,
    /// Break-even joint mass if this is the only credited event, and
    /// failure consumes the entire debit. Strict improvement requires more.
    pub boundary: Option<(Q, Q)>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct Surface {
    pub deficit: LogInterval,
    pub steps: Vec<CreditStep>,
}

/// Invert the rank evidence after charging an adverse contamination
/// budget and allowing completion to select the worst grades first.
pub enum RankRequirement {
    BaseSuffices,
    StrictlyAbove(LogInterval),
    NoHigherCredit,
}

fn log_ratio(a: &Q, b: &Q) -> Result<LogInterval> {
    let ratio = q_div(a, b)?;
    if ratio == Q::one() {
        return Ok(LogInterval {
            lower: Q::zero(),
            upper: Q::zero(),
        });
    }
    let mut terms = 12u64;
    loop {
        let Opt::Some { value } = log_interval(&ratio, terms) else {
            return Err(ProposerError::InvalidInput("undefined log contrast".into()));
        };
        if value.lower.is_positive() {
            return Ok(value);
        }
        terms = terms.checked_mul(2).ok_or_else(|| {
            ProposerError::InvalidInput("log enclosure exhausted its term counter".into())
        })?;
    }
}

impl Surface {
    pub fn price(opening: &Q, debit: &Q, displacement: &Q, credits: &[Q]) -> Result<Self> {
        let low = opening.sub(debit);
        if !low.is_positive()
            || debit.is_negative()
            || displacement.is_negative()
            || credits.is_empty()
            || credits.iter().any(Q::is_negative)
        {
            return Err(ProposerError::InvalidInput(
                "need a positive unresolved balance and nonnegative debit, displacement and credits".into(),
            ));
        }
        let target = opening.add(displacement);
        let deficit = log_ratio(&target, &low)?;
        let mut levels = credits.to_vec();
        levels.sort_by(q_cmp);
        levels.dedup();
        let mut prior = low.clone();
        let mut steps = Vec::new();
        for credit in levels.into_iter().filter(Q::is_positive) {
            let high = low.add(&credit);
            let increment = log_ratio(&high, &prior)?;
            let boundary = if q_cmp(&high, &target).is_gt() {
                let gain = log_ratio(&high, &low)?;
                Some((
                    q_div(&deficit.lower, &gain.upper)?,
                    q_div(&deficit.upper, &gain.lower)?,
                ))
            } else {
                None
            };
            steps.push(CreditStep {
                credit,
                increment,
                boundary,
            });
            prior = high;
        }
        Ok(Self { deficit, steps })
    }

    /// Exact lower and upper for specified joint tail masses. With lower
    /// floors alone only the lower endpoint has the stated guarantee.
    pub fn rate(&self, tails: &[Q], seconds: &Q) -> Result<LogInterval> {
        if tails.len() != self.steps.len() || !seconds.is_positive() {
            return Err(ProposerError::InvalidInput(
                "foreign recovery law or clock".into(),
            ));
        }
        let mut previous = &Q::one();
        let mut lower = self.deficit.upper.neg();
        let mut upper = self.deficit.lower.neg();
        for (step, mass) in self.steps.iter().zip(tails) {
            if mass.is_negative() || q_cmp(mass, previous).is_gt() {
                return Err(ProposerError::InvalidInput(
                    "inconsistent joint credit tails".into(),
                ));
            }
            lower = lower.add(&mass.mul(&step.increment.lower));
            upper = upper.add(&mass.mul(&step.increment.upper));
            previous = mass;
        }
        Ok(LogInterval {
            lower: q_div(&lower, seconds)?,
            upper: q_div(&upper, seconds)?,
        })
    }

    /// The payment event can select the lowest credits first. This
    /// simultaneously attains all the Fréchet lower bounds because the
    /// credit events are nested. There is no independence assumption.
    pub fn adverse_rate(
        &self, tails: &[Q], completion: &Q, seconds: &Q,
    ) -> Result<LogInterval> {
        if completion.is_negative() || q_cmp(completion, &Q::one()).is_gt() {
            return Err(ProposerError::InvalidInput("completion outside [0,1]".into()));
        }
        let mut previous = &Q::one();
        let mut paid = Vec::with_capacity(tails.len());
        for t in tails {
            if t.is_negative() || q_cmp(t, previous).is_gt() {
                return Err(ProposerError::InvalidInput("inconsistent settlement tails".into()));
            }
            paid.push(t.add(completion).sub(&Q::one()).max(&Q::zero()));
            previous = t;
        }
        self.rate(&paid, seconds)
    }

    /// Minimum ordinary credit M, a higher target H, ordinary fraction v
    /// reaching H, adversarial contamination e and completion floor m.
    /// Then the tight paid tails are [m-e]+ and [m+(1-e)v-1]+.
    /// The credited completion may otherwise have arbitrary dependence
    /// on the settlement. A threshold at or above one is unattainable.
    pub fn rank_requirement(
        &self, minimum: &Q, target: &Q, contamination: &Q, completion: &Q,
    ) -> Result<RankRequirement> {
        let level = |x:&Q| x.is_zero() || self.steps.iter().any(|s| s.credit == *x);
        if !level(minimum) || !level(target) || q_cmp(minimum,target).is_gt()
            || [contamination,completion].iter().any(|x| x.is_negative() || q_cmp(x,&Q::one()).is_gt()) {
            return Err(ProposerError::InvalidInput("foreign rank or completion coordinate".into()));
        }
        let zero = LogInterval {lower: Q::zero(), upper: Q::zero()};
        let mut floor = zero.clone();
        let mut extra = zero;
        for step in self.steps.iter().take_while(|s| !q_cmp(&s.credit,target).is_gt()) {
            let part = if q_cmp(&step.credit,minimum).is_gt() { &mut extra } else { &mut floor };
            part.lower = part.lower.add(&step.increment.lower);
            part.upper = part.upper.add(&step.increment.upper);
        }
        let base_paid = completion.sub(contamination).max(&Q::zero());
        let low = self.deficit.lower.sub(&floor.upper.mul(&base_paid));
        let high = self.deficit.upper.sub(&floor.lower.mul(&base_paid));
        if high.is_negative() {
            return Ok(RankRequirement::BaseSuffices);
        }
        let clean = Q::one().sub(contamination);
        if clean.is_zero() || extra.lower.is_zero() {
            return Ok(RankRequirement::NoHigherCredit);
        }
        let boundary = |need:&Q, gain:&Q| {
            q_div(&Q::one().sub(completion).add(&q_div(need,gain)?), &clean)
        };
        let lower = if low.is_negative() { Q::zero() } else { boundary(&low,&extra.upper)? };
        Ok(RankRequirement::StrictlyAbove(LogInterval {
            lower, upper: boundary(&high,&extra.lower)?,
        }))
    }
}
