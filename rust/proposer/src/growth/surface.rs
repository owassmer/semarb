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
}
