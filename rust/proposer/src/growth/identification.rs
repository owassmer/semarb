//! Partial identification at one precommitted horizon. The event is the
//! conjunction of execution, usable proceeds by that horizon, and net wealth
//! at least `success`. No independence assumption and no nominal path weights.
//! All other outcomes, including censored paths, must support `failure` after
//! reserving every unpaid liability. That reserve is not a release receipt.
//!
//! This proposes a conditional comparison. The caller binds the physical
//! event, funding, costs, observation protocol and transport of the mass floor.
//! No probability, threshold or comparison here grants authority.
use crate::qmath::{q_div, q_gt, q_lt, verdict_to_result, ProposerError};
use exact::logarithm::{log_interval, LogInterval};
use exact::num::Q;
use exact::opt::Opt;
use exact::sparse::{check_sparse_lp, SparseCoefficient, SparseMatrix};

type Result<T> = std::result::Result<T, ProposerError>;

/// Levels, not P&L. Same opening portfolio, numeraire and elapsed time on
/// both arms. `hold` is an upper bound; both event levels are lower bounds.
#[derive(Clone, PartialEq, Eq)]
pub struct Horizon {
    pub opening: Q,
    pub hold: Q,
    pub success: Q,
    pub failure: Q,
    pub elapsed: Q,
    pub terms: u64,
}

/// A cut is strict: None means every mass suffices; Some(1) means none
/// suffices. The bracket is for the two-level envelope ONLY. Better actual
/// outcomes can win with a smaller mass, even with no execution at all.
pub struct Frontier {
    pub necessary: Option<Q>,
    pub required: Option<Q>,
    failure: Q,
    success: Q,
    hurdle: Q,
}

#[derive(Clone, PartialEq, Eq)]
pub struct Bound {
    pub rate_lower: Q,
    pub hurdle: Q,
    pub strict: bool,
}

fn invalid(message: &str) -> ProposerError {
    ProposerError::InvalidInput(message.into())
}

// Largest adverse mass: f + p(s-f) <= h, 0 <= p <= 1, f <= s.
fn cut(f: &Q, s: &Q, h: &Q) -> Result<Option<Q>> {
    if q_gt(f, h) {
        Ok(None)
    } else if !q_gt(s, h) {
        Ok(Some(Q::one()))
    } else {
        Ok(Some(q_div(&h.sub(f), &s.sub(f))?))
    }
}

impl Horizon {
    fn rate(&self, wealth: &Q) -> Result<LogInterval> {
        let Opt::Some { value } = log_interval(&q_div(wealth, &self.opening)?, self.terms) else {
            return Err(invalid("nonpositive spendable wealth"));
        };
        Ok(LogInterval {
            lower: q_div(&value.lower, &self.elapsed)?,
            upper: q_div(&value.upper, &self.elapsed)?,
        })
    }

    pub fn frontier(&self) -> Result<Frontier> {
        if !self.elapsed.is_positive()
            || !self.opening.is_positive()
            || q_lt(&self.success, &self.failure)
        {
            return Err(invalid("invalid common horizon or ordered event levels"));
        }
        let h = self.rate(&self.hold)?;
        let f = self.rate(&self.failure)?;
        let s = self.rate(&self.success)?;
        // Intersect with known monotonicity; adjacent dyadic brackets can
        // overlap. No division by the width of a flat payoff.
        let success = s.lower.max(&f.lower);
        let hurdle = h.upper.max(&Q::zero());
        Ok(Frontier {
            necessary: cut(&f.upper.min(&s.upper), &s.upper, &h.lower.max(&Q::zero()))?,
            required: cut(&f.lower, &success, &hurdle)?,
            failure: f.lower,
            success,
            hurdle,
        })
    }
}

impl Frontier {
    /// Minimize the lower log rate over every law with success mass >= p.
    /// Columns are success, complement and excess mass. The least favorable
    /// law (p,1-p,0) and the supporting affine price are checked together in
    /// `exact`; a tie never beats hold. Recompute from the bound Horizon,
    /// not a serialized claim about the cut.
    pub fn at(&self, mass: &Q) -> Result<Bound> {
        if mass.is_negative() || q_gt(mass, &Q::one()) {
            return Err(invalid("event mass outside [0,1]"));
        }
        let matrix = SparseMatrix {
            rows: 2,
            columns: 3,
            coefficients: [
                (0, 0, Q::one()),
                (0, 1, Q::one()),
                (1, 0, Q::one()),
                (1, 2, Q::one().neg()),
            ]
            .into_iter()
            .map(|(row, column, value)| SparseCoefficient { row, column, value })
            .collect(),
        };
        let checked = verdict_to_result(check_sparse_lp(
            &matrix,
            &[Q::one(), mass.clone()],
            &[self.success.clone(), self.failure.clone(), Q::zero()],
            &[mass.clone(), Q::one().sub(mass), Q::zero()],
            &[self.failure.clone(), self.success.sub(&self.failure)],
        ))?;
        let strict = q_gt(&checked.dual_objective, &self.hurdle);
        if !checked.gap.is_zero() || strict != self.required.as_ref().is_none_or(|p| q_gt(mass, p))
        {
            return Err(ProposerError::VerificationFailed(
                "inconsistent event frontier".into(),
            ));
        }
        Ok(Bound {
            rate_lower: checked.dual_objective,
            hurdle: self.hurdle.clone(),
            strict,
        })
    }
}
