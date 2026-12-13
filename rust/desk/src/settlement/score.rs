//! Proper scores of the original native law. Indistinguishable settlement rows
//! are marginalized before scoring. Log loss is a rational enclosure;
//! an impossible observation has infinite loss rather than a clipped probability.
use exact::logarithm::{log_interval, LogInterval};
use exact::num::{PosQ, Q};
use exact::opt::Opt;
use latent::JointLaw;

#[derive(Clone, PartialEq, Eq)]
pub enum LogLoss {
    Infinite,
    Finite(LogInterval),
}

#[derive(Clone, PartialEq, Eq)]
pub struct Score {
    pub brier: Q,
    pub log_loss: LogLoss,
}

impl Score {
    fn categorical(law: &[Q], realized: usize, terms: u64) -> Self {
        let mut brier = Q::zero();
        for (i, p) in law.iter().enumerate() {
            let error = if i == realized {
                p.sub(&Q::one())
            } else {
                p.clone()
            };
            brier = brier.add(&error.mul(&error));
        }
        let log_loss = match log_interval(&law[realized], terms) {
            Opt::Some { value } => LogLoss::Finite(LogInterval {
                lower: value.upper.neg(),
                upper: value.lower.neg(),
            }),
            Opt::None => LogLoss::Infinite,
        };
        Self { brier, log_loss }
    }

    /// Binary Brier uses one coordinate, not twice the squared residual.
    pub fn binary(p: &Q, outcome: bool, terms: u64) -> Result<Self, String> {
        if p.is_negative() || Q::one().sub(p).is_negative() {
            return Err("not a probability".into());
        }
        let mut result =
            Self::categorical(&[Q::one().sub(p), p.clone()], usize::from(outcome), terms);
        result.brier = result.brier.over(
            exact::num::Sign::Pos,
            &PosQ::whole(exact::num::PosMag::after(&exact::num::Mag::one())),
        );
        Ok(result)
    }

    pub fn joint(law: &JointLaw, observed: &[Q], terms: u64) -> Result<Self, String> {
        Self::distribution(&law.domain.outcomes, &law.probabilities, observed, terms)
    }

    /// Apply the identical observation partition to every committed comparison
    /// law. A reference never sees a more informative settlement than the model.
    pub fn distribution(
        outcomes: &[Vec<Q>],
        probabilities: &[Q],
        observed: &[Q],
        terms: u64,
    ) -> Result<Self, String> {
        if observed.is_empty()
            || outcomes.len() != probabilities.len()
            || outcomes.iter().any(|row| row.len() != observed.len())
            || probabilities.iter().any(Q::is_negative)
            || probabilities.iter().fold(Q::zero(), |s, q| s.add(q)) != Q::one()
        {
            return Err("invalid joint score domain".into());
        }
        // Partition by the entire observed payout vector, not by unobservable
        // fallback stories which may have identical cash realizations.
        let key = |r: &[Q]| {
            r.iter()
                .map(proposer::q_to_ratio_string)
                .collect::<Vec<_>>()
        };
        let mut mass = std::collections::BTreeMap::new();
        for (row, p) in outcomes.iter().zip(probabilities) {
            let entry = mass.entry(key(row)).or_insert_with(Q::zero);
            *entry = entry.add(p);
        }
        let realized = key(observed);
        let i = mass
            .keys()
            .position(|k| *k == realized)
            .ok_or("settled vector absent from joint domain")?;
        Ok(Self::categorical(
            &mass.into_values().collect::<Vec<_>>(),
            i,
            terms,
        ))
    }
}
