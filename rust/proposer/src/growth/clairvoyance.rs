//! Sharp upper price of perfect information on a *given* menu when only
//! the common settlement marginal is fixed (or lies in a convex hull).
//! Payoffs are changes vs hold, in a single additive unit. Each action has
//! a zero-change path for each grade. Counterfactual action outcomes are
//! unrestricted within grade. This is not a license to trade the model.
//!
//! Let a clairvoyant choose one maximizing action a, or hold. Raise that
//! action to its grade maximum and lower all others to their minima. The
//! clairvoyant gains the full increase; any fixed action gains at most
//! that increase, so the information premium cannot fall. Thus only one
//! variable per (grade, positive winner) is needed, NOT the product of all
//! execution supports. Conversely these simultaneous assignments realize
//! every LP allocation; on residual mass all actions take their minima.
//! Deduct the best unconditional action under the SAME coupling.
use crate::{
    qmath::{q_dot, ProposerError},
    sparse_portfolio::solve_with_slack_basis,
};
use exact::{
    growth_certificate::probability_law,
    num::Q,
    sparse::{SparseCoefficient, SparseMatrix},
};

pub struct Premium {
    pub upper: Q,
    pub mixture: Vec<Q>,
    pub committed: Q,
    /// (grade, action, unconditional probability), omitted winners have zero mass.
    pub winners: Vec<(usize, usize, Q)>,
    /// Lower bound on the minimization objective (= minus premium).
    pub dual: Vec<Q>,
}

/// Rows of `paths` are actions, columns settlement grades. Each entry
/// contains every supplied change conditional on this action and grade.
/// Holding (zero in every state) is always available in addition.
pub fn maximum_premium(
    paths: &[Vec<Vec<Q>>],
    marginals: &[Vec<Q>],
) -> Result<Premium, ProposerError> {
    let error = || {
        ProposerError::InvalidInput("incomplete clairvoyance domain or missing zero path".into())
    };
    let grades = marginals.first().ok_or_else(error)?.len();
    if grades == 0
        || paths.is_empty()
        || marginals
            .iter()
            .any(|m| m.len() != grades || !probability_law(m))
    {
        return Err(error());
    }
    let mut winners = Vec::new();
    let mut minima = Vec::new();
    for (a, by_grade) in paths.iter().enumerate() {
        if by_grade.len() != grades {
            return Err(error());
        }
        let mut lows = Vec::new();
        for (g, changes) in by_grade.iter().enumerate() {
            if !changes.iter().any(Q::is_zero) {
                return Err(error());
            }
            let low = changes.iter().fold(Q::zero(), |q, x| q.min(x));
            let high = changes.iter().fold(Q::zero(), |q, x| q.max(x));
            if high.is_positive() {
                winners.push((g, a, high));
            }
            lows.push(low);
        }
        minima.push(lows);
    }
    // All bounds nonnegative: mix weights sum to <=1. The remaining
    // constraints and objective are homogeneous; a positive optimum must
    // exhaust the unit mass. At zero, the null execution law attains zero.
    let rows = 1 + grades + paths.len();
    let native = 1 + marginals.len() + winners.len();
    let columns = native + rows;
    let mut b = vec![Q::zero(); rows];
    b[0] = Q::one();
    let mut c = vec![Q::zero(); columns];
    c[0] = Q::one();
    let mut coefficients = Vec::new();
    let mut add = |row, column, value: Q| {
        if !value.is_zero() {
            coefficients.push(SparseCoefficient { row, column, value });
        }
    };
    for (h, m) in marginals.iter().enumerate() {
        add(0, h + 1, Q::one());
        for (g, mass) in m.iter().enumerate() {
            add(1 + g, h + 1, mass.neg());
        }
        for (a, low) in minima.iter().enumerate() {
            add(1 + grades + a, h + 1, q_dot(m, low)?);
        }
    }
    for a in 0..paths.len() {
        add(1 + grades + a, 0, Q::one().neg());
    }
    for (j, (g, a, high)) in winners.iter().enumerate() {
        let col = 1 + marginals.len() + j;
        add(1 + g, col, Q::one());
        add(1 + grades + a, col, high.sub(&minima[*a][*g]));
        c[col] = high.neg();
    }
    for row in 0..rows {
        add(row, native + row, Q::one());
    }
    coefficients.sort_unstable_by_key(|x| (x.row, x.column));
    let s = solve_with_slack_basis(
        &SparseMatrix {
            rows,
            columns,
            coefficients,
        },
        &b,
        &c,
        native,
    )?;
    let mut mixture = s.primal[1..=marginals.len()].to_vec();
    if !probability_law(&mixture) {
        if !s.objective.is_zero() {
            return Err(error());
        }
        mixture.fill(Q::zero());
        mixture[0] = Q::one();
        return Ok(Premium {
            upper: Q::zero(),
            mixture,
            committed: Q::zero(),
            winners: Vec::new(),
            dual: s.dual,
        });
    }
    let winners = winners
        .into_iter()
        .zip(&s.primal[1 + marginals.len()..native])
        .filter(|(_, p)| p.is_positive())
        .map(|((g, a, _), p)| (g, a, p.clone()))
        .collect();
    Ok(Premium {
        upper: s.objective.neg(),
        mixture,
        committed: s.primal[0].clone(),
        winners,
        dual: s.dual,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::{
        decimal::{read, Exponents},
        num::{PosMag, Sign},
    };
    #[test]
    fn already_profitable_without_a_signal_is_not_information() {
        // Retained Kalshi partial: stake $5.3924, gross upside $4.9776.
        // Use the recorded size and price in two constructed extremal laws.
        let raw = include_str!(
            "../../../../tests/fixtures/exchange_truth/kalshi_order_canceled_partial.json"
        );
        let field = |name: &str| {
            let key = format!("\"{name}\": \"");
            let s = raw.split_once(&key).unwrap().1.split_once('"').unwrap().0;
            read(s.as_bytes(), Exponents::None).unwrap()
        };
        let debit = field("maker_fill_cost_dollars");
        let gain = field("fill_count_fp").sub(&debit);
        let mut paths = vec![vec![
            vec![Q::zero(), gain.clone()],
            vec![Q::zero(), debit.neg()],
        ]];
        let yes = vec![Q::one(), Q::zero()];
        let no = vec![Q::zero(), Q::one()];
        for m in [&yes, &no] {
            assert!(maximum_premium(&paths, std::slice::from_ref(m))
                .unwrap()
                .upper
                .is_zero());
        }
        let p = maximum_premium(&paths, &[yes.clone(), no]).unwrap();
        // The maximizer is interior: a fixed buy breaks even at 52%.
        let weight = Q::from_u64_ratio(Sign::Pos, 52, PosMag::from_u64(100).unwrap());
        assert!(p.upper == weight.mul(&gain) && p.mixture[0] == weight && p.committed.is_zero());
        paths[0][1].remove(0);
        assert!(maximum_premium(&paths, &[yes]).is_err());
    }
}
