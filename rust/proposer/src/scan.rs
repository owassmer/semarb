//! The scan: the plan a group of listings admits, from the worlds its venues state it can settle in
//! and each listing's levels.
//!
//! A group is listings whose settlements a venue ties together by its own statement: an event
//! whose markets cannot both settle YES (Kalshi's MECNET), markets that settle YES in the order of
//! their thresholds (a ladder), or an event where exactly one settles YES. Each listing pays its
//! notional where it settles YES and nothing where it settles NO, so the statement is the set of
//! worlds the group can settle in (`Stated`). The plan is the proposer's book-level program over
//! those worlds (`solve_tier1_bracket`): the net contracts on each listing whose least payoff over
//! the stated worlds, less what the levels it takes cost with their fees, is greatest, with what it
//! can lose where the statement does not hold kept within the room it is sized to (`Budget`).
//!
//! The statement binds only where settlement keeps it. Where a review or a void can settle a
//! listing apart from the rest, each listing can pay anything from nothing to its notional, and
//! the plan's worst case there (`worst_any`) is what a risk-budgeted plan risks. Admission reads the
//! structure from the records itself and judges the plan whole; nothing here is a verdict.
//!
//! Sizes are whole least fills: the program's answer, toward zero onto each listing's grid, then
//! evaluated again exactly. A plan whose floor is not positive on the grid is none.

use exact::certificate::{check_executable_grid, CertFill, CertInstrumentBook};
use exact::num::{Int, PosMag, PosQ, Sign, Q};

use crate::bracket::{
    solve_tier1_bracket, verify_tier1_bracket, Budget, CanonicalLegFill, InstrumentBook,
    PrimalFillPlan, Tier1Bracket,
};
use crate::qmath::{q_dot, q_lt, verdict_to_result, ProposerError};

/// The worlds a venue states a group of binary listings can settle in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stated {
    /// At most one listing settles YES.
    AtMostOne,
    /// Exactly one listing settles YES.
    ExactlyOne,
    /// Each listing settles YES only where every listing before it does: thresholds of one
    /// quantity, the one that settles YES most often first.
    Nested,
}

/// The payoff of each listing in each world the statement allows: its notional where it settles
/// YES, nothing where it settles NO.
pub fn stated_worlds(stated: Stated, notionals: &[Q]) -> Vec<Vec<Q>> {
    let n = notionals.len();
    let row = |yes: &dyn Fn(usize) -> bool| -> Vec<Q> {
        (0..n)
            .map(|k| {
                if yes(k) {
                    notionals[k].clone()
                } else {
                    Q::zero()
                }
            })
            .collect()
    };
    match stated {
        Stated::AtMostOne => {
            let mut worlds = vec![row(&|_| false)];
            for i in 0..n {
                worlds.push(row(&|k| k == i));
            }
            worlds
        }
        Stated::ExactlyOne => (0..n).map(|i| row(&|k| k == i)).collect(),
        Stated::Nested => (0..=n).map(|first_no| row(&|k| k < first_no)).collect(),
    }
}

/// A plan the scan proposes for a group.
#[derive(Clone, PartialEq, Eq)]
pub struct Proposal {
    /// Net contracts on each listing: bought where positive, sold where negative, each a whole
    /// number of the listing's least fills.
    pub weights: Vec<Q>,
    /// The levels taken, the best first on each listing.
    pub fills: Vec<CanonicalLegFill>,
    /// What the levels taken cost, fees included; a receipt is a negative cost.
    pub execution_cost: Q,
    /// The least the plan pays over the stated worlds, less its execution cost. Positive.
    pub floor: Q,
    /// The least it pays where each listing can pay anything from nothing to its notional, less its
    /// execution cost: never below minus the room it was sized to.
    pub worst_any: Q,
    /// The program's bracket over the stated worlds, before the sizes went onto the grid. Its upper
    /// bound says how much any plan on these levels could make.
    pub bracket: Tier1Bracket,
}

/// A weight toward zero onto whole least fills.
fn on_grid(weight: &Q, least: &PosQ) -> Q {
    match weight {
        Q::Zero => Q::zero(),
        Q::Of { sign, size } => match size.to_q().over(Sign::Pos, least).floored().floor {
            Int::Zero => Q::zero(),
            Int::Of { sign: _, mag } => Q::Of {
                sign: *sign,
                size: PosQ::whole(mag).times(least),
            },
        },
    }
}

/// The plan a group admits. `books` holds each listing's levels, each with its worst fee per
/// contract; `notionals` what each pays on YES; `least` each one's least fill; `room` the most the
/// plan may lose in any world. None where no plan on the grid has a positive floor over the stated
/// worlds.
pub fn propose(
    books: &[InstrumentBook],
    stated: Stated,
    notionals: &[Q],
    least: &[PosQ],
    room: &Q,
) -> Result<Option<Proposal>, ProposerError> {
    let n = books.len();
    if n == 0 {
        return Err(ProposerError::InvalidInput(
            "a group holds one listing at least".to_owned(),
        ));
    }
    for len in [notionals.len(), least.len()] {
        if len != n {
            return Err(ProposerError::DimensionMismatch {
                expected: n,
                actual: len,
            });
        }
    }
    let worlds = stated_worlds(stated, notionals);
    let budget = Budget::new(room.clone(), notionals.to_vec());
    let bracket = solve_tier1_bracket(books, &worlds, &[], Some(&budget))?;
    if !bracket.is_certified_surplus() {
        return Ok(None);
    }

    let mut weights: Vec<Q> = Vec::with_capacity(n);
    let mut fills: Vec<CanonicalLegFill> = Vec::new();
    let mut execution_cost = Q::zero();
    for k in 0..n {
        let weight = on_grid(&bracket.primal.weights[k], &least[k]);
        let (cost, taken) = match books[k].canonical_fill_cost(&weight) {
            Some(pair) => pair,
            None => {
                return Err(ProposerError::VerificationFailed(
                    "a weight on the grid exceeds the depth the program took".to_owned(),
                ))
            }
        };
        execution_cost = execution_cost.add(&cost);
        let is_buy = weight.is_positive();
        for (level_index, qty) in taken {
            fills.push(CanonicalLegFill {
                instrument: k,
                is_buy,
                level_index,
                qty,
            });
        }
        weights.push(weight);
    }

    let mut least_paid = q_dot(&worlds[0], &weights)?;
    for world in &worlds[1..] {
        let paid = q_dot(world, &weights)?;
        if q_lt(&paid, &least_paid) {
            least_paid = paid;
        }
    }
    let floor = least_paid.sub(&execution_cost);
    if !floor.is_positive() {
        return Ok(None);
    }

    // Independently certify the post-grid executable plan directly through `#![no_std]`
    // `exact::certificate::{check_tier1_bracket, check_executable_grid}` (verifying lot-grid,
    // depth, exact cost + per-side flat ticket fees, worst-world payoff floor, worst-case budget
    // risk, and weak duality `L_grid <= U`)!
    let post_grid_bracket = Tier1Bracket {
        primal: PrimalFillPlan {
            weights: weights.clone(),
            fills: fills.clone(),
            execution_cost: execution_cost.clone(),
            worst_world_payoff: least_paid,
            lower_bound: floor.clone(),
        },
        dual: bracket.dual.clone(),
        simplex_pivots: bracket.simplex_pivots,
    };
    verify_tier1_bracket(books, &worlds, &[], Some(&budget), &post_grid_bracket)?;

    // Certify executable lot-grid conformance inside `#![no_std]` `exact::certificate`
    // (using exact minimal price ticks dividing all quoted fill prices).
    let cert_books: Vec<CertInstrumentBook> = books.iter().map(InstrumentBook::to_cert).collect();
    let cert_fills: Vec<CertFill> = fills
        .iter()
        .map(|f| CertFill {
            instrument: f.instrument,
            is_buy: f.is_buy,
            level_index: f.level_index,
            qty: f.qty.clone(),
        })
        .collect();
    let mut price_ticks: Vec<PosQ> = Vec::with_capacity(n);
    for (k, book) in books.iter().enumerate() {
        let mut den = PosMag::one();
        for f in &fills {
            if f.instrument == k {
                let px = if f.is_buy {
                    &book.asks[f.level_index].price
                } else {
                    &book.bids[f.level_index].price
                };
                if let Q::Of { size, .. } = px {
                    den = den.mul(size.denom());
                }
            }
        }
        price_ticks.push(PosQ::unit_fraction(den));
    }
    let _ = verdict_to_result(check_executable_grid(
        &cert_books,
        &cert_fills,
        least,
        &price_ticks,
    ))?;

    // Worst-case loss risk over all unconstrained payouts in `[0, notional]` comes straight from
    // `#![no_std]` `exact::certificate::budget_risk_of_bounds` (zero duplicate risk calculation!).
    let worst_any = budget.risk_of(books, &fills).neg();

    Ok(Some(Proposal {
        weights,
        fills,
        execution_cost,
        floor,
        worst_any,
        bracket,
    }))
}
