//! Layer-2 Semantic-to-Payoff-Graph Bridge: compiles governing-text & primary-source readings
//! (`bison-1` / System One `ThreeWayReading`s and established structural constraints) directly
//! into exact admissible world sets `Gamma`, `FactorGraph` cliques, Tier-1 certified `[L, U]`
//! brackets, Tier-2 credal KR certificates (zero binary collapse), and funded `VoI_C(Z)`
//! reading inquiries (`docs/NORTH_STAR_AND_REALITY.md` §1-§2, `lean/SemArb/PublicationSeam.lean`,
//! `lean/SemArb/World/Statement.lean`, `CompilerSoundness.lean`).
//!
//! Governing epistemic invariants:
//! - `law_never_shrinks_admitted` / `world_widening_monotone`: probabilistic model readings NEVER
//!   remove worlds from Tier-1 `Gamma_cert`; void/discretion terms monotonically WIDEN `Gamma_cert`.
//! - Fail-closed enumeration: if exact world enumeration exceeds `max_worlds`, returns an error
//!   requiring `FactorGraph` compilation — NEVER truncates `Gamma` (truncation fabricates arb).
//! - Zero binary collapse: 3-valued readings `(p_holds, p_violated, p_not_settled)` map directly
//!   into credal anchor families where `p_not_settled` is routed adversarially to violating worlds.

use std::collections::BTreeSet;

use exact::certificate::{CertConditioningWitness, RejectReason, WitnessKind};
use exact::num::{PosMag, PosQ, Q};

use crate::bracket::{
    solve_tier1_bracket, verify_tier1_bracket, InstrumentBook, PrimalFillPlan, Tier1Bracket,
};
use crate::credal::{
    propose_credal_transport, CredalTransportRequest, DiscreteLaw, Tier2CredalCertificate,
};
use crate::execution::{PoolBalance, PoolKey};
use crate::growth::{propose_desk_work_voi, CandidateMove, DeskWorkVoiRequest};
use crate::qmath::{q_dot, q_from_u64, q_ge, q_gt, q_is_nonneg, q_le, q_lt, ProposerError};
use crate::replication::{FactorClique, FactorGraph};

/// Exact algebraic constraint over `n` binary settlement claims `y in {0, 1}^n` (plus explicit
/// world-widening for void/discretion clauses). Zero closed venue or event taxonomies.
#[derive(Clone, PartialEq, Eq)]
pub enum SemanticConstraint {
    /// Mutual exclusivity: `sum_{i in indices} y_i <= 1`.
    AtMostOne(Vec<usize>),
    /// Exhaustiveness: `sum_{i in indices} y_i >= 1`.
    AtLeastOne(Vec<usize>),
    /// General `k`-of-`m` cardinality bounds: `min_yes <= sum_{i in indices} y_i <= max_yes`.
    CardinalityBounds {
        indices: Vec<usize>,
        min_yes: u64,
        max_yes: u64,
    },
    /// Logical implication: `y[antecedent] <= y[consequent]`.
    Implies {
        antecedent: usize,
        consequent: usize,
    },
    /// Cross-venue or cross-contract settlement equivalence: `y[left] == y[right]`.
    Equivalent { left: usize, right: usize },
    /// Pairwise disjointness: `y[left] + y[right] <= 1`.
    Disjoint { left: usize, right: usize },
    /// Exact partition / exact count: `sum_{i in indices} y_i == target`.
    ExactSum { indices: Vec<usize>, target: u64 },
    /// Monotone survival / threshold ladder: `y[c_0] >= y[c_1] >= ... >= y[c_{k-1}]`.
    /// Collapses `2^k` naive worlds to exactly `k + 1` worlds in `O(k^2)`.
    MonotoneLadder { ordered_claims: Vec<usize> },
    /// Universal linear inequality: `sum_{(i, c) in coeffs} c * y_i <= rhs`.
    LinearInequality { coeffs: Vec<(usize, Q)>, rhs: Q },
    /// Governing text admits voiding / cancellation / exchange discretion settling affected claims
    /// at `void_payoff` (e.g. `0`, `1/2`, or refund). Monotonically WIDENS `Gamma`.
    VoidOrDiscretionAdmitted { indices: Vec<usize>, void_payoff: Q },
}

/// Exact 3-valued probabilistic reading from a governing-text reader (`bison-1` / System One):
/// `(p_holds, p_violated, p_not_settled)` summing strictly to `1` in `exact::num::Q`,
/// carrying exact reading cost and content-addressed provenance id.
#[derive(Clone, PartialEq, Eq)]
pub struct ThreeWayReading {
    p_holds: Q,
    p_violated: Q,
    p_not_settled: Q,
    reading_cost: Q,
    provenance_id: String,
}

impl ThreeWayReading {
    pub fn of(
        p_holds: Q,
        p_violated: Q,
        p_not_settled: Q,
        reading_cost: Q,
        provenance_id: String,
    ) -> Result<Self, ProposerError> {
        if !q_is_nonneg(&p_holds)
            || !q_is_nonneg(&p_violated)
            || !q_is_nonneg(&p_not_settled)
            || !q_is_nonneg(&reading_cost)
        {
            return Err(ProposerError::InvalidInput(
                "ThreeWayReading probabilities and reading_cost must be non-negative".to_owned(),
            ));
        }
        let sum = p_holds.add(&p_violated).add(&p_not_settled);
        if sum != Q::one() {
            return Err(ProposerError::InvalidInput(
                "ThreeWayReading probabilities must sum strictly to 1".to_owned(),
            ));
        }
        Ok(ThreeWayReading {
            p_holds,
            p_violated,
            p_not_settled,
            reading_cost,
            provenance_id,
        })
    }

    pub fn p_holds(&self) -> &Q {
        &self.p_holds
    }

    pub fn p_violated(&self) -> &Q {
        &self.p_violated
    }

    pub fn p_not_settled(&self) -> &Q {
        &self.p_not_settled
    }

    pub fn reading_cost(&self) -> &Q {
        &self.reading_cost
    }

    pub fn provenance_id(&self) -> &str {
        &self.provenance_id
    }

    /// Upper probability mass on non-compliance when `not_settled_by_text` is routed adversarially.
    pub fn upper_violation_mass(&self) -> Q {
        self.p_violated.add(&self.p_not_settled)
    }
}

/// Epistemic authority of a semantic clause.
#[derive(Clone, PartialEq, Eq)]
pub enum ConstraintAuthority {
    /// Constitutive governing term or exchange-enforced clearing law; enters Tier-1 `Gamma_cert`.
    Established,
    /// Probabilistic model reading; NEVER shrinks Tier-1 `Gamma_cert`, enters Tier-2 credal `K`.
    Probabilistic(Box<ThreeWayReading>),
}

/// One governing-text or clearing constraint paired with its authority grade.
#[derive(Clone, PartialEq, Eq)]
pub struct SemanticClause {
    pub constraint: SemanticConstraint,
    pub authority: ConstraintAuthority,
}

/// Output of compiling a scope's semantic clauses into exact world sets.
#[derive(Clone, PartialEq, Eq)]
pub struct CompiledSemanticScope {
    pub n_claims: usize,
    /// Widened certified admissible worlds `Gamma_cert` (only `Established` constraints + void).
    pub certified_worlds: Vec<Vec<Q>>,
    /// Hypothesized worlds `Gamma_hyp` (additionally applying probabilistic clauses where
    /// `p_holds > upper_violation_mass`, used ONLY for Tier-2 candidate generation & VoI).
    pub hypothesized_worlds: Vec<Vec<Q>>,
    /// Conservative lower and upper union-bound probability masses that at least one hypothesized
    /// probabilistic clause is violated across the full widened space.
    pub min_violation_mass: Q,
    pub max_violation_mass: Q,
}

/// Joint Tier-1 / Tier-2 semantic valuation verdict for a scope of live L2 books.
#[derive(Clone, PartialEq, Eq)]
pub struct SemanticScopeValuation {
    /// Exact Tier-1 certified bracket over the widened `Gamma_cert` (zero unverified shrinkage).
    pub tier1_certified: Tier1Bracket,
    /// Exact upper bound achievable if hypothesized probabilistic readings hold (`U_hyp`).
    pub hypothesized_upper_bound: Q,
    /// If Tier-1 has no certified profit (`L <= 0`) but a hypothesized dislocation clears the full
    /// credal ambiguity interval (`p_violated + p_not_settled` + KL ball) and risk budget, carries
    /// the verified Tier-2 credal certificate and its exact fill plan (NEVER tagged Tier-1).
    pub tier2_candidate: Option<(PrimalFillPlan, Tier2CredalCertificate)>,
}

fn validate_index(idx: usize, n_claims: usize) -> Result<(), ProposerError> {
    if idx >= n_claims {
        return Err(ProposerError::InvalidInput(format!(
            "semantic claim index {idx} out of bounds for {n_claims} claims"
        )));
    }
    Ok(())
}

fn validate_constraint(c: &SemanticConstraint, n_claims: usize) -> Result<(), ProposerError> {
    match c {
        SemanticConstraint::AtMostOne(indices) | SemanticConstraint::AtLeastOne(indices) => {
            for &i in indices {
                validate_index(i, n_claims)?;
            }
            Ok(())
        }
        SemanticConstraint::CardinalityBounds {
            indices,
            min_yes,
            max_yes,
        } => {
            if min_yes > max_yes {
                return Err(ProposerError::InvalidInput(
                    "CardinalityBounds requires min_yes <= max_yes".to_owned(),
                ));
            }
            for &i in indices {
                validate_index(i, n_claims)?;
            }
            Ok(())
        }
        SemanticConstraint::Implies {
            antecedent,
            consequent,
        } => {
            validate_index(*antecedent, n_claims)?;
            validate_index(*consequent, n_claims)
        }
        SemanticConstraint::Equivalent { left, right }
        | SemanticConstraint::Disjoint { left, right } => {
            validate_index(*left, n_claims)?;
            validate_index(*right, n_claims)
        }
        SemanticConstraint::ExactSum { indices, .. } => {
            for &i in indices {
                validate_index(i, n_claims)?;
            }
            Ok(())
        }
        SemanticConstraint::MonotoneLadder { ordered_claims } => {
            for &i in ordered_claims {
                validate_index(i, n_claims)?;
            }
            Ok(())
        }
        SemanticConstraint::LinearInequality { coeffs, .. } => {
            for (i, _) in coeffs {
                validate_index(*i, n_claims)?;
            }
            Ok(())
        }
        SemanticConstraint::VoidOrDiscretionAdmitted {
            indices,
            void_payoff,
        } => {
            if !q_is_nonneg(void_payoff) || q_gt(void_payoff, &Q::one()) {
                return Err(ProposerError::InvalidInput(
                    "void_payoff must lie in [0, 1]".to_owned(),
                ));
            }
            for &i in indices {
                validate_index(i, n_claims)?;
            }
            Ok(())
        }
    }
}

/// Evaluate whether a full rational world vector `y` satisfies a non-void `SemanticConstraint`.
pub fn world_satisfies_constraint(y: &[Q], c: &SemanticConstraint) -> bool {
    match c {
        SemanticConstraint::AtMostOne(indices) => {
            let mut sum = Q::zero();
            for &i in indices {
                sum = sum.add(&y[i]);
            }
            q_le(&sum, &Q::one())
        }
        SemanticConstraint::AtLeastOne(indices) => {
            let mut sum = Q::zero();
            for &i in indices {
                sum = sum.add(&y[i]);
            }
            q_ge(&sum, &Q::one())
        }
        SemanticConstraint::CardinalityBounds {
            indices,
            min_yes,
            max_yes,
        } => {
            let mut sum = Q::zero();
            for &i in indices {
                sum = sum.add(&y[i]);
            }
            q_ge(&sum, &q_from_u64(*min_yes)) && q_le(&sum, &q_from_u64(*max_yes))
        }
        SemanticConstraint::Implies {
            antecedent,
            consequent,
        } => q_le(&y[*antecedent], &y[*consequent]),
        SemanticConstraint::Equivalent { left, right } => y[*left] == y[*right],
        SemanticConstraint::Disjoint { left, right } => q_le(&y[*left].add(&y[*right]), &Q::one()),
        SemanticConstraint::ExactSum { indices, target } => {
            let mut sum = Q::zero();
            for &i in indices {
                sum = sum.add(&y[i]);
            }
            sum == q_from_u64(*target)
        }
        SemanticConstraint::MonotoneLadder { ordered_claims } => {
            let mut k: usize = 0;
            while k + 1 < ordered_claims.len() {
                if q_lt(&y[ordered_claims[k]], &y[ordered_claims[k + 1]]) {
                    return false;
                }
                k += 1;
            }
            true
        }
        SemanticConstraint::LinearInequality { coeffs, rhs } => {
            let mut lhs = Q::zero();
            for (i, coeff) in coeffs {
                lhs = lhs.add(&coeff.mul(&y[*i]));
            }
            q_le(&lhs, rhs)
        }
        SemanticConstraint::VoidOrDiscretionAdmitted { .. } => true,
    }
}

/// Exact partial-assignment pruning check over `partial[0..assigned_len]`: returns `false` ONLY
/// when NO binary completion of `partial[assigned_len..]` can satisfy `c`.
fn partial_can_satisfy(partial: &[bool], c: &SemanticConstraint) -> bool {
    let assigned = partial.len();
    match c {
        SemanticConstraint::AtMostOne(indices) => {
            let mut ones: u64 = 0;
            for &i in indices {
                if i < assigned && partial[i] {
                    ones += 1;
                    if ones > 1 {
                        return false;
                    }
                }
            }
            true
        }
        SemanticConstraint::AtLeastOne(indices) => {
            let mut ones: u64 = 0;
            let mut free: u64 = 0;
            for &i in indices {
                if i < assigned {
                    if partial[i] {
                        ones += 1;
                    }
                } else {
                    free += 1;
                }
            }
            ones + free >= 1
        }
        SemanticConstraint::CardinalityBounds {
            indices,
            min_yes,
            max_yes,
        } => {
            let mut ones: u64 = 0;
            let mut free: u64 = 0;
            for &i in indices {
                if i < assigned {
                    if partial[i] {
                        ones += 1;
                    }
                } else {
                    free += 1;
                }
            }
            ones <= *max_yes && ones + free >= *min_yes
        }
        SemanticConstraint::Implies {
            antecedent,
            consequent,
        } => {
            if *antecedent < assigned && *consequent < assigned {
                !(partial[*antecedent] && !partial[*consequent])
            } else {
                true
            }
        }
        SemanticConstraint::Equivalent { left, right } => {
            if *left < assigned && *right < assigned {
                partial[*left] == partial[*right]
            } else {
                true
            }
        }
        SemanticConstraint::Disjoint { left, right } => {
            if *left < assigned && *right < assigned {
                !(partial[*left] && partial[*right])
            } else {
                true
            }
        }
        SemanticConstraint::ExactSum { indices, target } => {
            let mut ones: u64 = 0;
            let mut free: u64 = 0;
            for &i in indices {
                if i < assigned {
                    if partial[i] {
                        ones += 1;
                    }
                } else {
                    free += 1;
                }
            }
            ones <= *target && ones + free >= *target
        }
        SemanticConstraint::MonotoneLadder { ordered_claims } => {
            let mut k: usize = 0;
            while k + 1 < ordered_claims.len() {
                let a = ordered_claims[k];
                let b = ordered_claims[k + 1];
                if a < assigned && b < assigned && !partial[a] && partial[b] {
                    return false;
                }
                k += 1;
            }
            true
        }
        SemanticConstraint::LinearInequality { coeffs, rhs } => {
            let mut min_lhs = Q::zero();
            for (i, coeff) in coeffs {
                if *i < assigned {
                    if partial[*i] {
                        min_lhs = min_lhs.add(coeff);
                    }
                } else if coeff.is_negative() {
                    min_lhs = min_lhs.add(coeff);
                }
            }
            q_le(&min_lhs, rhs)
        }
        SemanticConstraint::VoidOrDiscretionAdmitted { .. } => true,
    }
}

fn backtrack_binary_worlds(
    n_claims: usize,
    constraints: &[&SemanticConstraint],
    partial: &mut Vec<bool>,
    out: &mut Vec<Vec<Q>>,
    max_worlds: usize,
) -> Result<(), ProposerError> {
    for c in constraints {
        if !partial_can_satisfy(partial, c) {
            return Ok(());
        }
    }
    if partial.len() == n_claims {
        if out.len() >= max_worlds {
            return Err(ProposerError::InvalidInput(format!(
                "admissible world set exceeds max_worlds budget ({max_worlds}); compile to FactorGraph"
            )));
        }
        let mut world = Vec::with_capacity(n_claims);
        for &bit in partial.iter() {
            world.push(if bit { Q::one() } else { Q::zero() });
        }
        out.push(world);
        return Ok(());
    }
    partial.push(false);
    backtrack_binary_worlds(n_claims, constraints, partial, out, max_worlds)?;
    partial.pop();

    partial.push(true);
    backtrack_binary_worlds(n_claims, constraints, partial, out, max_worlds)?;
    partial.pop();
    Ok(())
}

fn deduplicate_worlds(worlds: Vec<Vec<Q>>) -> Vec<Vec<Q>> {
    let mut unique: Vec<Vec<Q>> = Vec::with_capacity(worlds.len());
    for w in worlds {
        if !unique.iter().any(|existing| existing == &w) {
            unique.push(w);
        }
    }
    unique
}

/// Enumerate every admissible settlement world over `n_claims` satisfying `binary_constraints`
/// plus any monotone `VoidOrDiscretionAdmitted` widenings. Fails closed (`Err`) if the world set
/// exceeds `max_worlds` or is empty — NEVER silently truncates `Gamma`.
pub fn enumerate_admissible_worlds(
    n_claims: usize,
    constraints: &[&SemanticConstraint],
    max_worlds: usize,
) -> Result<Vec<Vec<Q>>, ProposerError> {
    if n_claims == 0 {
        return Err(ProposerError::InvalidInput(
            "semantic scope requires at least one claim".to_owned(),
        ));
    }
    if max_worlds == 0 {
        return Err(ProposerError::InvalidInput(
            "max_worlds must be positive".to_owned(),
        ));
    }
    for c in constraints {
        validate_constraint(c, n_claims)?;
    }

    let mut worlds = Vec::new();
    let mut partial = Vec::with_capacity(n_claims);
    backtrack_binary_worlds(n_claims, constraints, &mut partial, &mut worlds, max_worlds)?;

    // Monotone widening: adjoin void-completion worlds for every VoidOrDiscretionAdmitted clause,
    // iterating over ALL worlds accumulated so far so simultaneous multi-clause voids are included.
    for c in constraints {
        if let SemanticConstraint::VoidOrDiscretionAdmitted {
            indices,
            void_payoff,
        } = c
        {
            let mut idx_set = BTreeSet::new();
            for &i in indices {
                idx_set.insert(i);
            }
            let cur_len = worlds.len();
            let mut k: usize = 0;
            while k < cur_len {
                let mut voided = worlds[k].clone();
                for &i in &idx_set {
                    voided[i] = void_payoff.clone();
                }
                if !worlds.iter().any(|existing| existing == &voided) {
                    if worlds.len() >= max_worlds {
                        return Err(ProposerError::InvalidInput(format!(
                            "void-widened world set exceeds max_worlds budget ({max_worlds})"
                        )));
                    }
                    worlds.push(voided);
                }
                k += 1;
            }
            // Also ensure the pure void completion (affected = void_payoff, others = 0) exists.
            let mut pure_void = vec![Q::zero(); n_claims];
            for &i in &idx_set {
                pure_void[i] = void_payoff.clone();
            }
            if !worlds.iter().any(|existing| existing == &pure_void) {
                if worlds.len() >= max_worlds {
                    return Err(ProposerError::InvalidInput(format!(
                        "void-widened world set exceeds max_worlds budget ({max_worlds})"
                    )));
                }
                worlds.push(pure_void);
            }
        }
    }

    let unique = deduplicate_worlds(worlds);
    if unique.is_empty() {
        return Err(ProposerError::EmptyWorldSet);
    }
    Ok(unique)
}

/// Compile a scope's semantic clauses into BOTH:
/// - `certified_worlds` (`Gamma_cert`): strictly respects ONLY `Established` constraints plus
///   monotone void widening from any `Established` OR nonzero-mass `Probabilistic` void clause
///   (`law_never_shrinks_admitted`);
/// - `hypothesized_worlds` (`Gamma_hyp`): additionally applies probabilistic constraints whose
///   `p_holds > upper_violation_mass`, along with exact union-bound violation masses
///   `[min_violation_mass, max_violation_mass]`.
pub fn compile_semantic_scope(
    n_claims: usize,
    clauses: &[SemanticClause],
    max_worlds: usize,
) -> Result<CompiledSemanticScope, ProposerError> {
    let mut cert_constraints: Vec<&SemanticConstraint> = Vec::new();
    let mut hyp_constraints: Vec<&SemanticConstraint> = Vec::new();
    let mut min_viol = Q::zero();
    let mut max_viol = Q::zero();

    for clause in clauses {
        validate_constraint(&clause.constraint, n_claims)?;
        match &clause.authority {
            ConstraintAuthority::Established => {
                cert_constraints.push(&clause.constraint);
                hyp_constraints.push(&clause.constraint);
            }
            ConstraintAuthority::Probabilistic(reading) => {
                match &clause.constraint {
                    SemanticConstraint::VoidOrDiscretionAdmitted { .. } => {
                        // A non-zero chance of void/discretion widens Gamma_cert monotonically
                        // (it is NEVER safe to assume strict binary settlement when text may void).
                        if reading.p_holds().is_positive() || reading.p_not_settled().is_positive()
                        {
                            cert_constraints.push(&clause.constraint);
                            hyp_constraints.push(&clause.constraint);
                        }
                    }
                    SemanticConstraint::AtMostOne(_)
                    | SemanticConstraint::AtLeastOne(_)
                    | SemanticConstraint::CardinalityBounds { .. }
                    | SemanticConstraint::Implies { .. }
                    | SemanticConstraint::Equivalent { .. }
                    | SemanticConstraint::Disjoint { .. }
                    | SemanticConstraint::ExactSum { .. }
                    | SemanticConstraint::MonotoneLadder { .. }
                    | SemanticConstraint::LinearInequality { .. } => {
                        // Probabilistic narrowing NEVER enters `cert_constraints`!
                        // It enters `hyp_constraints` ONLY when `p_holds > p_violated + p_not_settled`.
                        let upper_viol = reading.upper_violation_mass();
                        if q_gt(reading.p_holds(), &upper_viol) {
                            hyp_constraints.push(&clause.constraint);
                            min_viol = min_viol.add(reading.p_violated());
                            max_viol = max_viol.add(&upper_viol);
                        }
                    }
                }
            }
        }
    }

    if q_gt(&min_viol, &Q::one()) {
        min_viol = Q::one();
    }
    if q_gt(&max_viol, &Q::one()) {
        max_viol = Q::one();
    }

    let certified_worlds = enumerate_admissible_worlds(n_claims, &cert_constraints, max_worlds)?;
    let hypothesized_worlds = enumerate_admissible_worlds(n_claims, &hyp_constraints, max_worlds)?;

    Ok(CompiledSemanticScope {
        n_claims,
        certified_worlds,
        hypothesized_worlds,
        min_violation_mass: min_viol,
        max_violation_mass: max_viol,
    })
}

/// Compile pairwise / ladder `Established` constraints over arbitrarily many claims into a
/// `FactorGraph` (avoiding `2^n` enumeration for `replication::min_sum_ve` and separator duals).
pub fn compile_semantic_factor_graph(
    n_claims: usize,
    clauses: &[SemanticClause],
) -> Result<FactorGraph, ProposerError> {
    if n_claims == 0 {
        return Err(ProposerError::InvalidInput(
            "FactorGraph requires at least one claim".to_owned(),
        ));
    }
    let mut cliques: Vec<FactorClique> = Vec::new();
    let mut covered = vec![false; n_claims];

    let push_pair = |cliques: &mut Vec<FactorClique>,
                     covered: &mut [bool],
                     a: usize,
                     b: usize,
                     allowed: Vec<Vec<usize>>| {
        covered[a] = true;
        covered[b] = true;
        cliques.push(FactorClique {
            vars: vec![a, b],
            allowed_tuples: allowed,
        });
    };

    for clause in clauses {
        validate_constraint(&clause.constraint, n_claims)?;
        if !matches!(clause.authority, ConstraintAuthority::Established) {
            continue;
        }
        match &clause.constraint {
            SemanticConstraint::Implies {
                antecedent,
                consequent,
            } => {
                push_pair(
                    &mut cliques,
                    &mut covered,
                    *antecedent,
                    *consequent,
                    vec![vec![0, 0], vec![0, 1], vec![1, 1]],
                );
            }
            SemanticConstraint::Equivalent { left, right } => {
                push_pair(
                    &mut cliques,
                    &mut covered,
                    *left,
                    *right,
                    vec![vec![0, 0], vec![1, 1]],
                );
            }
            SemanticConstraint::Disjoint { left, right } => {
                push_pair(
                    &mut cliques,
                    &mut covered,
                    *left,
                    *right,
                    vec![vec![0, 0], vec![0, 1], vec![1, 0]],
                );
            }
            SemanticConstraint::MonotoneLadder { ordered_claims } => {
                let mut k: usize = 0;
                while k + 1 < ordered_claims.len() {
                    let a = ordered_claims[k];
                    let b = ordered_claims[k + 1];
                    push_pair(
                        &mut cliques,
                        &mut covered,
                        a,
                        b,
                        vec![vec![0, 0], vec![1, 0], vec![1, 1]],
                    );
                    k += 1;
                }
            }
            SemanticConstraint::AtMostOne(indices) => {
                let mut i: usize = 0;
                while i < indices.len() {
                    let mut j = i + 1;
                    while j < indices.len() {
                        push_pair(
                            &mut cliques,
                            &mut covered,
                            indices[i],
                            indices[j],
                            vec![vec![0, 0], vec![0, 1], vec![1, 0]],
                        );
                        j += 1;
                    }
                    i += 1;
                }
            }
            SemanticConstraint::AtLeastOne(_)
            | SemanticConstraint::CardinalityBounds { .. }
            | SemanticConstraint::ExactSum { .. }
            | SemanticConstraint::LinearInequality { .. }
            | SemanticConstraint::VoidOrDiscretionAdmitted { .. } => {
                return Err(ProposerError::InvalidInput(
                    "global multi-variable constraint requires enumerate_admissible_worlds or explicit clique compilation".to_owned(),
                ));
            }
        }
    }

    // Ensure every unconstrained claim has its own `{0, 1}` singleton clique.
    let mut i: usize = 0;
    while i < n_claims {
        if !covered[i] {
            cliques.push(FactorClique {
                vars: vec![i],
                allowed_tuples: vec![vec![0], vec![1]],
            });
        }
        i += 1;
    }

    FactorGraph::build(vec![2; n_claims], cliques)
}

/// Assign each claim's portfolio weight `weights[v]` to the FIRST clique containing `v` so
/// `sum_c cost_c(w_c) == weights^T y(w)` identically for every `w in Gamma` (ready for `min_sum_ve`).
pub fn linear_payoff_clique_costs(
    graph: &FactorGraph,
    weights: &[Q],
) -> Result<Vec<Vec<Q>>, ProposerError> {
    let n = graph.alphabet_sizes.len();
    if weights.len() != n {
        return Err(ProposerError::DimensionMismatch {
            expected: n,
            actual: weights.len(),
        });
    }
    let mut assigned = vec![false; n];
    let mut costs = Vec::with_capacity(graph.cliques.len());
    for clq in &graph.cliques {
        let mut owned_positions: Vec<(usize, usize)> = Vec::new();
        let mut pos: usize = 0;
        while pos < clq.vars.len() {
            let v = clq.vars[pos];
            if !assigned[v] {
                assigned[v] = true;
                owned_positions.push((pos, v));
            }
            pos += 1;
        }
        let mut clq_costs = Vec::with_capacity(clq.allowed_tuples.len());
        for tup in &clq.allowed_tuples {
            let mut sum = Q::zero();
            for &(p, v) in &owned_positions {
                if tup[p] == 1 {
                    sum = sum.add(&weights[v]);
                }
            }
            clq_costs.push(sum);
        }
        costs.push(clq_costs);
    }
    Ok(costs)
}

/// Evaluate a scope of live L2 books under governing-text semantic clauses, returning:
/// 1. The verified Tier-1 bracket over widened `Gamma_cert` (zero unverified shrinkage),
/// 2. The hypothesized upper bound `U_hyp`,
/// 3. When Tier-1 has `L <= 0` but a probabilistic reading implies positive credal EV across the
///    FULL ambiguity interval (`[min_violation_mass, max_violation_mass]` + outward Pinsker KL ball)
///    within `max_risk_budget`, a verified `Tier2CredalCertificate` (strictly tagged Tier-2 and
///    enforcing hard worst-case solvency over ALL widened worlds inside `exact::certificate`).
#[allow(clippy::too_many_arguments)]
pub fn evaluate_semantic_scope(
    books: &[InstrumentBook],
    clauses: &[SemanticClause],
    kl_radius: Q,
    pinsker_grid_scale: PosMag,
    max_risk_budget: Q,
    max_worlds: usize,
    conditioning: CertConditioningWitness,
) -> Result<SemanticScopeValuation, ProposerError> {
    if books.is_empty() {
        return Err(ProposerError::InvalidInput(
            "evaluate_semantic_scope requires at least one book".to_owned(),
        ));
    }
    if !q_is_nonneg(&kl_radius) || !q_is_nonneg(&max_risk_budget) {
        return Err(ProposerError::InvalidInput(
            "kl_radius and max_risk_budget must be non-negative".to_owned(),
        ));
    }
    let compiled = compile_semantic_scope(books.len(), clauses, max_worlds)?;
    let tier1_certified = solve_tier1_bracket(books, &compiled.certified_worlds, &[], None)?;
    verify_tier1_bracket(
        books,
        &compiled.certified_worlds,
        &[],
        None,
        &tier1_certified,
    )?;

    let hyp_bracket = solve_tier1_bracket(books, &compiled.hypothesized_worlds, &[], None)?;
    let hypothesized_upper_bound = hyp_bracket.dual.upper_bound.clone();

    let mut tier2_candidate = None;
    if !tier1_certified.primal.lower_bound.is_positive()
        && hyp_bracket.primal.lower_bound.is_positive()
        && compiled.certified_worlds.len() > compiled.hypothesized_worlds.len()
    {
        let plan = &hyp_bracket.primal;
        let cost = &plan.execution_cost;
        let w_len = compiled.certified_worlds.len();

        // Preserve EVERY admissible world in `compiled.certified_worlds` (zero 2-scalar collapse
        // outside `exact`!): build full `W`-dimensional `payoff_vec`, `downside_vec`, and
        // worst-case vertex anchor laws over `Gamma`, then certify directly through `#![no_std]`
        // `exact::certificate::check_tier2_credal_on_worlds`!
        let mut payoff_vec: Vec<Q> = Vec::with_capacity(w_len);
        let mut downside_vec: Vec<Q> = Vec::with_capacity(w_len);
        let mut worst_sat_idx: Option<usize> = None;
        let mut worst_viol_idx: Option<usize> = None;

        for (wi, w) in compiled.certified_worlds.iter().enumerate() {
            let pnl = q_dot(&plan.weights, w)?.sub(cost);
            let down = if pnl.is_negative() {
                pnl.neg()
            } else {
                Q::zero()
            };
            let in_hyp = compiled.hypothesized_worlds.iter().any(|hw| hw == w);
            if in_hyp {
                if worst_sat_idx.is_none_or(|best| crate::qmath::q_lt(&pnl, &payoff_vec[best])) {
                    worst_sat_idx = Some(wi);
                }
            } else if worst_viol_idx.is_none_or(|best| crate::qmath::q_lt(&pnl, &payoff_vec[best]))
            {
                worst_viol_idx = Some(wi);
            }
            payoff_vec.push(pnl);
            downside_vec.push(down);
        }

        if let (Some(sat_idx), Some(viol_idx)) = (worst_sat_idx, worst_viol_idx) {
            let mut p_opt = vec![Q::zero(); w_len];
            p_opt[sat_idx] = Q::one().sub(&compiled.min_violation_mass);
            p_opt[viol_idx] = compiled.min_violation_mass.clone();

            let mut p_pess = vec![Q::zero(); w_len];
            p_pess[sat_idx] = Q::one().sub(&compiled.max_violation_mass);
            p_pess[viol_idx] = compiled.max_violation_mass.clone();

            let law_opt = DiscreteLaw::of(p_opt)?;
            let law_pess = DiscreteLaw::of(p_pess)?;
            let anchors = if law_opt == law_pess {
                vec![law_pess]
            } else {
                vec![law_opt, law_pess]
            };

            let req = CredalTransportRequest {
                anchors,
                kl_budget_rho: kl_radius,
                grid_scale: pinsker_grid_scale,
                payoff_vec,
                downside_vec,
                min_expected: Q::zero(),
                loss_budget: max_risk_budget.clone(),
                hard_solvency_cap: max_risk_budget.clone(),
                conditioning,
            };
            match propose_credal_transport(req) {
                Ok(cert) => {
                    // Bind `payoff_vec` back to the FULL admissible world matrix `Gamma` inside
                    // `#![no_std]` `exact::certificate::check_tier2_credal_on_worlds`!
                    cert.verify_on_worlds(
                        &compiled.certified_worlds,
                        &plan.weights,
                        cost,
                        &Q::zero(),
                        &max_risk_budget,
                        &max_risk_budget,
                    )?;
                    if cert.transported_pay_floor.is_positive() {
                        tier2_candidate = Some((plan.clone(), cert));
                    }
                }
                // Economic refutation / threshold non-clearance cleanly leaves Tier-2 absent;
                // structural/causal failures (uncovered conditioning, causal leak, uncoupled
                // downside) propagate as explicit `Err` rather than being swallowed.
                Err(
                    ProposerError::Refuted {
                        kind:
                            WitnessKind::HardSolvencyWorld
                            | WitnessKind::AnchorPayoff
                            | WitnessKind::AnchorDownside,
                        ..
                    }
                    | ProposerError::Rejected(
                        RejectReason::ExpectedFloorBelowTarget
                        | RejectReason::DownsideExceedsBudget,
                    ),
                ) => {
                    tier2_candidate = None;
                }
                Err(other) => return Err(other),
            }
        }
    }

    Ok(SemanticScopeValuation {
        tier1_certified,
        hypothesized_upper_bound,
        tier2_candidate,
    })
}

/// Request to evaluate whether paying `reading_cost` to invoke a governing-text reader (`bison-1`
/// / System One) on an unread candidate scope has positive funded Value of Information (`VoI_C`).
#[derive(Clone, PartialEq, Eq)]
pub struct SemanticReadingVoiRequest {
    pub id: String,
    pub cost_pool: PoolKey,
    pub current_clauses: Vec<SemanticClause>,
    pub candidate_constraints: Vec<SemanticConstraint>,
    pub prior_hold_prob: Q,
    pub reading_cost: Q,
    pub liquidity_decay_cost: Q,
    pub expected_latency_secs: PosQ,
    pub max_worlds: usize,
}

/// Funded pre-read inquiry filter: prunes zero-value scopes in microseconds at `$0` API cost by
/// comparing exact `L_open` (under `current_clauses`) against `U_hyp` (under `current_clauses` +
/// `candidate_constraints`), emitting a `ProposalTier::FundedDeskWork` move ONLY when
/// `prior_hold_prob * (U_hyp - L_open) > reading_cost + liquidity_decay_cost` and funded.
pub fn propose_semantic_reading_voi(
    pools: &[PoolBalance],
    books: &[InstrumentBook],
    req: SemanticReadingVoiRequest,
) -> Result<Option<CandidateMove>, ProposerError> {
    if !q_is_nonneg(&req.prior_hold_prob) || q_gt(&req.prior_hold_prob, &Q::one()) {
        return Err(ProposerError::InvalidInput(
            "prior_hold_prob must lie in [0, 1]".to_owned(),
        ));
    }
    let open = compile_semantic_scope(books.len(), &req.current_clauses, req.max_worlds)?;
    let open_bracket = solve_tier1_bracket(books, &open.certified_worlds, &[], None)?;

    let mut hyp_clauses = req.current_clauses;
    for c in req.candidate_constraints {
        hyp_clauses.push(SemanticClause {
            constraint: c,
            authority: ConstraintAuthority::Established,
        });
    }
    let hyp = compile_semantic_scope(books.len(), &hyp_clauses, req.max_worlds)?;
    let hyp_bracket = solve_tier1_bracket(books, &hyp.certified_worlds, &[], None)?;

    let l_open = if open_bracket.primal.lower_bound.is_positive() {
        open_bracket.primal.lower_bound
    } else {
        Q::zero()
    };
    let u_hyp = if hyp_bracket.dual.upper_bound.is_positive() {
        hyp_bracket.dual.upper_bound
    } else {
        Q::zero()
    };

    if !q_gt(&u_hyp, &l_open) {
        return Ok(None);
    }

    let gap = u_hyp.sub(&l_open);
    let expected_voi_gain = req.prior_hold_prob.mul(&gap);

    propose_desk_work_voi(
        pools,
        DeskWorkVoiRequest {
            id: req.id,
            cost_pool: req.cost_pool,
            current_lower_bound: l_open,
            current_upper_bound: u_hyp,
            expected_voi_gain,
            liquidity_decay_cost: req.liquidity_decay_cost,
            max_cost: req.reading_cost,
            expected_latency_secs: req.expected_latency_secs,
        },
    )
}
