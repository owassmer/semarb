//! Exact certificates for time-normalized policies over a declared joint transition model.
//!
//! A law is selected once for the whole trajectory. Its action-conditional probabilities
//! refer to the same structural outcomes in every state; neither the candidate nor the
//! upper witness may select a new posterior independently at each state. A candidate is a
//! common randomized policy, and indistinguishable information states have identical
//! decision probabilities.
//!
//! Rewards are derived from native pool cash paths, including fees and financing postings,
//! with maintenance checked at every prefix even for outcomes to which a law assigns zero
//! probability. Final pool holdings must match the declared successor in the model's native
//! or capital-normalized coordinates. A caller cannot submit an arbitrary expected log gain
//! or an unrelated successor. The certificate concerns this declared finite transition model.
//! Its production caller must establish its governing support, term/input transformation,
//! maintenance, elapsed-time, information and evidence-cut correspondence. The derived
//! Bellman rates bound finite-horizon expected log growth per expected elapsed time with
//! explicit initial/final bias corrections; an asymptotic claim also needs those corrections
//! to vanish after division by elapsed time.

use alloc::vec::Vec;

use crate::amount::ScalarExpr;
use crate::certificate::{RejectReason, Verdict, WitnessKind, WitnessLoc};
use crate::conservation::{
    check_cash_path, check_posting_term, check_posting_uniqueness, Occurrence, PostingKey,
    PostingTerm, TermPosting,
};
use crate::logarithm::{log_interval, LogInterval};
use crate::num::{Sign, Q};
use crate::opt::Opt;
use crate::policy_domain::{PolicyLawPoint, PolicyMomentDomain};

/// One segregated pool, valued in a common declared numeraire. Pool IDs cannot be duplicated.
#[derive(Clone, PartialEq, Eq)]
pub struct PolicyPool {
    pub pool_id: u64,
    pub unit_id: u64,
    pub opening_cash: Q,
    pub numeraire_rate: Q,
}

/// The normalized funding and information state on which the next decision is allowed to depend.
#[derive(Clone, PartialEq, Eq)]
pub struct PolicyState {
    pub information_class: u64,
    pub pools: Vec<PolicyPool>,
}

/// A potential or recorded posting is bound to its causing occurrence and published term.
/// The same conservation evaluator checks its amount; no reward or net cost is trusted.
#[derive(Clone, PartialEq, Eq)]
pub struct PolicyPosting {
    pub occurrence: Occurrence,
    pub term: PostingTerm,
    pub posting: TermPosting,
    /// Transformation law from the governing term's input semantics: when the capital
    /// template is multiplied by k > 0, Fixed inputs stay fixed and Capital inputs multiply
    /// by k. This belongs to the compiled model, not the optimizer's certificate witness.
    /// The scope compiler must bind this law to quantities/rates in the governing source.
    pub term_input_scaling: Vec<InputScaling>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum InputScaling {
    Fixed,
    Capital,
}

/// Exact coordinates in which a continuation state is represented.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PolicyCoordinates {
    /// A state is a capital-normalized template. Governing cash terms must be positively
    /// homogeneous under their declared input transformation, and closing native balances
    /// must reproduce the successor template up to one common positive capital scale.
    CapitalNormalized,
    /// A state contains actual native balances. Fixed fees, tick rounding and other
    /// nonhomogeneous terms are allowed, but closing balances must equal the successor
    /// balances exactly. A compiler can use these wealth-indexed states for such contracts.
    NativeBalances,
}

/// Signed credits/debits and required maintenance, in the pool's native accounting unit.
/// In CapitalNormalized coordinates these are template amounts that scale with capital;
/// the scope compiler must bind that maintenance law to the governing margin terms.
/// Fixed cash floors require NativeBalances states or a separately certified capital domain.
#[derive(Clone, PartialEq, Eq)]
pub struct PolicyPoolPath {
    pub postings: Vec<PolicyPosting>,
    pub maintenance: Vec<Q>,
}

/// A structural outcome. All outcomes are funded and valued, including probability-zero ones.
#[derive(Clone, PartialEq, Eq)]
pub struct PolicyClock {
    /// A constitutive lower bound in the model's one native clock unit.
    pub earliest: Q,
    /// No upper bound leaves delayed release in Gamma. It is not a timing forecast.
    pub latest: Opt<Q>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct PolicyOutcome {
    pub next_state: usize,
    pub clock: PolicyClock,
    /// Same pool order as every state in the model.
    pub pool_paths: Vec<PolicyPoolPath>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct PolicyAction {
    pub from_state: usize,
    /// Same decision ID means the same available act in indistinguishable information states.
    pub decision_id: u64,
    pub outcomes: Vec<PolicyOutcome>,
}

/// One region of persistent joint laws. Its coordinates cover every action and outcome
/// together; a shared lift retains cross-action and cross-state restrictions. The union of
/// these regions is K, independently of the structural cash paths and clocks in Gamma.
#[derive(Clone, PartialEq, Eq)]
pub struct PolicyLaw {
    pub law_id: u64,
    pub domain: PolicyMomentDomain,
}

#[derive(Clone, PartialEq, Eq)]
pub struct PolicyModel {
    pub coordinates: PolicyCoordinates,
    pub states: Vec<PolicyState>,
    pub actions: Vec<PolicyAction>,
    pub laws: Vec<PolicyLaw>,
}

/// A sufficient scaling certificate for a scalar expression. Zero has every homogeneous
/// degree; Fixed and Capital mean degree zero and one, respectively, for positive scales.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ExpressionScaling {
    Zero,
    Fixed,
    Capital,
}

fn common_scaling(a: ExpressionScaling, b: ExpressionScaling) -> Opt<ExpressionScaling> {
    match (a, b) {
        (ExpressionScaling::Zero, other) | (other, ExpressionScaling::Zero) => {
            Opt::Some { value: other }
        }
        (ExpressionScaling::Fixed, ExpressionScaling::Fixed) => Opt::Some {
            value: ExpressionScaling::Fixed,
        },
        (ExpressionScaling::Capital, ExpressionScaling::Capital) => Opt::Some {
            value: ExpressionScaling::Capital,
        },
        (ExpressionScaling::Fixed, ExpressionScaling::Capital)
        | (ExpressionScaling::Capital, ExpressionScaling::Fixed) => Opt::None,
    }
}

fn product_scaling(a: ExpressionScaling, b: ExpressionScaling) -> Opt<ExpressionScaling> {
    match (a, b) {
        (ExpressionScaling::Zero, _) | (_, ExpressionScaling::Zero) => Opt::Some {
            value: ExpressionScaling::Zero,
        },
        (ExpressionScaling::Fixed, other) | (other, ExpressionScaling::Fixed) => {
            Opt::Some { value: other }
        }
        (ExpressionScaling::Capital, ExpressionScaling::Capital) => Opt::None,
    }
}

/// Check a sufficient positive-homogeneity law without trusting observed sample values.
/// In particular, a constant native fee and rounding to a fixed cash quantum do not become
/// proportional fees merely because a caller evaluated them at one unit of capital.
/// Unsupported algebra can be compiled into NativeBalances states; None is not a claim
/// that no scaling identity exists for the expression.
pub fn expression_scaling(
    expression: &ScalarExpr<usize>,
    inputs: &[InputScaling],
) -> Opt<ExpressionScaling> {
    match expression {
        ScalarExpr::Const { value } => Opt::Some {
            value: if value.is_zero() {
                ExpressionScaling::Zero
            } else {
                ExpressionScaling::Fixed
            },
        },
        ScalarExpr::Input { name } => {
            if *name >= inputs.len() {
                return Opt::None;
            }
            Opt::Some {
                value: match inputs[*name] {
                    InputScaling::Fixed => ExpressionScaling::Fixed,
                    InputScaling::Capital => ExpressionScaling::Capital,
                },
            }
        }
        ScalarExpr::Neg { a } => expression_scaling(a, inputs),
        ScalarExpr::Add { a, b } | ScalarExpr::Least { a, b } | ScalarExpr::Greatest { a, b } => {
            match (expression_scaling(a, inputs), expression_scaling(b, inputs)) {
                (Opt::Some { value: left }, Opt::Some { value: right }) => {
                    common_scaling(left, right)
                }
                _ => Opt::None,
            }
        }
        ScalarExpr::Mul { a, b } => {
            match (expression_scaling(a, inputs), expression_scaling(b, inputs)) {
                (Opt::Some { value: left }, Opt::Some { value: right }) => {
                    product_scaling(left, right)
                }
                _ => Opt::None,
            }
        }
        ScalarExpr::DivOr { a, b, otherwise } => {
            match (
                expression_scaling(a, inputs),
                expression_scaling(b, inputs),
                expression_scaling(otherwise, inputs),
            ) {
                (
                    Opt::Some { value: numerator },
                    Opt::Some { value: denominator },
                    Opt::Some { value: fallback },
                ) => {
                    let quotient = match denominator {
                        ExpressionScaling::Zero => return Opt::Some { value: fallback },
                        ExpressionScaling::Fixed => numerator,
                        ExpressionScaling::Capital => match numerator {
                            ExpressionScaling::Zero => ExpressionScaling::Zero,
                            ExpressionScaling::Capital => ExpressionScaling::Fixed,
                            ExpressionScaling::Fixed => return Opt::None,
                        },
                    };
                    common_scaling(quotient, fallback)
                }
                _ => Opt::None,
            }
        }
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => match (expression_scaling(a, inputs), expression_scaling(b, inputs)) {
            (Opt::Some { value: left }, Opt::Some { value: right }) => {
                match common_scaling(left, right) {
                    Opt::None => Opt::None,
                    Opt::Some { value: _ } => match (
                        expression_scaling(when_le, inputs),
                        expression_scaling(otherwise, inputs),
                    ) {
                        (Opt::Some { value: yes }, Opt::Some { value: no }) => {
                            common_scaling(yes, no)
                        }
                        _ => Opt::None,
                    },
                }
            }
            _ => Opt::None,
        },
        ScalarExpr::Round {
            mode: _,
            quantum: _,
            a,
        } => match expression_scaling(a, inputs) {
            Opt::Some {
                value: ExpressionScaling::Zero,
            } => Opt::Some {
                value: ExpressionScaling::Zero,
            },
            Opt::Some {
                value: ExpressionScaling::Fixed,
            } => Opt::Some {
                value: ExpressionScaling::Fixed,
            },
            Opt::Some {
                value: ExpressionScaling::Capital,
            }
            | Opt::None => Opt::None,
        },
    }
}

fn check_posting_scaling(entry: &PolicyPosting, coordinates: PolicyCoordinates) -> Verdict<()> {
    match coordinates {
        PolicyCoordinates::NativeBalances => Verdict::Established { checked: () },
        PolicyCoordinates::CapitalNormalized => {
            if entry.term_input_scaling.len() != entry.term.input_count {
                return rejected(RejectReason::DimensionMismatch);
            }
            match expression_scaling(&entry.term.expression, &entry.term_input_scaling) {
                Opt::Some {
                    value: ExpressionScaling::Capital,
                }
                | Opt::Some {
                    value: ExpressionScaling::Zero,
                } => Verdict::Established { checked: () },
                Opt::Some {
                    value: ExpressionScaling::Fixed,
                }
                | Opt::None => rejected(RejectReason::PolicyScalingUnestablished),
            }
        }
    }
}

/// Quantities computed from the economic outcomes, never accepted as caller reward claims.
#[derive(Clone, PartialEq, Eq)]
pub struct PolicyActionMoments {
    pub gain_lower: Q,
    pub gain_upper: Q,
    pub duration: Q,
    pub next_state_probability: Vec<Q>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct PolicyWitness {
    /// One common policy across all joint laws, indexed by action.
    pub action_probability: Vec<Q>,
    /// One feasible member of each region. These are optimizer witnesses, never a replacement
    /// of the full region by sampled laws.
    pub law_lifts: Vec<Vec<Q>>,
    /// region -> state -> equality-row multiplier. The resulting lower Bellman bound holds
    /// throughout that whole joint region, not only at `law_lifts`.
    pub lower_domain_duals: Vec<Vec<Vec<Q>>>,
    /// law -> action. These nonnegative occupancies must be stationary, unit-time normalized,
    /// and proportional to the same candidate policy in every state.
    pub occupancy: Vec<Vec<Q>>,
    /// law -> state. Lower inequalities hold in every state, including unoccupied classes.
    pub lower_bias: Vec<Vec<Q>>,
    /// One actual member of the declared family supplies the all-action Bellman upper bound.
    pub upper_law: usize,
    pub upper_bias: Vec<Q>,
    pub lower_rate: Q,
    pub upper_rate: Q,
    pub maximum_gap: Q,
}

/// The exact brackets and the admitted common policy. No asymptotic rate is inferred from
/// a favorable stationary class alone: all-state lower and upper Bellman bounds were checked.
#[derive(Clone, PartialEq, Eq)]
pub struct CheckedPolicy {
    pub lower_rate: Q,
    pub upper_rate: Q,
    pub action_probability: Vec<Q>,
    pub stationary_gain_lower: Vec<Q>,
    pub stationary_gain_upper: Vec<Q>,
}

fn rejected<T>(reason: RejectReason) -> Verdict<T> {
    Verdict::Rejected { reason }
}

fn refuted<T>(kind: WitnessKind, loc: WitnessLoc, violation: Q) -> Verdict<T> {
    Verdict::Refuted {
        kind,
        loc,
        violation,
    }
}

/// A scalar Bellman comparison, shared by upper and lower checks and directly refined in Lean.
pub fn bellman_excess(gain: &Q, next_bias: &Q, current_bias: &Q, rate: &Q, duration: &Q) -> Q {
    gain.add(next_bias)
        .sub(current_bias)
        .sub(&rate.mul(duration))
}

/// Exact stationarity contribution of one action to one destination state.
pub fn flow_contribution(occupancy: &Q, outgoing: bool, probability: &Q) -> Q {
    let inflow = occupancy.mul(probability);
    if outgoing {
        occupancy.sub(&inflow)
    } else {
        inflow.neg()
    }
}

fn mass_contribution(occupancy: &Q, outgoing: bool) -> Q {
    if outgoing {
        occupancy.clone()
    } else {
        Q::zero()
    }
}

fn value_of_state(state: &PolicyState) -> Q {
    let mut wealth = Q::zero();
    let mut p = 0;
    while p < state.pools.len() {
        wealth = wealth.add(
            &state.pools[p]
                .opening_cash
                .mul(&state.pools[p].numeraire_rate),
        );
        p += 1;
    }
    wealth
}

fn pool_is_duplicate(state: &PolicyState, pool: usize) -> bool {
    let mut p = 0;
    while p < pool {
        if state.pools[p].pool_id == state.pools[pool].pool_id {
            return true;
        }
        p += 1;
    }
    false
}

fn check_state(state: &PolicyState, reference: &PolicyState) -> Verdict<Q> {
    if state.pools.len() != reference.pools.len() {
        return rejected(RejectReason::DimensionMismatch);
    }
    let mut p = 0;
    while p < state.pools.len() {
        let pool = &state.pools[p];
        if pool.pool_id != reference.pools[p].pool_id || pool.unit_id != reference.pools[p].unit_id
        {
            return rejected(RejectReason::PolicyModelMismatch);
        }
        if pool.opening_cash.is_negative() || !pool.numeraire_rate.is_positive() {
            return rejected(RejectReason::PolicyWealthNonPositive);
        }
        if pool_is_duplicate(state, p) {
            return rejected(RejectReason::DuplicatePool);
        }
        p += 1;
    }
    let value = value_of_state(state);
    if !value.is_positive() {
        return rejected(RejectReason::PolicyWealthNonPositive);
    }
    Verdict::Established { checked: value }
}

fn check_state_domains(model: &PolicyModel) -> Verdict<Vec<Q>> {
    if model.states.is_empty() || model.actions.is_empty() || model.laws.is_empty() {
        return rejected(RejectReason::EmptyInput);
    }
    if model.states[0].pools.is_empty() {
        return rejected(RejectReason::EmptyInput);
    }
    let mut values = Vec::new();
    let mut s = 0;
    while s < model.states.len() {
        match check_state(&model.states[s], &model.states[0]) {
            Verdict::Established { checked } => values.push(checked),
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => return refuted(kind, loc, violation),
            Verdict::Rejected { reason } => return rejected(reason),
        }
        s += 1;
    }
    Verdict::Established { checked: values }
}

fn checked_path_postings(
    path: &PolicyPoolPath,
    coordinates: PolicyCoordinates,
    action: usize,
    outcome: usize,
    pool: usize,
) -> Verdict<Vec<Q>> {
    // A term application is unique within one native accounting coordinate. The same
    // template may occur in a mutually exclusive outcome or a different pool.
    let keys = policy_posting_keys(path);
    match check_posting_uniqueness(&keys) {
        Verdict::Established { checked: _ } => {}
        Verdict::Rejected { reason } => return rejected(reason),
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => return refuted(kind, loc, violation),
    }
    checked_path_amounts(path, coordinates, action, outcome, pool)
}

fn checked_path_amounts(
    path: &PolicyPoolPath,
    coordinates: PolicyCoordinates,
    action: usize,
    outcome: usize,
    pool: usize,
) -> Verdict<Vec<Q>> {
    let mut signed_postings = Vec::new();
    let mut i = 0;
    while i < path.postings.len() {
        let entry = &path.postings[i];
        match check_posting_scaling(entry, coordinates) {
            Verdict::Established { checked: () } => {}
            Verdict::Rejected { reason } => return rejected(reason),
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => return refuted(kind, loc, violation),
        }
        match check_posting_term(&entry.posting, &entry.occurrence, &entry.term) {
            Verdict::Established { checked } => signed_postings.push(checked),
            Verdict::Rejected { reason } => return rejected(reason),
            Verdict::Refuted {
                kind,
                loc: _,
                violation,
            } => {
                return refuted(
                    kind,
                    WitnessLoc::PolicyPath {
                        action,
                        outcome,
                        pool,
                        prefix: i,
                    },
                    violation,
                );
            }
        }
        i += 1;
    }
    Verdict::Established {
        checked: signed_postings,
    }
}

fn policy_posting_keys(path: &PolicyPoolPath) -> Vec<PostingKey> {
    let mut keys = Vec::new();
    let mut i = 0;
    while i < path.postings.len() {
        keys.push(PostingKey {
            occurrence_id: path.postings[i].posting.occurrence_id,
            term_id: path.postings[i].posting.term_id,
        });
        i += 1;
    }
    keys
}

fn policy_terms_match(entry: &PolicyPosting, target: &PolicyPosting) -> bool {
    entry.term.id != target.term.id
        || (entry.term.input_count == target.term.input_count
            && entry.term.expression == target.term.expression
            && entry.term_input_scaling == target.term_input_scaling)
}

fn path_terms_match(path: &PolicyPoolPath, target: &PolicyPosting) -> bool {
    let mut i = 0;
    while i < path.postings.len() {
        if !policy_terms_match(&path.postings[i], target) {
            return false;
        }
        i += 1;
    }
    true
}

fn outcome_terms_match(outcome: &PolicyOutcome, target: &PolicyPosting) -> bool {
    let mut pool = 0;
    while pool < outcome.pool_paths.len() {
        if !path_terms_match(&outcome.pool_paths[pool], target) {
            return false;
        }
        pool += 1;
    }
    true
}

fn action_terms_match(action: &PolicyAction, target: &PolicyPosting) -> bool {
    let mut outcome = 0;
    while outcome < action.outcomes.len() {
        if !outcome_terms_match(&action.outcomes[outcome], target) {
            return false;
        }
        outcome += 1;
    }
    true
}

fn model_terms_match(model: &PolicyModel, target: &PolicyPosting) -> bool {
    let mut action = 0;
    while action < model.actions.len() {
        if !action_terms_match(&model.actions[action], target) {
            return false;
        }
        action += 1;
    }
    true
}

fn path_occurrences_match(path: &PolicyPoolPath, target: &Occurrence) -> bool {
    let mut i = 0;
    while i < path.postings.len() {
        let occurrence = &path.postings[i].occurrence;
        if occurrence.id == target.id {
            // Keep equality on the modeled extraction path; the generic Vec::ne
            // dictionary also reaches unrelated, opaque standard-library methods.
            let same_inputs = occurrence.inputs == target.inputs;
            if !same_inputs {
                return false;
            }
        }
        i += 1;
    }
    true
}

fn outcome_occurrences_match(outcome: &PolicyOutcome, target: &Occurrence) -> bool {
    let mut pool = 0;
    while pool < outcome.pool_paths.len() {
        if !path_occurrences_match(&outcome.pool_paths[pool], target) {
            return false;
        }
        pool += 1;
    }
    true
}

fn check_path_identities(
    model: &PolicyModel,
    outcome: &PolicyOutcome,
    path: &PolicyPoolPath,
) -> Verdict<()> {
    let mut i = 0;
    while i < path.postings.len() {
        let entry = &path.postings[i];
        if !model_terms_match(model, entry) {
            return rejected(RejectReason::PolicyTermConflict);
        }
        if !outcome_occurrences_match(outcome, &entry.occurrence) {
            return rejected(RejectReason::PolicyOccurrenceConflict);
        }
        i += 1;
    }
    Verdict::Established { checked: () }
}

fn check_outcome_identities(model: &PolicyModel, outcome: &PolicyOutcome) -> Verdict<()> {
    let mut pool = 0;
    while pool < outcome.pool_paths.len() {
        match check_path_identities(model, outcome, &outcome.pool_paths[pool]) {
            Verdict::Established { checked: () } => {}
            Verdict::Rejected { reason } => return rejected(reason),
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => return refuted(kind, loc, violation),
        }
        pool += 1;
    }
    Verdict::Established { checked: () }
}

fn check_action_identities(model: &PolicyModel, action: &PolicyAction) -> Verdict<()> {
    let mut outcome = 0;
    while outcome < action.outcomes.len() {
        match check_outcome_identities(model, &action.outcomes[outcome]) {
            Verdict::Established { checked: () } => {}
            Verdict::Rejected { reason } => return rejected(reason),
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => return refuted(kind, loc, violation),
        }
        outcome += 1;
    }
    Verdict::Established { checked: () }
}

/// A term identifier denotes one published expression, arity and input transformation
/// throughout the model. An occurrence denotes one input vector within a joint outcome,
/// including its different native pool coordinates. Alternative outcomes may instantiate
/// the same occurrence template differently.
fn check_policy_identities(model: &PolicyModel) -> Verdict<()> {
    let mut action = 0;
    while action < model.actions.len() {
        match check_action_identities(model, &model.actions[action]) {
            Verdict::Established { checked: () } => {}
            Verdict::Rejected { reason } => return rejected(reason),
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => return refuted(kind, loc, violation),
        }
        action += 1;
    }
    Verdict::Established { checked: () }
}

struct OutcomeCash {
    final_cash: Vec<Q>,
    wealth: Q,
}

fn outcome_cash(model: &PolicyModel, action: usize, outcome: usize) -> Verdict<OutcomeCash> {
    let act = &model.actions[action];
    let out = &act.outcomes[outcome];
    let state = &model.states[act.from_state];
    let next = &model.states[out.next_state];
    let mut final_cash = Vec::new();
    let mut wealth = Q::zero();
    let mut pool = 0;
    while pool < state.pools.len() {
        let path = &out.pool_paths[pool];
        let postings = match checked_path_postings(path, model.coordinates, action, outcome, pool) {
            Verdict::Established { checked } => checked,
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => return refuted(kind, loc, violation),
            Verdict::Rejected { reason } => return rejected(reason),
        };
        let cash = match check_cash_path(
            &state.pools[pool].opening_cash,
            &postings,
            &path.maintenance,
        ) {
            Verdict::Established { checked } => checked,
            Verdict::Rejected { reason } => return rejected(reason),
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => match loc {
                WitnessLoc::Index { index } => {
                    return refuted(
                        kind,
                        WitnessLoc::PolicyPath {
                            action,
                            outcome,
                            pool,
                            prefix: index,
                        },
                        violation,
                    )
                }
                WitnessLoc::Pair {
                    primary: _,
                    secondary: _,
                }
                | WitnessLoc::Triple {
                    primary: _,
                    secondary: _,
                    tertiary: _,
                }
                | WitnessLoc::Pool { pool_id: _ }
                | WitnessLoc::PolicyPath {
                    action: _,
                    outcome: _,
                    pool: _,
                    prefix: _,
                } => return rejected(RejectReason::PolicyModelMismatch),
            },
        };
        wealth = wealth.add(&cash.mul(&next.pools[pool].numeraire_rate));
        final_cash.push(cash);
        pool += 1;
    }
    Verdict::Established {
        checked: OutcomeCash { final_cash, wealth },
    }
}

fn check_successor_allocation(
    coordinates: PolicyCoordinates,
    next: &PolicyState,
    next_value: &Q,
    cash: &OutcomeCash,
    action: usize,
    outcome: usize,
) -> Verdict<()> {
    let mut pool = 0;
    while pool < cash.final_cash.len() {
        let discrepancy = match coordinates {
            PolicyCoordinates::CapitalNormalized => cash.final_cash[pool]
                .mul(next_value)
                .sub(&next.pools[pool].opening_cash.mul(&cash.wealth)),
            PolicyCoordinates::NativeBalances => {
                cash.final_cash[pool].sub(&next.pools[pool].opening_cash)
            }
        };
        if !discrepancy.is_zero() {
            return refuted(
                WitnessKind::PolicySuccessorAllocation,
                WitnessLoc::Triple {
                    primary: action,
                    secondary: outcome,
                    tertiary: pool,
                },
                discrepancy.abs(),
            );
        }
        pool += 1;
    }
    Verdict::Established { checked: () }
}

fn outcome_gain(
    model: &PolicyModel,
    state_values: &[Q],
    action: usize,
    outcome: usize,
    terms: u64,
) -> Verdict<LogInterval> {
    let act = &model.actions[action];
    let out = &act.outcomes[outcome];
    if out.next_state >= model.states.len() {
        return rejected(RejectReason::InvalidIndex);
    }
    if out.clock.earliest.is_negative() {
        return rejected(RejectReason::PolicyDurationNonPositive);
    }
    if let Opt::Some { value } = &out.clock.latest {
        if value.sub(&out.clock.earliest).is_negative() {
            return rejected(RejectReason::PolicyDurationNonPositive);
        }
    }
    if out.pool_paths.len() != model.states[act.from_state].pools.len() {
        return rejected(RejectReason::DimensionMismatch);
    }
    let cash = match outcome_cash(model, action, outcome) {
        Verdict::Established { checked } => checked,
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => return refuted(kind, loc, violation),
        Verdict::Rejected { reason } => return rejected(reason),
    };
    if !cash.wealth.is_positive() {
        return rejected(RejectReason::PolicyWealthNonPositive);
    }
    match check_successor_allocation(
        model.coordinates,
        &model.states[out.next_state],
        &state_values[out.next_state],
        &cash,
        action,
        outcome,
    ) {
        Verdict::Established { checked: () } => {}
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => return refuted(kind, loc, violation),
        Verdict::Rejected { reason } => return rejected(reason),
    }
    let factor = match &state_values[act.from_state] {
        Q::Of {
            sign: Sign::Pos,
            size,
        } => cash.wealth.over(Sign::Pos, size),
        Q::Zero
        | Q::Of {
            sign: Sign::Neg,
            size: _,
        } => return rejected(RejectReason::PolicyWealthNonPositive),
    };
    match log_interval(&factor, terms) {
        Opt::Some { value } => Verdict::Established { checked: value },
        Opt::None => rejected(RejectReason::PolicyWealthNonPositive),
    }
}

fn action_is_duplicate(model: &PolicyModel, action: usize) -> bool {
    let mut prior = 0;
    while prior < action {
        if model.actions[prior].from_state == model.actions[action].from_state
            && model.actions[prior].decision_id == model.actions[action].decision_id
        {
            return true;
        }
        prior += 1;
    }
    false
}

fn action_gains(
    model: &PolicyModel,
    state_values: &[Q],
    action: usize,
    terms: u64,
) -> Verdict<Vec<LogInterval>> {
    if model.actions[action].from_state >= model.states.len() {
        return rejected(RejectReason::InvalidIndex);
    }
    if model.actions[action].outcomes.is_empty() {
        return rejected(RejectReason::EmptyWorldSet);
    }
    if action_is_duplicate(model, action) {
        return rejected(RejectReason::PolicyModelMismatch);
    }
    let mut row = Vec::new();
    let mut outcome = 0;
    while outcome < model.actions[action].outcomes.len() {
        match outcome_gain(model, state_values, action, outcome, terms) {
            Verdict::Established { checked } => row.push(checked),
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => return refuted(kind, loc, violation),
            Verdict::Rejected { reason } => return rejected(reason),
        }
        outcome += 1;
    }
    Verdict::Established { checked: row }
}

fn law_is_duplicate(model: &PolicyModel, law: usize) -> bool {
    let mut prior = 0;
    while prior < law {
        if model.laws[prior].law_id == model.laws[law].law_id {
            return true;
        }
        prior += 1;
    }
    false
}

fn policy_zeros(length: usize) -> Vec<Q> {
    let mut values = Vec::new();
    let mut i = 0;
    while i < length {
        values.push(Q::zero());
        i += 1;
    }
    values
}

fn first_negative(values: &[Q]) -> Opt<usize> {
    let mut index = 0;
    while index < values.len() {
        if values[index].is_negative() {
            return Opt::Some { value: index };
        }
        index += 1;
    }
    Opt::None
}

fn law_action_moments(
    model: &PolicyModel,
    gains: &[Vec<LogInterval>],
    law: usize,
    action: usize,
    probabilities: &[Q],
    occupation: &[Q],
) -> Verdict<PolicyActionMoments> {
    let act = &model.actions[action];
    if probabilities.len() != act.outcomes.len() || occupation.len() != act.outcomes.len() {
        return rejected(RejectReason::DimensionMismatch);
    }
    match first_negative(probabilities) {
        Opt::None => {}
        Opt::Some { value } => {
            return refuted(
                WitnessKind::PolicyProbabilityNegative,
                WitnessLoc::Triple {
                    primary: law,
                    secondary: action,
                    tertiary: value,
                },
                probabilities[value].neg(),
            )
        }
    }
    match crate::policy_domain::check_action_occupation(&act.outcomes, probabilities, occupation) {
        Verdict::Established { checked: () } => {}
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => return refuted(kind, loc, violation),
        Verdict::Rejected { reason } => return rejected(reason),
    }
    let mut next_state_probability = policy_zeros(model.states.len());
    let mut mass = Q::zero();
    let mut gain_lower = Q::zero();
    let mut gain_upper = Q::zero();
    let mut duration = Q::zero();
    let mut outcome = 0;
    while outcome < act.outcomes.len() {
        let probability = &probabilities[outcome];
        mass = mass.add(probability);
        gain_lower = gain_lower.add(&probability.mul(&gains[action][outcome].lower));
        gain_upper = gain_upper.add(&probability.mul(&gains[action][outcome].upper));
        duration = duration.add(&occupation[outcome]);
        let next = act.outcomes[outcome].next_state;
        next_state_probability[next] = next_state_probability[next].add(probability);
        outcome += 1;
    }
    let mass_discrepancy = mass.sub(&Q::one());
    if !mass_discrepancy.is_zero() {
        return refuted(
            WitnessKind::PolicyProbabilityMass,
            WitnessLoc::Pair {
                primary: law,
                secondary: action,
            },
            mass_discrepancy.abs(),
        );
    }
    if !duration.is_positive() {
        return rejected(RejectReason::PolicyDurationNonPositive);
    }
    Verdict::Established {
        checked: PolicyActionMoments {
            gain_lower,
            gain_upper,
            duration,
            next_state_probability,
        },
    }
}

fn law_moments(
    model: &PolicyModel,
    gains: &[Vec<LogInterval>],
    law: usize,
    lift: &[Q],
) -> Verdict<Vec<PolicyActionMoments>> {
    if law_is_duplicate(model, law) {
        return rejected(RejectReason::PolicyModelMismatch);
    }
    let point = match crate::policy_domain::check_region_member(&model.laws[law].domain, lift) {
        Verdict::Established { checked } => checked,
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => return refuted(kind, loc, violation),
        Verdict::Rejected { reason } => return rejected(reason),
    };
    let mut row = Vec::new();
    let mut offset = 0;
    let mut action = 0;
    let mut stopped = false;
    let mut failure = Opt::None;
    while action < model.actions.len() && !stopped {
        match point_action_moments(model, gains, law, action, &point, offset) {
            Verdict::Established { checked } => row.push(checked),
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => {
                failure = Opt::Some {
                    value: refuted(kind, loc, violation),
                };
                stopped = true;
            }
            Verdict::Rejected { reason } => {
                failure = Opt::Some {
                    value: rejected(reason),
                };
                stopped = true;
            }
        }
        offset += model.actions[action].outcomes.len();
        action += 1;
    }
    match failure {
        Opt::Some { value } => value,
        Opt::None => {
            if offset != point.probability.len() || offset != point.occupation.len() {
                rejected(RejectReason::DimensionMismatch)
            } else {
                Verdict::Established { checked: row }
            }
        }
    }
}

fn point_action_moments(
    model: &PolicyModel,
    gains: &[Vec<LogInterval>],
    law: usize,
    action: usize,
    point: &PolicyLawPoint,
    offset: usize,
) -> Verdict<PolicyActionMoments> {
    match point_action(point, offset, model.actions[action].outcomes.len()) {
        Opt::Some {
            value: (probability, occupation),
        } => law_action_moments(model, gains, law, action, &probability, &occupation),
        Opt::None => rejected(RejectReason::DimensionMismatch),
    }
}

fn point_action(point: &PolicyLawPoint, offset: usize, length: usize) -> Opt<(Vec<Q>, Vec<Q>)> {
    if offset > point.probability.len()
        || length > point.probability.len() - offset
        || point.probability.len() != point.occupation.len()
    {
        return Opt::None;
    }
    let mut probability = Vec::new();
    let mut occupation = Vec::new();
    let mut index = 0;
    while index < length {
        probability.push(point.probability[offset + index].clone());
        occupation.push(point.occupation[offset + index].clone());
        index += 1;
    }
    Opt::Some {
        value: (probability, occupation),
    }
}

fn all_action_gains(
    model: &PolicyModel,
    state_values: &[Q],
    terms: u64,
) -> Verdict<Vec<Vec<LogInterval>>> {
    let mut gains = Vec::new();
    let mut action = 0;
    while action < model.actions.len() {
        match action_gains(model, state_values, action, terms) {
            Verdict::Established { checked } => gains.push(checked),
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => return refuted(kind, loc, violation),
            Verdict::Rejected { reason } => return rejected(reason),
        }
        action += 1;
    }
    Verdict::Established { checked: gains }
}

fn all_law_moments(
    model: &PolicyModel,
    gains: &[Vec<LogInterval>],
    lifts: &[Vec<Q>],
) -> Verdict<Vec<Vec<PolicyActionMoments>>> {
    if lifts.len() != model.laws.len() {
        return rejected(RejectReason::DimensionMismatch);
    }
    let mut moments = Vec::new();
    let mut law = 0;
    while law < model.laws.len() {
        match law_moments(model, gains, law, &lifts[law]) {
            Verdict::Established { checked } => moments.push(checked),
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => return refuted(kind, loc, violation),
            Verdict::Rejected { reason } => return rejected(reason),
        }
        law += 1;
    }
    Verdict::Established { checked: moments }
}

/// Derive every law's gains, holding times and transition probabilities from one economic model.
/// Funding is evaluated before probabilities, so assigning a losing path probability zero cannot
/// remove it from structural solvency checks.
pub fn derive_policy_gains(model: &PolicyModel, terms: u64) -> Verdict<Vec<Vec<LogInterval>>> {
    let state_values = match check_state_domains(model) {
        Verdict::Established { checked } => checked,
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => return refuted(kind, loc, violation),
        Verdict::Rejected { reason } => return rejected(reason),
    };
    match check_policy_identities(model) {
        Verdict::Established { checked: () } => {}
        Verdict::Rejected { reason } => return rejected(reason),
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => return refuted(kind, loc, violation),
    }
    all_action_gains(model, &state_values, terms)
}

/// Evaluate source-checked economic paths at supplied whole-region members. These moments
/// generate proposals; region-wide Bellman duals remain mandatory for policy admission.
pub fn derive_policy_moments(
    model: &PolicyModel,
    lifts: &[Vec<Q>],
    terms: u64,
) -> Verdict<Vec<Vec<PolicyActionMoments>>> {
    let gains = match derive_policy_gains(model, terms) {
        Verdict::Established { checked } => checked,
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => return refuted(kind, loc, violation),
        Verdict::Rejected { reason } => return rejected(reason),
    };
    all_law_moments(model, &gains, lifts)
}

fn expected_bias(probabilities: &[Q], bias: &[Q]) -> Q {
    let mut value = Q::zero();
    let mut s = 0;
    while s < probabilities.len() {
        value = value.add(&probabilities[s].mul(&bias[s]));
        s += 1;
    }
    value
}

fn matching_action(model: &PolicyModel, state: usize, decision: u64) -> Opt<usize> {
    let mut action = 0;
    while action < model.actions.len() {
        if model.actions[action].from_state == state
            && model.actions[action].decision_id == decision
        {
            return Opt::Some { value: action };
        }
        action += 1;
    }
    Opt::None
}

fn action_information_matches(model: &PolicyModel, policy: &[Q], action: usize) -> bool {
    let act = &model.actions[action];
    let mut state = 0;
    while state < model.states.len() {
        if model.states[state].information_class == model.states[act.from_state].information_class {
            match matching_action(model, state, act.decision_id) {
                Opt::None => return false,
                Opt::Some { value } => {
                    if !policy[value].sub(&policy[action]).is_zero() {
                        return false;
                    }
                }
            }
        }
        state += 1;
    }
    true
}

fn check_state_policy(model: &PolicyModel, policy: &[Q], state: usize) -> Verdict<()> {
    let mut mass = Q::zero();
    let mut action = 0;
    while action < model.actions.len() {
        if model.actions[action].from_state == state {
            mass = mass.add(&policy[action]);
            if !action_information_matches(model, policy, action) {
                return rejected(RejectReason::PolicyInformationMismatch);
            }
        }
        action += 1;
    }
    let mass_discrepancy = mass.sub(&Q::one());
    if !mass_discrepancy.is_zero() {
        return refuted(
            WitnessKind::PolicyActionWeight,
            WitnessLoc::Index { index: state },
            mass_discrepancy.abs(),
        );
    }
    Verdict::Established { checked: () }
}

fn check_policy_nonnegative(policy: &[Q]) -> Verdict<()> {
    let mut action = 0;
    while action < policy.len() {
        if policy[action].is_negative() {
            return refuted(
                WitnessKind::PolicyActionWeight,
                WitnessLoc::Index { index: action },
                policy[action].neg(),
            );
        }
        action += 1;
    }
    Verdict::Established { checked: () }
}

fn check_information_policy(model: &PolicyModel, policy: &[Q]) -> Verdict<()> {
    if policy.len() != model.actions.len() {
        return rejected(RejectReason::DimensionMismatch);
    }
    match check_policy_nonnegative(policy) {
        Verdict::Established { checked: () } => {}
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => return refuted(kind, loc, violation),
        Verdict::Rejected { reason } => return rejected(reason),
    }
    let mut state = 0;
    while state < model.states.len() {
        match check_state_policy(model, policy, state) {
            Verdict::Established { checked: () } => {}
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => return refuted(kind, loc, violation),
            Verdict::Rejected { reason } => return rejected(reason),
        }
        state += 1;
    }
    Verdict::Established { checked: () }
}

struct PolicyLawGains {
    lower: Q,
    upper: Q,
}

fn check_occupancy_totals(
    model: &PolicyModel,
    witness: &PolicyWitness,
    moments: &[PolicyActionMoments],
    law: usize,
) -> Verdict<PolicyLawGains> {
    let mut time = Q::zero();
    let mut lower = Q::zero();
    let mut upper = Q::zero();
    let mut action = 0;
    while action < model.actions.len() {
        let occupancy = &witness.occupancy[law][action];
        if occupancy.is_negative() {
            return refuted(
                WitnessKind::PolicyOccupancyNegative,
                WitnessLoc::Pair {
                    primary: law,
                    secondary: action,
                },
                occupancy.neg(),
            );
        }
        time = time.add(&occupancy.mul(&moments[action].duration));
        lower = lower.add(&occupancy.mul(&moments[action].gain_lower));
        upper = upper.add(&occupancy.mul(&moments[action].gain_upper));
        action += 1;
    }
    let time_discrepancy = time.sub(&Q::one());
    if !time_discrepancy.is_zero() {
        return refuted(
            WitnessKind::PolicyTimeNormalization,
            WitnessLoc::Index { index: law },
            time_discrepancy.abs(),
        );
    }
    Verdict::Established {
        checked: PolicyLawGains { lower, upper },
    }
}

struct PolicyStateTotals {
    flow: Q,
    mass: Q,
    lower_excess: Q,
}

fn policy_action_lower_excess(
    model: &PolicyModel,
    witness: &PolicyWitness,
    moments: &[PolicyActionMoments],
    law: usize,
    state: usize,
    action: usize,
) -> Q {
    if model.actions[action].from_state != state {
        return Q::zero();
    }
    let moment = &moments[action];
    let next_bias = expected_bias(&moment.next_state_probability, &witness.lower_bias[law]);
    let excess = bellman_excess(
        &moment.gain_lower,
        &next_bias,
        &witness.lower_bias[law][state],
        &witness.lower_rate,
        &moment.duration,
    );
    witness.action_probability[action].mul(&excess)
}

fn policy_state_totals(
    model: &PolicyModel,
    witness: &PolicyWitness,
    moments: &[PolicyActionMoments],
    law: usize,
    state: usize,
) -> PolicyStateTotals {
    let mut flow = Q::zero();
    let mut mass = Q::zero();
    let mut lower_excess = Q::zero();
    let mut action = 0;
    while action < model.actions.len() {
        let act = &model.actions[action];
        let moment = &moments[action];
        flow = flow.add(&flow_contribution(
            &witness.occupancy[law][action],
            act.from_state == state,
            &moment.next_state_probability[state],
        ));
        let state_mass =
            mass_contribution(&witness.occupancy[law][action], act.from_state == state);
        mass = mass.add(&state_mass);
        lower_excess = lower_excess.add(&policy_action_lower_excess(
            model, witness, moments, law, state, action,
        ));
        action += 1;
    }
    PolicyStateTotals {
        flow,
        mass,
        lower_excess,
    }
}

fn check_occupancy_policy(
    model: &PolicyModel,
    witness: &PolicyWitness,
    mass: &Q,
    law: usize,
    state: usize,
) -> Verdict<()> {
    let mut action = 0;
    while action < model.actions.len() {
        if model.actions[action].from_state == state {
            let discrepancy =
                witness.occupancy[law][action].sub(&mass.mul(&witness.action_probability[action]));
            if !discrepancy.is_zero() {
                return refuted(
                    WitnessKind::PolicyActionWeight,
                    WitnessLoc::Pair {
                        primary: law,
                        secondary: action,
                    },
                    discrepancy.abs(),
                );
            }
        }
        action += 1;
    }
    Verdict::Established { checked: () }
}

fn check_policy_state(
    model: &PolicyModel,
    witness: &PolicyWitness,
    moments: &[PolicyActionMoments],
    law: usize,
    state: usize,
) -> Verdict<()> {
    let totals = policy_state_totals(model, witness, moments, law, state);
    if !totals.flow.is_zero() {
        return refuted(
            WitnessKind::PolicyStationarity,
            WitnessLoc::Pair {
                primary: law,
                secondary: state,
            },
            totals.flow.abs(),
        );
    }
    if totals.lower_excess.is_negative() {
        return refuted(
            WitnessKind::PolicyBellmanLower,
            WitnessLoc::Pair {
                primary: law,
                secondary: state,
            },
            totals.lower_excess.neg(),
        );
    }
    check_occupancy_policy(model, witness, &totals.mass, law, state)
}

fn check_policy_law(
    model: &PolicyModel,
    witness: &PolicyWitness,
    moments: &[PolicyActionMoments],
    law: usize,
) -> Verdict<PolicyLawGains> {
    if witness.occupancy[law].len() != model.actions.len()
        || witness.lower_bias[law].len() != model.states.len()
    {
        return rejected(RejectReason::DimensionMismatch);
    }
    let totals = match check_occupancy_totals(model, witness, moments, law) {
        Verdict::Established { checked } => checked,
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => return refuted(kind, loc, violation),
        Verdict::Rejected { reason } => return rejected(reason),
    };
    let mut state = 0;
    let mut failure = Opt::None;
    let mut stopped = false;
    while state < model.states.len() && !stopped {
        match check_policy_state(model, witness, moments, law, state) {
            Verdict::Established { checked: () } => {}
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => {
                failure = Opt::Some {
                    value: refuted(kind, loc, violation),
                };
                stopped = true;
            }
            Verdict::Rejected { reason } => {
                failure = Opt::Some {
                    value: rejected(reason),
                };
                stopped = true;
            }
        }
        state += 1;
    }
    match failure {
        Opt::None => Verdict::Established { checked: totals },
        Opt::Some { value } => value,
    }
}

struct PolicyStationaryGains {
    lower: Vec<Q>,
    upper: Vec<Q>,
}

fn check_all_policy_laws(
    model: &PolicyModel,
    witness: &PolicyWitness,
    moments: &[Vec<PolicyActionMoments>],
) -> Verdict<PolicyStationaryGains> {
    let mut lower = Vec::new();
    let mut upper = Vec::new();
    let mut law = 0;
    let mut failure = Opt::None;
    let mut stopped = false;
    while law < model.laws.len() && !stopped {
        match check_policy_law(model, witness, &moments[law], law) {
            Verdict::Established { checked } => {
                lower.push(checked.lower);
                upper.push(checked.upper);
            }
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => {
                failure = Opt::Some {
                    value: refuted(kind, loc, violation),
                };
                stopped = true;
            }
            Verdict::Rejected { reason } => {
                failure = Opt::Some {
                    value: rejected(reason),
                };
                stopped = true;
            }
        }
        law += 1;
    }
    match failure {
        Opt::None => Verdict::Established {
            checked: PolicyStationaryGains { lower, upper },
        },
        Opt::Some { value } => value,
    }
}

fn check_policy_upper(
    model: &PolicyModel,
    witness: &PolicyWitness,
    moments: &[PolicyActionMoments],
) -> Verdict<()> {
    let mut action = 0;
    while action < model.actions.len() {
        let moment = &moments[action];
        let next_bias = expected_bias(&moment.next_state_probability, &witness.upper_bias);
        let excess = bellman_excess(
            &moment.gain_upper,
            &next_bias,
            &witness.upper_bias[model.actions[action].from_state],
            &witness.upper_rate,
            &moment.duration,
        );
        if excess.is_positive() {
            return refuted(
                WitnessKind::PolicyBellmanUpper,
                WitnessLoc::Pair {
                    primary: witness.upper_law,
                    secondary: action,
                },
                excess,
            );
        }
        action += 1;
    }
    Verdict::Established { checked: () }
}

/// Check a common policy lower rate and a global upper rate for a whole-law family.
/// The gap is in log-wealth per unit of the declared elapsed-time coordinate.
pub fn check_policy_certificate(
    model: &PolicyModel,
    witness: &PolicyWitness,
    terms: u64,
) -> Verdict<CheckedPolicy> {
    let path_gains = match derive_policy_gains(model, terms) {
        Verdict::Established { checked } => checked,
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => return refuted(kind, loc, violation),
        Verdict::Rejected { reason } => return rejected(reason),
    };
    let moments = match all_law_moments(model, &path_gains, &witness.law_lifts) {
        Verdict::Established { checked } => checked,
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => return refuted(kind, loc, violation),
        Verdict::Rejected { reason } => return rejected(reason),
    };
    if witness.occupancy.len() != model.laws.len()
        || witness.lower_bias.len() != model.laws.len()
        || witness.upper_bias.len() != model.states.len()
    {
        return rejected(RejectReason::DimensionMismatch);
    }
    if witness.upper_law >= model.laws.len() {
        return rejected(RejectReason::PolicyLawUncovered);
    }
    if witness.maximum_gap.is_negative() {
        return rejected(RejectReason::NegativeQuantity);
    }
    match check_information_policy(model, &witness.action_probability) {
        Verdict::Established { checked: () } => {}
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => return refuted(kind, loc, violation),
        Verdict::Rejected { reason } => return rejected(reason),
    }
    match crate::policy_domain::check_lower_regions(model, &path_gains, witness) {
        Verdict::Established { checked: () } => {}
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => return refuted(kind, loc, violation),
        Verdict::Rejected { reason } => return rejected(reason),
    }
    let gains = match check_all_policy_laws(model, witness, &moments) {
        Verdict::Established { checked } => checked,
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => return refuted(kind, loc, violation),
        Verdict::Rejected { reason } => return rejected(reason),
    };
    match check_policy_upper(model, witness, &moments[witness.upper_law]) {
        Verdict::Established { checked: () } => {}
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => return refuted(kind, loc, violation),
        Verdict::Rejected { reason } => return rejected(reason),
    }
    let gap = witness.upper_rate.sub(&witness.lower_rate);
    if gap.is_negative() {
        return rejected(RejectReason::WeakDualityViolated);
    }
    let over = gap.sub(&witness.maximum_gap);
    if over.is_positive() {
        return refuted(
            WitnessKind::PolicyGrowthGap,
            WitnessLoc::Index { index: 0 },
            over,
        );
    }
    Verdict::Established {
        checked: CheckedPolicy {
            lower_rate: witness.lower_rate.clone(),
            upper_rate: witness.upper_rate.clone(),
            action_probability: witness.action_probability.clone(),
            stationary_gain_lower: gains.lower,
            stationary_gain_upper: gains.upper,
        },
    }
}
