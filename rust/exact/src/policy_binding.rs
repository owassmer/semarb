//! Bind a certified policy action to one complete native execution plan.
//!
//! The source compiler owns the model and native plans. Search supplies a policy witness;
//! it cannot replace the model's cash paths, invent another plan, or execute the union of
//! alternatives in a randomized policy. Source interpretation and the recorded entropy's
//! independence are evidence premises; neither is established by nonempty identifiers.

use alloc::vec::Vec;

use crate::certificate::{
    check_pool_funding, CertPoolBalance, CertPoolEntry, RejectReason, Verdict,
};
use crate::liquidity::{
    check_shared_liquidity, LiquidityAdmission, ResourceCapacity, RouteCapacity, RouteUse,
};
use crate::num::{Cmp, Q};
use crate::opt::Opt;
use crate::policy_certificate::{PolicyModel, PolicyOutcome, PolicyPosting};

#[derive(Clone, PartialEq, Eq)]
pub struct PolicyPostingRef {
    pub pool_id: u64,
    pub occurrence_id: u64,
    pub term_id: u64,
}

/// One native act within a joint plan. A non-order act can have no displayed-book use.
/// Every structural outcome lists this act's complete source-compiled cash occurrences.
#[derive(Clone, PartialEq, Eq)]
pub struct PolicyPlanLeg {
    pub act_id: u64,
    pub route_uses: Vec<RouteUse>,
    pub pool_debits: Vec<CertPoolEntry>,
    pub outcome_postings: Vec<Vec<PolicyPostingRef>>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct PolicyPlanBinding {
    pub action: usize,
    pub legs: Vec<PolicyPlanLeg>,
}

/// A uniform rational draw is recorded before execution and reused during replay. Producing
/// an unbiased draw for rational masses requires exact integer rejection sampling; hashing
/// the market state does not establish that probability law.
#[derive(Clone, PartialEq, Eq)]
pub struct RecordedPolicyChoice {
    pub state: usize,
    pub draw: Q,
}

fn ref_matches(reference: &PolicyPostingRef, pool: u64, occurrence: u64, term: u64) -> bool {
    reference.pool_id == pool && reference.occurrence_id == occurrence && reference.term_id == term
}

fn refs_count(references: &[PolicyPostingRef], reference: &PolicyPostingRef) -> usize {
    let mut count = 0;
    let mut entry = 0;
    while entry < references.len() {
        if ref_matches(
            &references[entry],
            reference.pool_id,
            reference.occurrence_id,
            reference.term_id,
        ) {
            count += 1;
        }
        entry += 1;
    }
    count
}

fn plan_ref_count(plan: &PolicyPlanBinding, outcome: usize, reference: &PolicyPostingRef) -> usize {
    let mut count = 0;
    let mut leg = 0;
    while leg < plan.legs.len() {
        count += refs_count(&plan.legs[leg].outcome_postings[outcome], reference);
        leg += 1;
    }
    count
}

fn postings_count(pool_id: u64, postings: &[PolicyPosting], reference: &PolicyPostingRef) -> usize {
    let mut count = 0;
    let mut posting = 0;
    while posting < postings.len() {
        let found = &postings[posting].posting;
        if ref_matches(reference, pool_id, found.occurrence_id, found.term_id) {
            count += 1;
        }
        posting += 1;
    }
    count
}

fn model_ref_count(
    model: &PolicyModel,
    action: usize,
    outcome: usize,
    reference: &PolicyPostingRef,
) -> usize {
    let state = model.actions[action].from_state;
    let paths = &model.actions[action].outcomes[outcome].pool_paths;
    let mut count = 0;
    let mut pool = 0;
    while pool < paths.len() {
        count += postings_count(
            model.states[state].pools[pool].pool_id,
            &paths[pool].postings,
            reference,
        );
        pool += 1;
    }
    count
}

fn outcomes_have_pool_count(outcomes: &[PolicyOutcome], pool_count: usize) -> bool {
    let mut outcome = 0;
    while outcome < outcomes.len() {
        if outcomes[outcome].pool_paths.len() != pool_count {
            return false;
        }
        outcome += 1;
    }
    true
}

fn acts_distinct(legs: &[PolicyPlanLeg], index: usize) -> bool {
    let mut earlier = 0;
    while earlier < index {
        if legs[earlier].act_id == legs[index].act_id {
            return false;
        }
        earlier += 1;
    }
    true
}

fn legs_have_shape(legs: &[PolicyPlanLeg], outcomes: usize) -> bool {
    let mut leg = 0;
    while leg < legs.len() {
        if legs[leg].outcome_postings.len() != outcomes || !acts_distinct(legs, leg) {
            return false;
        }
        leg += 1;
    }
    true
}

fn plan_shape_matches(model: &PolicyModel, plan: &PolicyPlanBinding) -> bool {
    if plan.action >= model.actions.len() {
        return false;
    }
    let action = &model.actions[plan.action];
    if action.from_state >= model.states.len() {
        return false;
    }
    let pool_count = model.states[action.from_state].pools.len();
    outcomes_have_pool_count(&action.outcomes, pool_count)
        && legs_have_shape(&plan.legs, action.outcomes.len())
}

fn leg_postings_match(
    model: &PolicyModel,
    plan: &PolicyPlanBinding,
    outcome: usize,
    leg: usize,
) -> bool {
    let references = &plan.legs[leg].outcome_postings[outcome];
    let mut entry = 0;
    while entry < references.len() {
        let reference = &references[entry];
        if plan_ref_count(plan, outcome, reference) != 1
            || model_ref_count(model, plan.action, outcome, reference) != 1
        {
            return false;
        }
        entry += 1;
    }
    true
}

fn native_postings_match(model: &PolicyModel, plan: &PolicyPlanBinding, outcome: usize) -> bool {
    let mut leg = 0;
    while leg < plan.legs.len() {
        if !leg_postings_match(model, plan, outcome, leg) {
            return false;
        }
        leg += 1;
    }
    true
}

fn pool_postings_match(
    plan: &PolicyPlanBinding,
    outcome: usize,
    pool_id: u64,
    postings: &[PolicyPosting],
) -> bool {
    let mut posting = 0;
    while posting < postings.len() {
        let found = &postings[posting].posting;
        let reference = PolicyPostingRef {
            pool_id,
            occurrence_id: found.occurrence_id,
            term_id: found.term_id,
        };
        if plan_ref_count(plan, outcome, &reference) != 1 {
            return false;
        }
        posting += 1;
    }
    true
}

fn model_postings_match(model: &PolicyModel, plan: &PolicyPlanBinding, outcome: usize) -> bool {
    let action = &model.actions[plan.action];
    let paths = &action.outcomes[outcome].pool_paths;
    let pools = &model.states[action.from_state].pools;
    let mut pool = 0;
    while pool < paths.len() {
        if !pool_postings_match(plan, outcome, pools[pool].pool_id, &paths[pool].postings) {
            return false;
        }
        pool += 1;
    }
    true
}

fn plan_postings_match(model: &PolicyModel, plan: &PolicyPlanBinding) -> bool {
    let outcomes = model.actions[plan.action].outcomes.len();
    let mut outcome = 0;
    while outcome < outcomes {
        if !native_postings_match(model, plan, outcome)
            || !model_postings_match(model, plan, outcome)
        {
            return false;
        }
        outcome += 1;
    }
    true
}

fn actions_distinct(plans: &[PolicyPlanBinding], index: usize) -> bool {
    let mut previous = 0;
    while previous < index {
        if plans[previous].action == plans[index].action {
            return false;
        }
        previous += 1;
    }
    true
}

fn all_plans_match(model: &PolicyModel, plans: &[PolicyPlanBinding]) -> bool {
    let mut i = 0;
    while i < plans.len() {
        if !plan_shape_matches(model, &plans[i])
            || !actions_distinct(plans, i)
            || !plan_postings_match(model, &plans[i])
        {
            return false;
        }
        i += 1;
    }
    true
}

/// Establish a bijection between model actions and complete native plans, and between each
/// outcome's certified cash postings and the native acts that cause them. Idle actions may
/// have an empty plan only when their certified cash paths also contain no postings.
pub fn check_policy_bindings(model: &PolicyModel, plans: &[PolicyPlanBinding]) -> Verdict<usize> {
    if plans.len() != model.actions.len() {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    if !all_plans_match(model, plans) {
        return Verdict::Rejected {
            reason: RejectReason::PolicyModelMismatch,
        };
    }
    Verdict::Established {
        checked: plans.len(),
    }
}

/// Select exactly one policy action at the recorded state. The whole row is validated even
/// after the draw's interval has been located, so a malformed tail cannot evade admission.
fn choose_interval(
    draw: &Q,
    cumulative: &Q,
    next: &Q,
    selected: Opt<usize>,
    index: usize,
) -> Opt<usize> {
    if !matches!(draw.compare(cumulative), Cmp::Less) && matches!(draw.compare(next), Cmp::Less) {
        Opt::Some { value: index }
    } else {
        selected
    }
}

/// Information-row membership for a finite set of current complete alternatives. This is
/// sampling metadata only: it contains no financial states, outcomes, laws or state quotient.
#[derive(Clone)]
pub struct ChoiceDomain {
    pub states: usize,
    pub actions: Vec<usize>,
}

/// A single current information row, with every proposed complete plan represented once.
pub fn choice_row(alternatives: usize) -> ChoiceDomain {
    let mut actions = Vec::new();
    let mut i = 0;
    while i < alternatives {
        actions.push(0);
        i += 1;
    }
    ChoiceDomain { states: 1, actions }
}

pub fn check_policy_choice(
    model: &ChoiceDomain,
    probabilities: &[Q],
    choice: &RecordedPolicyChoice,
) -> Verdict<usize> {
    if choice.state >= model.states || probabilities.len() != model.actions.len() {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    if choice.draw.is_negative() || !matches!(choice.draw.compare(&Q::one()), Cmp::Less) {
        return Verdict::Rejected {
            reason: RejectReason::InvalidProbabilityLaw,
        };
    }
    let mut cumulative = Q::zero();
    let mut selected = Opt::None;
    let mut i = 0;
    while i < model.actions.len() {
        if model.actions[i] == choice.state {
            if probabilities[i].is_negative() {
                return Verdict::Rejected {
                    reason: RejectReason::InvalidProbabilityLaw,
                };
            }
            let next = cumulative.add(&probabilities[i]);
            selected = choose_interval(&choice.draw, &cumulative, &next, selected, i);
            cumulative = next;
        }
        i += 1;
    }
    if !matches!(cumulative.compare(&Q::one()), Cmp::Equal) {
        return Verdict::Rejected {
            reason: RejectReason::InvalidProbabilityLaw,
        };
    }
    match selected {
        Opt::None => Verdict::Rejected {
            reason: RejectReason::PolicyModelMismatch,
        },
        Opt::Some { value } => Verdict::Established { checked: value },
    }
}

/// Check the selected plan's complete capacity use against the current authoritative books.
/// Alternative randomized plans are not unioned: only the actually selected plan executes.
pub fn check_policy_plan_liquidity(
    plan: &PolicyPlanBinding,
    resources: &[ResourceCapacity],
    routes: &[RouteCapacity],
    reserved: &[RouteUse],
) -> Verdict<LiquidityAdmission> {
    let mut proposed = Vec::new();
    let mut leg = 0;
    while leg < plan.legs.len() {
        let mut use_index = 0;
        while use_index < plan.legs[leg].route_uses.len() {
            proposed.push(plan.legs[leg].route_uses[use_index].clone());
            use_index += 1;
        }
        leg += 1;
    }
    check_shared_liquidity(resources, routes, reserved, &proposed)
}

pub fn check_policy_plan_funding(
    plan: &PolicyPlanBinding,
    pools: &[CertPoolBalance],
) -> Verdict<Q> {
    let mut proposed = Vec::new();
    let mut leg = 0;
    while leg < plan.legs.len() {
        let mut entry = 0;
        while entry < plan.legs[leg].pool_debits.len() {
            proposed.push(plan.legs[leg].pool_debits[entry].clone());
            entry += 1;
        }
        leg += 1;
    }
    check_pool_funding(pools, &proposed, &[])
}
