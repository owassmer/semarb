//! Policies constructed from the private native source operator.
//!
//! The optimizer supplies feedback and proof witnesses. The source compiler retains the
//! original state, every native event and its complete cash prefixes; no supplied model or
//! evidence label can replace that program.

use super::law::NativeLawDomain;
use super::operator::{
    NativeControlFamily, NativeControlProof, NativeControlRoute, NativeOperator,
};
use super::{
    EconomicInput, NativeOrder, NativePlanSelection, SelectedOrder, qs, scalar_expression_json,
};
use crate::policy_entropy::{PolicyEntropyContext, PolicyEntropyReceipt};
use exact::amount::ScalarExpr;
use exact::certificate::{CertPoolBalance, CertPoolEntry, check_pool_funding};
use exact::num::{Cmp, Q};
use exact::opt::Opt;
use exact::policy_invariant::{ImplicationProof, InvariantProgram, StateConstraint};
use exact::policy_map_program::{MapInvariantWitness, MapProgram};
use exact::policy_operator::{add_expression, constant_expression, subtract_expression};
use exact::policy_residual::PolicyResidual;
use proposer::invariant::{PoolSolvency, funded_policy_constraints};
use proposer::policy_growth::{BellmanSearch, MapGrowthCandidate, rank_map_growth_candidates};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

pub(super) struct NativePolicy {
    pub program: InvariantProgram,
    pub maps: MapProgram,
    pub witness: MapInvariantWitness,
    pub growth: exact::policy_growth::PolicyGrowthWitness,
    controls: Vec<(usize, ScalarExpr<usize>)>,
    source_digest: [u8; 32],
    program_digest: [u8; 32],
    cut: u64,
    masses: Vec<Q>,
    original_control_digest: [u8; 32],
    control_domain: Vec<StateConstraint>,
    control_guards: Vec<NativeControlProof>,
    capital: PolicyCapital,
    search: Value,
    law: NativeLawDomain,
}

struct NativeCandidate {
    program: InvariantProgram,
    maps: MapProgram,
    witness: MapInvariantWitness,
    growth: exact::policy_growth::PolicyGrowthWitness,
    controls: Vec<(usize, ScalarExpr<usize>)>,
    control_guards: Vec<NativeControlProof>,
    capital: PolicyCapital,
    growth_search: Vec<String>,
}

#[derive(Clone)]
struct CashBuffer {
    coordinate: usize,
    amount: Q,
}

/// These are chosen feedback parameters. They never become premises of the original
/// native operator: the initial and every subsequent source event must prove them.
#[derive(Clone)]
struct PolicyCapital {
    buffers: Vec<CashBuffer>,
    positive_wealth_floor: Q,
}

impl PolicyCapital {
    fn identity(&self) -> Value {
        json!({"cash_buffers":self.buffers.iter().map(|buffer|json!({
            "coordinate":buffer.coordinate,"amount":qs(&buffer.amount)
        })).collect::<Vec<_>>(),"positive_wealth_floor":qs(&self.positive_wealth_floor)})
    }
}

struct CurrentProposal {
    family: usize,
    route: NativeControlRoute,
    quantity: Q,
    reserve: Q,
}

struct Observations<'a>(&'a [Q]);

impl exact::amount::Inputs<usize> for Observations<'_> {
    fn value(&self, coordinate: &usize) -> Q {
        self.0[*coordinate].clone()
    }
}

fn idle_controls(operator: &NativeOperator) -> Vec<(usize, ScalarExpr<usize>)> {
    operator
        .source
        .controls
        .iter()
        .map(|coordinate| (*coordinate, constant_expression(&Q::zero())))
        .collect()
}

fn pool_available(pool: &PoolSolvency) -> ScalarExpr<usize> {
    subtract_expression(
        &subtract_expression(
            &ScalarExpr::Input {
                name: pool.cash_coordinate,
            },
            &pool.maintenance,
        ),
        &pool.reserved,
    )
}

fn buffered_pools(
    original: &[PoolSolvency],
    capital: &PolicyCapital,
) -> Result<Vec<PoolSolvency>, String> {
    let mut buffers = BTreeMap::new();
    for buffer in &capital.buffers {
        if !buffer.amount.is_positive()
            || buffers.insert(buffer.coordinate, &buffer.amount).is_some()
            || original
                .iter()
                .filter(|pool| pool.cash_coordinate == buffer.coordinate)
                .count()
                != 1
        {
            return Err(
                "chosen cash buffer must bind one original pool with a positive amount".to_owned(),
            );
        }
    }
    Ok(original
        .iter()
        .map(|pool| PoolSolvency {
            cash_coordinate: pool.cash_coordinate,
            maintenance: match buffers.get(&pool.cash_coordinate) {
                Some(amount) => add_expression(&pool.maintenance, &constant_expression(amount)),
                None => pool.maintenance.clone(),
            },
            reserved: pool.reserved.clone(),
        })
        .collect())
}

fn chosen_cash_buffer(
    operator: &NativeOperator,
    pools: &[PoolSolvency],
    initial_wealth_lower: &Q,
) -> Result<PolicyCapital, String> {
    if !initial_wealth_lower.is_positive() {
        return Err(
            "chosen bankroll buffer requires an original positive initial wealth anchor".to_owned(),
        );
    }
    let observations = operator.current_observations()?;
    let observed = operator
        .source
        .state
        .iter()
        .zip(&operator.source.observations)
        .filter_map(|(&coordinate, value)| matches!(value, Opt::Some { .. }).then_some(coordinate))
        .collect::<Vec<_>>();
    let mut buffers = Vec::new();
    for pool in pools {
        let available = pool_available(pool);
        if !exact::policy_invariant::state_expression(&available, &observed) {
            return Err("chosen cash buffer requires original cash, maintenance and commitment observations".to_owned());
        }
        let current = available.eval(&Observations(&observations));
        if current.is_positive() {
            buffers.push(CashBuffer {
                coordinate: pool.cash_coordinate,
                amount: proposer::qmath::q_div(&current, &Q::from_u64(2))
                    .map_err(|error| error.to_string())?,
            });
        }
    }
    if buffers.is_empty() {
        return Err("original pools have no positive free cash for the chosen buffer".to_owned());
    }
    Ok(PolicyCapital {
        buffers,
        positive_wealth_floor: proposer::qmath::q_div(initial_wealth_lower, &Q::from_u64(2))
            .map_err(|error| error.to_string())?,
    })
}

fn family_available(
    family: &NativeControlFamily,
    pools: &[PoolSolvency],
) -> Result<ScalarExpr<usize>, String> {
    let mut available = None;
    for coordinate in &family.cash_coordinates {
        let mut matching = pools
            .iter()
            .filter(|pool| pool.cash_coordinate == *coordinate);
        let pool = matching
            .next()
            .ok_or("native control has no original cash obligation")?;
        if matching.next().is_some() {
            return Err("native cash coordinate has conflicting solvency obligations".to_owned());
        }
        let next = pool_available(pool);
        available = Some(match available {
            None => next,
            Some(previous) => ScalarExpr::Least {
                a: Box::new(previous),
                b: Box::new(next),
            },
        });
    }
    available.ok_or_else(|| "native control has no source-bound cash component".to_owned())
}

fn native_order<'a>(input: &'a EconomicInput, id: &str) -> Result<&'a NativeOrder, String> {
    let mut orders = input.orders.iter().filter(|order| order.id == id);
    let order = orders
        .next()
        .ok_or("native control does not identify an original current order")?;
    if orders.next().is_some() {
        return Err("native control order identity is not unique".to_owned());
    }
    Ok(order)
}

/// The reference route fixes the native limit. The actual current sweep still consumes
/// every quoted level it reaches, and the exact debit checker uses that original limit.
fn current_order(
    input: &EconomicInput,
    route: &NativeControlRoute,
    quantity: &Q,
) -> Result<SelectedOrder, String> {
    let order = native_order(input, &route.native_order_id)?;
    let source = input
        .continuation
        .as_ref()
        .ok_or("native plan has no original continuation")?;
    source.binds_order(input.cut, order)?;
    let level = order
        .levels
        .get(route.level_index)
        .ok_or("native control level is absent")?;
    if route.route_key != level.route_id
        || route.pool_id != order.pool_id
        || route.capacity != level.capacity
        || route.price != level.price
    {
        return Err("native control route differs from the original current book".to_owned());
    }
    if !quantity.is_positive()
        || super::on_grid(quantity, &order.terms.least_fill) != *quantity
        || matches!(quantity.compare(&route.capacity), Cmp::Greater)
    {
        return Err("native control quantity violates its original grid or capacity".to_owned());
    }
    let mut selected = super::evaluate_order(order, quantity)?
        .ok_or("native control produced no current order")?;
    let limit = match order.side {
        exact::schema::Side::Buy => {
            exact::amount::Rounding::Up.apply(&order.terms.price_tick, &route.price)
        }
        exact::schema::Side::Sell => {
            exact::amount::Rounding::Down.apply(&order.terms.price_tick, &route.price)
        }
    };
    let reaches_sweep = match order.side {
        exact::schema::Side::Buy => !matches!(limit.compare(&selected.limit_price), Cmp::Less),
        exact::schema::Side::Sell => !matches!(limit.compare(&selected.limit_price), Cmp::Greater),
    };
    if !reaches_sweep {
        return Err("source-selected limit cannot reach its quoted native sweep".to_owned());
    }
    let specification = exact::funding::OrderSpec {
        side: order.side,
        quantity: quantity.clone(),
        limit: limit.clone(),
        least_fill: order.terms.least_fill.clone(),
        price_tick: order.terms.price_tick.clone(),
    };
    let debit = super::opt(
        exact::funding::binary_order_debit(
            &specification,
            &order.terms.full_payout,
            std::slice::from_ref(&order.terms.taker_fee),
            &order.terms.balance_grid,
        ),
        "source-selected native limit has no exact debit bound",
    )?;
    selected.fee_and_slippage_bound = selected
        .fee_and_slippage_bound
        .add(&debit.sub(&selected.worst_debit));
    selected.limit_price = limit;
    selected.worst_debit = debit;
    Ok(selected)
}

fn feedback_controls(
    operator: &NativeOperator,
    pools: &[PoolSolvency],
    proposal: &CurrentProposal,
) -> Result<Vec<(usize, ScalarExpr<usize>)>, String> {
    let family = operator
        .control_families()
        .iter()
        .find(|family| family.family == proposal.family)
        .ok_or("native proposal has no original control family")?;
    let available = family_available(family, pools)?;
    let enabled = |value: &Q| ScalarExpr::IfLe {
        a: Box::new(constant_expression(&proposal.reserve)),
        b: Box::new(available.clone()),
        when_le: Box::new(constant_expression(value)),
        otherwise: Box::new(constant_expression(&Q::zero())),
    };
    let mut controls = idle_controls(operator);
    for (coordinate, expression) in &mut controls {
        if *coordinate == family.route_coordinate {
            *expression = constant_expression(&Q::from_u64(proposal.route.route_key));
        } else if *coordinate == family.quantity_coordinate {
            *expression = enabled(&proposal.quantity);
        } else if *coordinate == family.reserve_coordinate {
            *expression = enabled(&proposal.reserve);
        }
    }
    // Evaluation checks complete binding and causality; unknown observations cannot become
    // zero-valued inputs merely because the backing evaluation frame has spare slots.
    operator.evaluate_feedback(&controls)?;
    Ok(controls)
}

fn proposal_priorities(input: &EconomicInput) -> Result<BTreeMap<String, Q>, String> {
    let problem = super::compile_problem(input)?;
    let proposal =
        proposer::sparse_portfolio::solve_static_portfolio(&problem.growth, problem.native_columns)
            .map_err(|error| error.to_string())?;
    Ok(input
        .orders
        .iter()
        .zip(&problem.order_columns)
        .map(|(order, columns)| {
            (
                order.id.clone(),
                super::sum(
                    columns
                        .levels
                        .iter()
                        .map(|column| proposal.primal[*column].clone()),
                ),
            )
        })
        .collect())
}

/// The full current universe supplies numerical search priorities only. A route candidate
/// becomes a policy solely through the unchanged native map, funding and Bellman checks.
fn current_proposals(
    input: &EconomicInput,
    operator: &NativeOperator,
    pools: &[PoolSolvency],
    priorities: &Result<BTreeMap<String, Q>, String>,
) -> Result<Vec<CurrentProposal>, String> {
    let observations = operator.current_observations()?;
    let observed = operator
        .source
        .state
        .iter()
        .zip(&operator.source.observations)
        .filter_map(|(&coordinate, value)| matches!(value, Opt::Some { .. }).then_some(coordinate))
        .collect::<Vec<_>>();
    let orders = input
        .orders
        .iter()
        .map(|order| (order.id.as_str(), order))
        .collect::<BTreeMap<_, _>>();
    if orders.len() != input.orders.len() {
        return Err("native order identities are not unique".to_owned());
    }
    let mut proposals = Vec::new();
    for family in operator.control_families() {
        let available = family_available(family, pools)?;
        if !exact::policy_invariant::state_expression(&available, &observed) {
            return Err(
                "native funded feedback requires its actual cash/maintenance/reserve observations"
                    .to_owned(),
            );
        }
        let current = available.eval(&Observations(&observations));
        let mut preferred: Option<(&NativeControlRoute, Q)> = None;
        for route in &family.routes {
            let order = orders
                .get(route.native_order_id.as_str())
                .ok_or("source control route has no original native order")?;
            if super::on_grid(&route.capacity, &order.terms.least_fill).is_zero() {
                continue;
            }
            let priority = match priorities {
                Ok(values) => values
                    .get(&route.native_order_id)
                    .ok_or("whole-universe proposal omitted an original native order")?
                    .clone(),
                Err(_) => Q::zero(),
            };
            let replace = match &preferred {
                None => true,
                Some((old, old_priority)) => match priority.compare(old_priority) {
                    Cmp::Greater => true,
                    Cmp::Less => false,
                    Cmp::Equal => match order.side {
                        exact::schema::Side::Buy => {
                            matches!(route.price.compare(&old.price), Cmp::Less)
                        }
                        exact::schema::Side::Sell => {
                            matches!(route.price.compare(&old.price), Cmp::Greater)
                        }
                    },
                },
            };
            if replace {
                preferred = Some((route, priority));
            }
        }
        let Some((route, priority)) = preferred else {
            continue;
        };
        let order = orders[route.native_order_id.as_str()];
        let unit = order.terms.least_fill.to_q();
        let unit_order = current_order(input, route, &unit)?;
        let quantity = if unit_order.worst_debit.is_zero() {
            route.capacity.clone()
        } else {
            proposer::qmath::q_div(&current.max(&Q::zero()), &unit_order.worst_debit)
                .map_err(|error| error.to_string())?
                .mul(&unit)
                .min(&route.capacity)
        };
        let mut quantities = vec![super::on_grid(&quantity, &order.terms.least_fill)];
        if priority.is_positive() {
            quantities.push(super::on_grid(
                &priority.min(&route.capacity),
                &order.terms.least_fill,
            ));
        }
        quantities.push(unit);
        let mut seen = Vec::new();
        for quantity in quantities {
            if quantity.is_zero() || seen.contains(&quantity) {
                continue;
            }
            seen.push(quantity.clone());
            let selected = current_order(input, route, &quantity)?;
            if matches!(selected.worst_debit.compare(&current), Cmp::Greater) {
                continue;
            }
            proposals.push(CurrentProposal {
                family: family.family,
                route: route.clone(),
                quantity,
                reserve: selected.worst_debit,
            });
        }
    }
    Ok(proposals)
}

fn certify_candidate(
    input: &EconomicInput,
    operator: &NativeOperator,
    law: &NativeLawDomain,
    controls: Vec<(usize, ScalarExpr<usize>)>,
    capital: &PolicyCapital,
) -> Result<NativeCandidate, String> {
    let source = input
        .continuation
        .as_ref()
        .ok_or("native candidate has no source continuation")?;
    let (program, maps, _) = operator.invariant_program(&source.funding_pools, &controls)?;
    let (pools, obligations, predicates) =
        operator.funded_invariant_candidate(&program, &maps, &controls)?;
    let pools = buffered_pools(&pools, capital)?;
    let invariants = funded_policy_constraints(&program, &pools, obligations)
        .map_err(|error| error.to_string())?;
    let initial = operator.initial_wealth_interval(&program)?;
    let witness = proposer::policy_map::prove_map_invariant(
        &program,
        &maps,
        invariants,
        predicates,
        capital.positive_wealth_floor.clone(),
    )
    .map_err(|error| error.to_string())?;
    let control_guards = operator.check_feedback_admissibility(&program, &maps, &witness)?;
    let initial_upper =
        proposer::qmath::q_pos_from_q(&initial.upper).map_err(|error| error.to_string())?;
    let mut growth = proposer::policy_growth::prove_map_capital_floor_growth(
        &program,
        &maps,
        &witness,
        law.moments(),
        &initial_upper,
        32,
    )
    .map_err(|error| error.to_string())?;
    let search = BellmanSearch {
        bias: PolicyResidual {
            scalar: constant_expression(&Q::zero()),
            logarithms: Vec::new(),
        },
        initial_bias_lower: Q::zero(),
        continuing_bias_upper: Q::zero(),
        log_terms: 32,
    };
    let mut growth_search = Vec::new();
    match proposer::policy_growth::prove_map_growth(
        &program,
        &maps,
        &witness,
        law.moments(),
        &search,
    ) {
        Ok(candidate) => {
            let ranking = rank_map_growth_candidates(&[
                MapGrowthCandidate {
                    program: &program,
                    maps: &maps,
                    invariant: &witness,
                    moments: law.moments(),
                    growth: &growth,
                },
                MapGrowthCandidate {
                    program: &program,
                    maps: &maps,
                    invariant: &witness,
                    moments: law.moments(),
                    growth: &candidate,
                },
            ])
            .map_err(|error| error.to_string())?;
            if ranking[0].candidate == 1 {
                growth = candidate;
            }
        }
        Err(error) => growth_search.push(error.to_string()),
    }
    Ok(NativeCandidate {
        program,
        maps,
        witness,
        growth,
        controls,
        control_guards,
        capital: capital.clone(),
        growth_search,
    })
}

fn digest(value: &Value) -> Result<[u8; 32], String> {
    struct Writer(tape::sha256::Sha256);
    impl std::io::Write for Writer {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            self.0.update(bytes);
            Ok(bytes.len())
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    let mut writer = Writer(tape::sha256::Sha256::new());
    serde_json::to_writer(&mut writer, value).map_err(|error| error.to_string())?;
    Ok(writer.0.finalize())
}

fn constraint(value: &StateConstraint) -> Value {
    json!({"coefficients":super::identity::vector(&value.coefficients),
        "remainder":scalar_expression_json(&value.remainder)})
}

fn proof(value: &ImplicationProof) -> Value {
    match value {
        ImplicationProof::Region { multipliers } => {
            json!({"region":super::identity::vector(multipliers)})
        }
        ImplicationProof::Split {
            coordinate,
            at,
            lower,
            upper,
        } => json!({
            "split":coordinate,"at":qs(at),"lower":proof(lower),"upper":proof(upper)}),
        ImplicationProof::Bounds {
            coordinate,
            interval,
            lower,
            upper,
            child,
        } => json!({
            "bounds":coordinate,"interval":[qs(&interval.lower),qs(&interval.upper)],
            "lower":proof(lower),"upper":proof(upper),"child":proof(child)}),
        ImplicationProof::Condition {
            left,
            right,
            when_le,
            otherwise,
        } => json!({
            "condition":{"left":scalar_expression_json(left),"right":scalar_expression_json(right)},
            "when_le":proof(when_le),"otherwise":proof(otherwise)}),
    }
}

fn program_identity(program: &InvariantProgram) -> Value {
    json!({"dimension":program.dimension,"state":program.state,
        "initial":program.initial.iter().map(constraint).collect::<Vec<_>>(),
        "bounds":program.bounds.iter().map(|bound|match bound {
            Opt::None=>Value::Null,Opt::Some {value}=>json!([qs(&value.lower),qs(&value.upper)])
        }).collect::<Vec<_>>(),
        "premises":program.premises.iter().map(constraint).collect::<Vec<_>>(),
        "wealth":constraint(&program.wealth),
        "events":program.events.iter().map(|event|json!({"updated":event.updated,
            "elapsed":scalar_expression_json(&event.transition.elapsed),
            "constraints":event.transition.constraints.iter().map(scalar_expression_json).collect::<Vec<_>>(),
            "cash":event.cash.iter().map(|cash|json!({"coordinate":cash.coordinate,
                "required":cash.required.iter().map(scalar_expression_json).collect::<Vec<_>>()
            })).collect::<Vec<_>>(),
            "paths":event.transition.coordinates.iter().map(|path|json!({
                "opening":scalar_expression_json(&path.opening),
                "postings":path.postings.iter().map(|posting|json!({
                    "occurrence":posting.occurrence_id,"occurs":scalar_expression_json(&posting.occurs),
                    "term":posting.term.id,"expression":scalar_expression_json(&posting.term.expression),
                    "inputs":posting.inputs.iter().map(scalar_expression_json).collect::<Vec<_>>()
                })).collect::<Vec<_>>()
            })).collect::<Vec<_>>()
        })).collect::<Vec<_>>()})
}

fn map_identity(maps: &MapProgram) -> Value {
    json!({"maps":maps.maps.iter().map(|map|json!({
        "key":map.schema.key,"values":map.schema.values,
        "initial":map.schema.initial.iter().map(|cell|json!({
            "key":super::identity::vector(&cell.key),
            "values":cell.values.iter().map(scalar_expression_json).collect::<Vec<_>>()
        })).collect::<Vec<_>>(),
        "default":super::identity::vector(&map.schema.default_values),
        "aggregates":map.aggregates.iter().map(|aggregate|json!({
            "coordinate":aggregate.coordinate,"contribution":scalar_expression_json(&aggregate.contribution)
        })).collect::<Vec<_>>()
    })).collect::<Vec<_>>(),
    "events":maps.events.iter().map(|event|event.accesses.iter().map(|accesses|
        accesses.iter().map(|access|json!({
            "key":access.key.iter().map(scalar_expression_json).collect::<Vec<_>>(),
            "values":access.values,
            "increments":access.increments.iter().map(scalar_expression_json).collect::<Vec<_>>()
        })).collect::<Vec<_>>()
    ).collect::<Vec<_>>()).collect::<Vec<_>>()})
}

fn joint_identity(program: &InvariantProgram, maps: &MapProgram) -> Value {
    json!({"global":program_identity(program),"maps":map_identity(maps)})
}

fn log_bound_identity(value: &exact::policy_log_bound::LogBoundWitness) -> Value {
    use exact::policy_log_bound::LogBoundWitness;
    match value {
        LogBoundWitness::Monotone {
            floor,
            proof: support,
        } => json!({"monotone_floor":qs(floor),"proof":proof(support)}),
        LogBoundWitness::Tangent {
            floor,
            proof: support,
            anchor,
        } => {
            json!({"positive_floor":qs(floor),"proof":proof(support),"tangent_anchor":qs(&anchor.to_q())})
        }
        LogBoundWitness::Secant {
            floor,
            proof: support,
            ceiling,
            ceiling_proof,
        } => json!({"secant_floor":qs(floor),"floor_proof":proof(support),
                "ceiling":qs(ceiling),"ceiling_proof":proof(ceiling_proof)}),
    }
}

fn comparison_identity(value: &exact::policy_log_bound::LogComparisonWitness) -> Value {
    json!({"numerator":value.numerator,"denominator":value.denominator,
        "coefficient":qs(&value.coefficient.to_q()),"ratio":qs(&value.ratio.to_q()),
        "denominator_floor":qs(&value.denominator_floor),
        "floor_proof":proof(&value.floor_proof),"comparison_proof":proof(&value.comparison_proof)})
}

fn ratio_identity(value: &exact::policy_log_bound::LogRatioWitness) -> Value {
    json!({"numerator":value.numerator,"denominator":value.denominator,
        "coefficient":qs(&value.coefficient.to_q()),"ratio":scalar_expression_json(&value.ratio),
        "denominator_floor":qs(&value.denominator_floor),"floor_proof":proof(&value.floor_proof),
        "ratio_floor":qs(&value.ratio_floor),"ratio_floor_proof":proof(&value.ratio_floor_proof),
        "product_lower_proof":proof(&value.product_lower_proof),
        "product_upper_proof":proof(&value.product_upper_proof)})
}

fn residual_certificate(value: &exact::policy_log_bound::ResidualCertificate) -> Value {
    use exact::policy_log_bound::ResidualCertificate;
    match value {
        ResidualCertificate::Implication { proof: support } => {
            json!({"implication":proof(support)})
        }
        ResidualCertificate::LogBounds { logarithms, scalar } => json!({
            "logarithms":logarithms.iter().map(log_bound_identity).collect::<Vec<_>>(),"scalar":proof(scalar)}),
        ResidualCertificate::LogComparisons {
            comparisons,
            logarithms,
            scalar,
        } => json!({
            "comparisons":comparisons.iter().map(comparison_identity).collect::<Vec<_>>(),
            "logarithms":logarithms.iter().map(log_bound_identity).collect::<Vec<_>>(),"scalar":proof(scalar)}),
        ResidualCertificate::LogRatios {
            ratios,
            comparisons,
            logarithms,
            scalar,
        } => json!({
            "ratios":ratios.iter().map(ratio_identity).collect::<Vec<_>>(),
            "comparisons":comparisons.iter().map(comparison_identity).collect::<Vec<_>>(),
            "logarithms":logarithms.iter().map(log_bound_identity).collect::<Vec<_>>(),"scalar":proof(scalar)}),
    }
}

fn growth_identity(growth: &exact::policy_growth::PolicyGrowthWitness) -> Value {
    json!({"rate":qs(&growth.parameters.rate),"log_terms":growth.parameters.log_terms,
        "bias":{"scalar":scalar_expression_json(&growth.parameters.bias.scalar),
            "logarithms":growth.parameters.bias.logarithms.iter().map(|term|json!({"coefficient":qs(&term.coefficient),"argument":scalar_expression_json(&term.argument)})).collect::<Vec<_>>()},
        "bias_boundary":{"initial_lower":qs(&growth.bias_bounds.initial_lower),"continuing_upper":qs(&growth.bias_bounds.continuing_upper),
            "initial_lower_proof":residual_certificate(&growth.bias_bounds.initial_lower_proof),"continuing_upper_proof":residual_certificate(&growth.bias_bounds.continuing_upper_proof)},
        "events":growth.events.iter().map(|event|json!({"moment_multipliers":super::identity::vector(&event.moment_multipliers),
            "residual":residual_certificate(&event.residual),"elapsed_nonnegative":proof(&event.elapsed_nonnegative)})).collect::<Vec<_>>()})
}

impl NativePolicy {
    fn compile(input: &EconomicInput) -> Result<Self, String> {
        let source = input
            .continuation
            .as_ref()
            .ok_or("native policy requires its original source continuation")?;
        if source.cut != input.cut {
            return Err("native policy source cut differs from the current input".to_owned());
        }
        let operator = source
            .operator
            .as_ref()
            .ok_or("native source operator is absent")?;
        let (original, original_maps, control_domain) =
            operator.control_program(&source.funding_pools)?;
        let law = NativeLawDomain::compile(source)?;
        if law.moments().len() != original.events.len() {
            return Err(
                "native conditional law rows differ from the original event program".to_owned(),
            );
        }
        let original_control_digest = digest(&joint_identity(&original, &original_maps))?;
        let idle = idle_controls(operator);
        let (pools, _, _) =
            operator.funded_invariant_candidate(&original, &original_maps, &idle)?;
        let initial = operator.initial_wealth_interval(&original)?;
        let preservation = PolicyCapital {
            buffers: Vec::new(),
            positive_wealth_floor: initial.lower.clone(),
        };
        let buffered = chosen_cash_buffer(operator, &pools, &initial.lower);
        drop(original);
        drop(original_maps);
        let priorities = proposal_priorities(input);
        let mut results = Vec::new();
        let mut best = match certify_candidate(input, operator, &law, idle, &preservation) {
            Ok(candidate) => {
                results.push(json!({"candidate":"capital_preservation","lower_rate":qs(&candidate.growth.parameters.rate),
                    "capital":candidate.capital.identity(),
                    "growth_search":candidate.growth_search}));
                Some(candidate)
            }
            Err(reason) => {
                results.push(
                    json!({"candidate":"capital_preservation","certificate_search_error":reason}),
                );
                None
            }
        };
        let mut capital_candidates = vec![("capital_preservation", preservation)];
        match buffered {
            Ok(capital) => capital_candidates.push(("cash_buffer", capital)),
            Err(reason) => results.push(json!({"candidate":"cash_buffer","proposal_error":reason})),
        }
        for (kind, capital) in capital_candidates {
            let candidate_pools = buffered_pools(&pools, &capital)?;
            let proposals = match current_proposals(input, operator, &candidate_pools, &priorities)
            {
                Ok(proposals) => proposals,
                Err(reason) => {
                    results.push(json!({"candidate":kind,"capital":capital.identity(),"proposal_error":reason}));
                    continue;
                }
            };
            for proposal in proposals {
                let controls = feedback_controls(operator, &candidate_pools, &proposal)?;
                match certify_candidate(input, operator, &law, controls, &capital) {
                    Ok(candidate) => {
                        results.push(json!({"candidate":kind,"capital":candidate.capital.identity(),
                            "family":proposal.family,"route_key":proposal.route.route_key,
                            "order":proposal.route.native_order_id,"quantity":qs(&proposal.quantity),
                            "proposed_reserve":qs(&proposal.reserve),"lower_rate":qs(&candidate.growth.parameters.rate),
                            "growth_search":candidate.growth_search}));
                        let improves = match &best {
                            None => true,
                            Some(previous) => {
                                let ranked = rank_map_growth_candidates(&[
                                    MapGrowthCandidate {
                                        program: &previous.program,
                                        maps: &previous.maps,
                                        invariant: &previous.witness,
                                        moments: law.moments(),
                                        growth: &previous.growth,
                                    },
                                    MapGrowthCandidate {
                                        program: &candidate.program,
                                        maps: &candidate.maps,
                                        invariant: &candidate.witness,
                                        moments: law.moments(),
                                        growth: &candidate.growth,
                                    },
                                ])
                                .map_err(|error| error.to_string())?;
                                ranked[0].candidate == 1
                            }
                        };
                        if improves {
                            best = Some(candidate);
                        }
                    }
                    Err(reason) => {
                        results.push(json!({"candidate":kind,"capital":capital.identity(),
                        "family":proposal.family,"route_key":proposal.route.route_key,
                        "order":proposal.route.native_order_id,"quantity":qs(&proposal.quantity),
                        "certificate_search_error":reason}))
                    }
                }
            }
        }
        let best = best.ok_or_else(|| {
            format!(
                "no source-bound funded continuing policy was proved: {}",
                Value::Array(results.clone())
            )
        })?;
        let search = json!({"kind":"verified_lower_policy_search",
            "current_route_count":operator.control_families().iter().map(|family|family.routes.len()).sum::<usize>(),
            "control_families":operator.control_families().len(),
            "proposal_priority_error":priorities.as_ref().err(),
            "candidates":results,
            "comparison_scope":"certified lower rates and finite-time bias corrections; no universal upper bound"});
        let source_digest = digest(&source.identity())?;
        let program_digest = digest(&joint_identity(&best.program, &best.maps))?;
        Ok(Self {
            program: best.program,
            maps: best.maps,
            witness: best.witness,
            growth: best.growth,
            controls: best.controls,
            source_digest,
            program_digest,
            cut: input.cut,
            masses: vec![Q::one()],
            original_control_digest,
            control_domain,
            control_guards: best.control_guards,
            capital: best.capital,
            search,
            law,
        })
    }

    pub fn identity(&self) -> Value {
        json!({"source_cut":self.cut,"source_sha256":self.source_digest,"program_sha256":self.program_digest,
            "law_domain":self.law.identity(),
            "policy_capital":self.capital.identity(),
            "original_control_program_sha256":self.original_control_digest,
            "native_control_domain":self.control_domain.iter().map(constraint).collect::<Vec<_>>(),
            "control_admissibility_proofs":self.control_guards.iter().map(|guard|json!({
                "event":guard.event,"conditions":guard.conditions,
                "proofs":guard.proofs.iter().map(proof).collect::<Vec<_>>()
            })).collect::<Vec<_>>(),
            "policy_search":self.search,
            "controls":self.controls.iter().map(|(coordinate,expression)|json!({
                "coordinate":coordinate,"expression":scalar_expression_json(expression)
            })).collect::<Vec<_>>(),
            "action_probability":super::identity::vector(&self.masses),
            "hard_support_certificate":{"positive_wealth_floor":qs(&self.witness.global.positive_wealth_floor),
                "invariants":self.witness.global.invariants.iter().map(constraint).collect::<Vec<_>>(),
                "map_predicates":self.witness.predicates.iter().map(|row|row.iter().map(scalar_expression_json).collect::<Vec<_>>()).collect::<Vec<_>>(),
                "proofs":self.witness.global.proofs.iter().map(proof).collect::<Vec<_>>()},
            "growth_lower_certificate":growth_identity(&self.growth),
            "source_events":self.program.events.len(),"source_coordinates":self.program.dimension,"source_maps":self.maps.maps.len()})
    }

    fn context(&self) -> Result<PolicyEntropyContext, String> {
        PolicyEntropyContext::new(self.cut, &self.identity(), &self.masses, 0)
    }

    pub fn sample(&self, tape_dir: &std::path::Path) -> Result<PolicyEntropyReceipt, String> {
        let (receipt, _) =
            crate::policy_entropy::sample_row(&self.masses, self.context()?, tape_dir)?;
        Ok(receipt)
    }

    pub fn selected(
        &self,
        input: &EconomicInput,
        receipt: &PolicyEntropyReceipt,
    ) -> Result<NativePlanSelection, String> {
        if input.cut != self.cut {
            return Err("native policy receipt has a different source cut".to_owned());
        }
        let choice = receipt.verify_row(&self.masses, &self.context()?)?;
        if choice.action != 0 {
            return Err("native policy choice has no complete source alternative".to_owned());
        }
        let source = input
            .continuation
            .as_ref()
            .ok_or("selected policy has no original source continuation")?;
        let operator = source
            .operator
            .as_ref()
            .ok_or("selected policy has no original source operator")?;
        if digest(&source.identity())? != self.source_digest {
            return Err("selected policy does not bind the current original source".to_owned());
        }
        operator.verify_feedback_admissibility(
            &self.program,
            &self.maps,
            &self.witness,
            &self.control_guards,
        )?;
        let choices = operator.evaluate_feedback(&self.controls)?;
        let mut orders = Vec::new();
        let mut entries = Vec::new();
        let mut identifiers = BTreeSet::new();
        for selected in choices {
            if !identifiers.insert(selected.native_order_id.clone()) {
                return Err(
                    "native feedback selects the same current order more than once".to_owned(),
                );
            }
            let family = operator
                .control_families()
                .iter()
                .find(|family| family.family == selected.family)
                .ok_or("selected control family is absent from its original source")?;
            let route = family
                .routes
                .iter()
                .find(|route| {
                    route.route_key == selected.route_key
                        && route.native_order_id == selected.native_order_id
                        && route.level_index == selected.level_index
                })
                .ok_or("selected native route differs from its complete source binding")?;
            let order = current_order(input, route, &selected.quantity)?;
            if matches!(
                order.worst_debit.compare(&selected.proposed_reserve),
                Cmp::Greater
            ) {
                return Err("selected native order exceeds its proved debit commitment".to_owned());
            }
            entries.push(CertPoolEntry {
                pool_id: route.pool_id,
                amount: selected.proposed_reserve,
            });
            orders.push(order);
        }
        if !orders.is_empty() && !input.reservation_coverage_complete {
            return Err(
                "selected native policy requires complete original outstanding reservations"
                    .to_owned(),
            );
        }
        let balances = input
            .pools
            .iter()
            .map(|pool| CertPoolBalance {
                pool_id: pool.id,
                cash: pool.cash.clone(),
                existing_encumbrance: pool.encumbrance.clone(),
            })
            .collect::<Vec<_>>();
        super::checked(check_pool_funding(&balances, &entries, &[]))?;
        let routes = orders
            .iter()
            .flat_map(|order| order.route_uses.iter().cloned())
            .collect::<Vec<_>>();
        let resource_used = super::verify_used_liquidity(input, &routes)?;
        Ok(NativePlanSelection {
            action: choice.action,
            orders,
            declarations: Vec::new(),
            funding: input
                .pools
                .iter()
                .map(|pool| {
                    (
                        pool.id,
                        super::sum(
                            entries
                                .iter()
                                .filter(|entry| entry.pool_id == pool.id)
                                .map(|entry| entry.amount.clone()),
                        ),
                    )
                })
                .collect(),
            resource_used,
        })
    }
}

pub(super) fn compiled(input: &EconomicInput) -> Result<Arc<NativePolicy>, String> {
    let source = input
        .continuation
        .as_ref()
        .ok_or("native policy requires its original source continuation")?;
    if source.cut != input.cut || !source.binds_pools(&input.pools) {
        return Err("public capital inputs differ from the original native source cut".to_owned());
    }
    source
        .policy
        .get_or_init(|| NativePolicy::compile(input).map(Arc::new))
        .clone()
}

#[cfg(test)]
mod tests {
    use super::*;
    use intake::Fold;
    use tape::record::{Direction, Envelope, Record, Seq};

    fn original_complete_book_input() -> EconomicInput {
        let sources = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
        let mut records = intake::provenance::load_source_bundle(&sources)
            .expect("original source bundle")
            .frames
            .into_iter()
            .map(|frame| Record::Frame {
                stream_id: 0,
                origin: frame.origin,
                channel: frame.channel,
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: frame.payload,
            })
            .collect::<Vec<_>>();
        let manifest = "20261205T073848Z/manifest.json";
        let _ = evidence::read(manifest);
        let channels = [
            ("/v1/account/balances", "rest/balances"),
            ("/v1/portfolio/positions", "rest/positions"),
            ("/v2/orders/open", "rest/orders"),
            ("/v1/portfolio/activities", "rest/activities"),
        ]
        .into_iter()
        .map(|(path, channel)| (path.to_owned(), channel.to_owned()))
        .collect::<Vec<_>>();
        let manifest_value: Value =
            serde_json::from_slice(&evidence::read(manifest)).expect("original manifest");
        for entry in manifest_value["entries"]
            .as_array()
            .expect("original entries")
        {
            if channels
                .iter()
                .any(|(path, _)| entry["path"].as_str() == Some(path))
            {
                let file = entry["file"].as_str().expect("original response file");
                let _ = evidence::read(&format!("20261205T073848Z/{file}"));
            }
        }
        records.extend(
            intake::archive::load_capture_manifest(
                &evidence::root().join(manifest),
                "polymarket-us",
                "recorded-account",
                &channels,
            )
            .expect("complete original account responses"),
        );
        for (channel,bytes) in [
            ("rest/events",include_bytes!("../../../rows/evidence/fixtures/polymarket-us/catalog/rest_events_price_range.json").as_slice()),
            ("rest/book",include_bytes!("../../../rows/evidence/fixtures/polymarket-us/catalog/rest_market_book.json").as_slice()),
        ] {
            let document:Value = serde_json::from_slice(bytes).expect("original public response");
            records.push(Record::Frame {stream_id:0,origin:"polymarket-us".to_owned(),channel:channel.to_owned(),
                account:String::new(),direction:Direction::In,kind:200,
                payload:serde_json::to_vec(&document["payload"]).expect("complete public payload")});
        }
        let mut fold = Fold::new();
        for (index, record) in records.into_iter().enumerate() {
            let cut = u64::try_from(index).expect("source record count");
            let outcome = fold.take(&Envelope {
                seq: Seq(cut),
                stamp: tape::clock::Stamp {
                    wall_ns: 1_797_034_000_000_000_000 + cut,
                    monotonic_ns: cut + 1,
                },
                record,
            });
            assert!(outcome.decode_error.is_none(), "original cut {cut}");
        }
        fold.prepare_source_texts()
            .expect("original governing passages");
        super::super::compile_view(
            fold.view(),
            &reading::corpus::Corpus::default(),
            &fold.view().current_utc().expect("acquisition clock"),
        )
    }

    #[test]
    fn original_mark_rejects_independent_position_and_pending_cash_bounds() {
        // This is a known-invalid candidate over the complete original source event. It
        // must remain invalid after production search learns a stronger joint invariant.
        let input = original_complete_book_input();
        let source = input
            .continuation
            .as_ref()
            .expect("complete original source");
        let operator = source.operator.as_ref().expect("native operator");
        let controls = idle_controls(operator);
        let (program, maps, _) = operator
            .invariant_program(&source.funding_pools, &controls)
            .expect("original map layout and source scope");
        let (pools, obligations, mut predicates) = operator
            .funded_invariant_candidate(&program, &maps, &controls)
            .expect("source funding obligations");
        let initial = operator
            .initial_wealth_interval(&program)
            .expect("original wealth");
        let capital =
            chosen_cash_buffer(operator, &pools, &initial.lower).expect("chosen policy buffer");
        let pools = buffered_pools(&pools, &capital).expect("candidate reserve");
        let invariants = funded_policy_constraints(&program, &pools, obligations)
            .expect("candidate cash constraints");
        let event = operator
            .source
            .events
            .iter()
            .position(|event| event.meaning["kind"] == "native_position_mark")
            .expect("original live position-mark event");
        let map = usize::try_from(
            operator.source.events[event].meaning["map"]
                .as_u64()
                .expect("map"),
        )
        .expect("map index");
        let template = &maps.maps[map].schema.values;
        predicates[map] = vec![
            ScalarExpr::Input { name: template[1] },
            exact::policy_operator::add_expression(
                &ScalarExpr::Input { name: template[0] },
                &ScalarExpr::Input { name: template[1] },
            ),
            ScalarExpr::Input { name: template[2] },
            exact::policy_operator::add_expression(
                &ScalarExpr::Input { name: template[2] },
                &ScalarExpr::Input { name: template[3] },
            ),
        ];
        let witness = MapInvariantWitness {
            global: exact::policy_invariant::InvariantWitness {
                invariants,
                positive_wealth_floor: capital.positive_wealth_floor.clone(),
                proofs: Vec::new(),
            },
            predicates,
        };
        assert!(exact::policy_map_program::map_program_valid(
            &program, &maps, &witness
        ));
        let Opt::Some { value: group } =
            exact::policy_map_program::map_global_event_claims_with_aggregates(
                &program, &maps, &witness, event,
            )
        else {
            panic!("exact original mark claim");
        };
        let mut values = vec![Q::zero(); program.dimension];
        for (coordinate, bound) in program.bounds.iter().enumerate() {
            if let Opt::Some { value: interval } = bound {
                values[coordinate] = interval.lower.clone();
            }
        }
        for pool in &pools {
            values[pool.cash_coordinate] = pool.maintenance.eval(&Observations(&values));
        }
        let lookup = &maps.events[event].accesses[map][0].values;
        values[lookup[2]] = Q::one();
        values[lookup[3]] = Q::one().neg();
        assert!(program.bounds.iter().enumerate().all(|(coordinate,bound)| match bound {
            Opt::None => true,
            Opt::Some { value:interval } => !matches!(values[coordinate].compare(&interval.lower),Cmp::Less)
                && !matches!(values[coordinate].compare(&interval.upper),Cmp::Greater),
        }));
        let evaluate = |constraint: &StateConstraint| {
            group.state.iter().zip(&constraint.coefficients).fold(
                constraint.remainder.eval(&Observations(&values)),
                |sum, (coordinate, coefficient)| sum.add(&values[*coordinate].mul(coefficient)),
            )
        };
        assert!(
            group
                .claims
                .premises
                .iter()
                .all(|premise| !evaluate(premise).is_negative()),
            "the counterexample must satisfy every exact emitted original premise"
        );
        assert!(
            evaluate(&group.claims.targets[0]) == Q::one().neg(),
            "new mark zero removes old value one while unpaid cash minus one remains"
        );
        println!(
            "original mark counterexample: event={event}, premises={}, target=-1, signed_quantity=0, basis=0, old_value=1, unpaid_cash=-1, aggregate=0, cash=floor={}",
            group.claims.premises.len(),
            qs(&capital.positive_wealth_floor)
        );
    }

    fn original_input() -> EconomicInput {
        let mut fold = Fold::new();
        let sources = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
        let mut frames = intake::provenance::load_source_bundle(&sources)
            .expect("original source bundle")
            .frames
            .into_iter()
            .map(|source| (source.origin, source.channel, String::new(), source.payload))
            .collect::<Vec<_>>();
        for (channel, bytes) in [
            ("rest/events", include_bytes!("../../../rows/evidence/fixtures/polymarket-us/catalog/rest_events_price_range.json").as_slice()),
            ("rest/book", include_bytes!("../../../rows/evidence/fixtures/polymarket-us/catalog/rest_market_book.json").as_slice()),
        ] {
            let archive: Value = serde_json::from_slice(bytes).expect("original retained response");
            frames.push(("polymarket-us".to_owned(), channel.to_owned(), "recorded-account".to_owned(),
                serde_json::to_vec(&archive["payload"]).expect("original native payload")));
        }
        frames.push((
            "polymarket-us".to_owned(),
            "rest/balances".to_owned(),
            "recorded-account".to_owned(),
            evidence::read("20261205T0700Z/pmus/account_balances.json"),
        ));
        for (index, (origin, channel, account, payload)) in frames.into_iter().enumerate() {
            let sequence = u64::try_from(index).expect("source record count");
            let outcome = fold.take(&Envelope {
                seq: Seq(sequence),
                stamp: tape::clock::Stamp {
                    wall_ns: 1_796_835_491_000_000_000 + sequence,
                    monotonic_ns: sequence + 1,
                },
                record: Record::Frame {
                    stream_id: sequence + 1,
                    origin,
                    channel,
                    account,
                    direction: Direction::In,
                    kind: 200,
                    payload,
                },
            });
            assert!(outcome.decode_error.is_none(), "original record {sequence}");
        }
        fold.prepare_source_texts()
            .expect("original governing text");
        super::super::compile_view(
            fold.view(),
            &reading::corpus::Corpus::default(),
            &fold
                .view()
                .current_utc()
                .expect("original final receipt clock"),
        )
    }

    fn route(order: &NativeOrder, level_index: usize) -> NativeControlRoute {
        let level = &order.levels[level_index];
        NativeControlRoute {
            route_key: level.route_id,
            native_order_id: order.id.clone(),
            level_index,
            pool_id: order.pool_id,
            capacity: level.capacity.clone(),
            price: level.price.clone(),
        }
    }

    #[test]
    fn original_native_controls_reproduce_order_intent_limit_grid_and_debit() {
        let input = original_input();
        assert!(
            !input.orders.is_empty(),
            "original book and account must reach the production compiler"
        );
        let mut checked = 0;
        for order in &input.orders {
            let Some((level_index, _)) = order.levels.iter().enumerate().find(|(_, level)| {
                !matches!(
                    level.capacity.compare(&order.terms.least_fill.to_q()),
                    Cmp::Less
                )
            }) else {
                continue;
            };
            let route = route(order, level_index);
            let quantity = order.terms.least_fill.to_q();
            let selected = current_order(&input, &route, &quantity)
                .expect("original current native control binds and has an exact debit");
            assert!(selected.quantity == quantity);
            assert_eq!(selected.context, order.context);
            assert!(selected.term_query == order.term_query);
            assert!(selected.provenance == order.provenance);
            let spec = exact::funding::OrderSpec {
                side: order.side,
                quantity: quantity.clone(),
                limit: selected.limit_price.clone(),
                least_fill: order.terms.least_fill.clone(),
                price_tick: order.terms.price_tick.clone(),
            };
            let debit = super::super::opt(
                exact::funding::binary_order_debit(
                    &spec,
                    &order.terms.full_payout,
                    std::slice::from_ref(&order.terms.taker_fee),
                    &order.terms.balance_grid,
                ),
                "exact original debit",
            )
            .expect("exact checker");
            assert!(selected.worst_debit == debit);
            super::super::verify_used_liquidity(&input, &selected.route_uses)
                .expect("quoted routes bind the complete original native inventory");

            let mut wrong_route = route.clone();
            wrong_route.price = wrong_route.price.add(&order.terms.price_tick.to_q());
            assert!(current_order(&input, &wrong_route, &quantity).is_err());
            let fractional =
                proposer::qmath::q_div(&quantity, &Q::from_u64(2)).expect("exact off-grid control");
            assert!(current_order(&input, &route, &fractional).is_err());
            checked += 1;
        }
        assert_eq!(
            checked,
            input.orders.len(),
            "all original native intent alternatives are exercised"
        );
        let mut later = input.clone();
        later.cut += 1;
        let order = &input.orders[0];
        assert!(current_order(&later, &route(order, 0), &order.terms.least_fill.to_q()).is_err());
    }

    #[test]
    fn selected_source_limit_is_not_replaced_by_a_better_quoted_fill() {
        let input = original_input();
        let (order, level_index) = input
            .orders
            .iter()
            .find_map(|order| {
                order
                    .levels
                    .iter()
                    .enumerate()
                    .find(|(index, level)| {
                        *index > 0
                            && level.price != order.levels[0].price
                            && !matches!(
                                level.capacity.compare(&order.terms.least_fill.to_q()),
                                Cmp::Less
                            )
                            && !matches!(
                                order.levels[0]
                                    .capacity
                                    .compare(&order.terms.least_fill.to_q()),
                                Cmp::Less
                            )
                    })
                    .map(|(index, _)| (order, index))
            })
            .expect("original recorded depth has distinct native prices");
        let route = route(order, level_index);
        let selected = current_order(&input, &route, &order.terms.least_fill.to_q())
            .expect("source-selected limit and original best quoted fill both bind");
        let expected = match order.side {
            exact::schema::Side::Buy => {
                exact::amount::Rounding::Up.apply(&order.terms.price_tick, &route.price)
            }
            exact::schema::Side::Sell => {
                exact::amount::Rounding::Down.apply(&order.terms.price_tick, &route.price)
            }
        };
        assert!(selected.limit_price == expected);
        assert!(
            selected
                .route_uses
                .iter()
                .any(|usage| usage.route_id == order.levels[0].route_id)
        );
    }
}
