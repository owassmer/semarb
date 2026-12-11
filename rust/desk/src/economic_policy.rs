//! Policies constructed from the private native source operator.
//!
//! The optimizer supplies feedback and proof witnesses. The source compiler retains the
//! original state, every native event and its complete cash prefixes; no supplied model or
//! evidence label can replace that program.

use super::law::NativeLawDomain;
use super::{EconomicInput, NativePlanSelection, qs, scalar_expression_json};
use crate::policy_entropy::{PolicyEntropyContext, PolicyEntropyReceipt};
use exact::amount::ScalarExpr;
use exact::certificate::Verdict;
use exact::num::Q;
use exact::opt::Opt;
use exact::policy_invariant::{ImplicationProof, InvariantProgram, StateConstraint};
use exact::policy_map_program::{MapInvariantWitness, MapProgram, check_map_program};
use exact::policy_operator::constant_expression;
use proposer::invariant::capital_preservation_constraints;
use serde_json::{Value, json};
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
    law: NativeLawDomain,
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

fn residual_certificate(value: &exact::policy_log_bound::ResidualCertificate) -> Value {
    use exact::policy_log_bound::{LogBoundWitness, ResidualCertificate};
    match value {
        ResidualCertificate::Implication { proof: support } => {
            json!({"implication":proof(support)})
        }
        ResidualCertificate::LogBounds { logarithms, scalar } => json!({
            "logarithms":logarithms.iter().map(|bound|match bound {
                LogBoundWitness::Monotone { floor, proof: support } => json!({"monotone_floor":qs(floor),"proof":proof(support)}),
                LogBoundWitness::Tangent { floor, proof: support, anchor } => json!({"positive_floor":qs(floor),"proof":proof(support),"tangent_anchor":qs(&anchor.to_q())}),
            }).collect::<Vec<_>>(),"scalar":proof(scalar)
        }),
        ResidualCertificate::LogComparisons {
            comparisons,
            logarithms,
            scalar,
        } => json!({
            "comparisons":comparisons.iter().map(|comparison|json!({
                "numerator":comparison.numerator,"denominator":comparison.denominator,
                "coefficient":qs(&comparison.coefficient.to_q()),"ratio":qs(&comparison.ratio.to_q()),
                "denominator_floor":qs(&comparison.denominator_floor),
                "floor_proof":proof(&comparison.floor_proof),"comparison_proof":proof(&comparison.comparison_proof),
            })).collect::<Vec<_>>(),
            "logarithms":logarithms.iter().map(|bound|match bound {
                LogBoundWitness::Monotone { floor, proof: support } => json!({"monotone_floor":qs(floor),"proof":proof(support)}),
                LogBoundWitness::Tangent { floor, proof: support, anchor } => json!({"positive_floor":qs(floor),"proof":proof(support),"tangent_anchor":qs(&anchor.to_q())}),
            }).collect::<Vec<_>>(),"scalar":proof(scalar)
        }),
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
        drop(original);
        drop(original_maps);
        // Capital preservation is a feasible-policy candidate in the same full source
        // program. Its optimality, if any, requires the separate universal Bellman bound.
        let controls = operator
            .source
            .controls
            .iter()
            .map(|coordinate| (*coordinate, constant_expression(&Q::zero())))
            .collect::<Vec<_>>();
        let (program, maps, obligations) =
            operator.invariant_program(&source.funding_pools, &controls)?;
        let cash = operator.cash_coordinates_iter().collect::<Vec<_>>();
        let mut invariants = capital_preservation_constraints(
            &program,
            &operator.source.observations,
            &cash,
            obligations,
        )
        .map_err(|error| error.to_string())?;
        // Aggregate nonnegativity is a search candidate, never a source premise. The joint
        // initial/event cursor must establish it from the complete native cells and updates.
        for map in &maps.maps {
            for aggregate in &map.aggregates {
                invariants.push(exact::policy_state::state_form(
                    &program.state,
                    &ScalarExpr::Input {
                        name: aggregate.coordinate,
                    },
                ));
            }
        }
        let initial = operator.initial_wealth_interval(&program)?;
        let initial_upper =
            proposer::qmath::q_pos_from_q(&initial.upper).map_err(|error| error.to_string())?;
        let predicates = operator.candidate_map_predicates(&program, &maps);
        let witness = proposer::policy_map::prove_map_invariant(
            &program,
            &maps,
            invariants,
            predicates,
            initial.lower,
        )
        .map_err(|error| error.to_string())?;
        match check_map_program(&program, &maps, &witness) {
            Verdict::Established { checked: () } => {}
            Verdict::Refuted { .. } | Verdict::Rejected { .. } => {
                return Err(
                    "native source invariant witness failed independent checking".to_owned(),
                );
            }
        }
        let growth = proposer::policy_growth::prove_map_capital_floor_growth(
            &program,
            &maps,
            &witness,
            law.moments(),
            &initial_upper,
            32,
        )
        .map_err(|error| error.to_string())?;
        let source_digest = digest(&source.identity())?;
        let program_digest = digest(&joint_identity(&program, &maps))?;
        Ok(Self {
            program,
            maps,
            witness,
            growth,
            controls,
            source_digest,
            program_digest,
            cut: input.cut,
            masses: vec![Q::one()],
            original_control_digest,
            control_domain,
            law,
        })
    }

    pub fn identity(&self) -> Value {
        json!({"source_cut":self.cut,"source_sha256":self.source_digest,"program_sha256":self.program_digest,
            "law_domain":self.law.identity(),
            "original_control_program_sha256":self.original_control_digest,
            "native_control_domain":self.control_domain.iter().map(constraint).collect::<Vec<_>>(),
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
        let resource_used = super::verify_used_liquidity(input, &[])?;
        Ok(NativePlanSelection {
            action: choice.action,
            orders: Vec::new(),
            declarations: Vec::new(),
            funding: input
                .pools
                .iter()
                .map(|pool| (pool.id, Q::zero()))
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
