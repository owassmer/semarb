import SemArb.OntologyBindings

/-! Print the axioms each theorem of the ontology and its bindings rests on.
Run after `lake build`: `python .agents/tools/lean_file.py lean/tools/ontology_axioms.lean`. -/

open SemArb.Ontology

#print axioms ownPart_finest
#print axioms finest_part_unique
#print axioms independent_of_faithful_cut
#print axioms move_changes_exactly_own_part
#print axioms merged_parts_have_two_writers
#print axioms two_writers_of_one_fact_not_independent
#print axioms schema_cut_is_best
#print axioms one_party_can_hold_two_terms
#print axioms one_kind_per_party_unfaithful
#print axioms one_observable_unfaithful
#print axioms closed_enumeration_merges_the_next_instance
#print axioms stored_operator_has_states_that_are_no_world
#print axioms claim_keyed_positions_cannot_state_collateral
#print axioms discretion_is_not_a_function_of_the_report
#print axioms scalar_rule_admits_what_the_keeper_rejects
#print axioms no_rule_on_the_state_after_reproduces_admission
#print axioms admitted_worlds_are_not_a_function_of_the_law
#print axioms law_is_not_a_function_of_the_admitted_worlds
#print axioms Rounding.up_covers
#print axioms Rounding.down_within
#print axioms Stratum.no_flow_down
#print axioms balance_cons_hit
#print axioms balance_cons_other
#print axioms balance_eq_predicted_of_tiesOut
#print axioms funded_prefix
#print axioms collateral_duality_under_linear_admission
#print axioms transfer_takes_effect_once
#print axioms maintenance_of_exclusive_shorts
#print axioms tranches_admitted_single_shot_refused
#print axioms capacity_under_originating_event_rule
#print axioms constraint_version_binding
