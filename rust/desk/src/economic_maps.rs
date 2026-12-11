//! Source-owned native maps and local event coordinates.
//!
//! A retained row is data in a map. It does not allocate another financial state variable
//! or another copy of the transition expression. Native events use the same template at
//! an arbitrary original key, and the exact joint checker proves selected and unequal
//! cells together with the global cash and wealth coordinates.

use exact::amount::ScalarExpr;
use exact::conservation::PostingTerm;
use exact::num::Q;
use exact::opt::Opt;
use exact::policy_interval::ScalarInterval;
use exact::policy_invariant::{CashMaintenance, InvariantEvent, InvariantProgram, StateConstraint};
use exact::policy_map::{MapAccess, MapAggregate, MapCell, MapSchema};
use exact::policy_map_program::{MapDeclaration, MapEvent, MapProgram};
use exact::policy_operator::{
    SymbolicPath, SymbolicPosting, SymbolicTransition, constant_expression, subtract_expression,
};
use serde_json::{Value, json};
use std::collections::BTreeMap;

use super::{qs, scalar_expression_json};

pub(super) type Expr = ScalarExpr<usize>;

pub(super) fn input(name: usize) -> Expr {
    Expr::Input { name }
}

pub(super) struct SourceMap {
    pub declaration: MapDeclaration,
    pub meaning: Value,
    /// The source's actual row identity is retained separately from its interned numeric key.
    pub identities: Value,
}

pub(super) struct SourceEvent {
    /// Address of this event program. A runtime occurrence retains its separate native ID.
    pub template_id: u64,
    pub meaning: Value,
    pub event: InvariantEvent,
    pub maps: MapEvent,
    pub source_conditions: Vec<usize>,
}

pub(super) struct SourceProgram {
    pub dimension: usize,
    pub state: Vec<usize>,
    pub observations: Vec<Opt<Q>>,
    pub initial: Vec<Expr>,
    pub premises: Vec<Expr>,
    pub bounds: Vec<Opt<ScalarInterval>>,
    pub meanings: Vec<Value>,
    pub wealth: Expr,
    pub maps: Vec<SourceMap>,
    pub events: Vec<SourceEvent>,
    pub controls: Vec<usize>,
    pub control_obligations: Vec<Expr>,
    next_occurrence: u64,
}

impl SourceProgram {
    pub fn new() -> Self {
        Self {
            dimension: 0,
            state: Vec::new(),
            observations: Vec::new(),
            initial: Vec::new(),
            premises: Vec::new(),
            bounds: Vec::new(),
            meanings: Vec::new(),
            wealth: constant_expression(&Q::zero()),
            maps: Vec::new(),
            events: Vec::new(),
            controls: Vec::new(),
            control_obligations: Vec::new(),
            next_occurrence: 1,
        }
    }

    pub fn coordinate(&mut self, meaning: Value, bounds: Opt<ScalarInterval>) -> usize {
        let index = self.dimension;
        self.dimension += 1;
        self.bounds.push(bounds);
        self.meanings.push(meaning);
        index
    }

    pub fn state(&mut self, meaning: Value, observation: Opt<Q>) -> usize {
        let index = self.coordinate(meaning, Opt::None);
        self.state.push(index);
        self.observations.push(observation);
        index
    }

    pub fn observe_expression(&mut self, coordinate: usize, expression: Expr) {
        let equality = subtract_expression(&input(coordinate), &expression);
        self.initial.push(equality.clone());
        self.initial.push(Expr::Neg {
            a: Box::new(equality),
        });
    }

    pub fn map(
        &mut self,
        meaning: Value,
        key_names: &[&str],
        value_names: &[&str],
        initial: Vec<MapCell>,
        default_values: Vec<Q>,
        identities: Value,
    ) -> usize {
        let index = self.maps.len();
        let key = key_names
            .iter()
            .map(|name| {
                self.coordinate(
                    json!({"map":index,"arbitrary_key_component":name}),
                    Opt::None,
                )
            })
            .collect();
        let values = value_names
            .iter()
            .map(|name| {
                self.coordinate(json!({"map":index,"arbitrary_cell_value":name}), Opt::None)
            })
            .collect();
        self.maps.push(SourceMap {
            declaration: MapDeclaration {
                schema: MapSchema {
                    key,
                    values,
                    initial,
                    default_values,
                },
                aggregates: Vec::new(),
            },
            meaning,
            identities,
        });
        index
    }

    pub fn aggregate(&mut self, map: usize, coordinate: usize, contribution: Expr) {
        self.maps[map].declaration.aggregates.push(MapAggregate {
            coordinate,
            contribution,
        });
    }

    pub fn event(
        &mut self,
        meaning: Value,
        elapsed: Expr,
        source_conditions: Vec<usize>,
    ) -> EventBuilder {
        let occurrence = self.next_occurrence;
        self.next_occurrence = occurrence
            .checked_add(1)
            .expect("native event identities fit u64");
        EventBuilder {
            occurrence,
            meaning,
            elapsed,
            source_conditions,
            constraints: Vec::new(),
            globals: BTreeMap::new(),
            maintenance: BTreeMap::new(),
            maps: (0..self.maps.len()).map(|_| Vec::new()).collect(),
        }
    }

    pub fn lookup(&mut self, event: &mut EventBuilder, map: usize, mut key: Vec<Expr>) -> usize {
        let access = event.maps[map].len();
        let lookups = event
            .maps
            .iter()
            .flat_map(|accesses| accesses.iter())
            .flat_map(|access| access.values.iter().copied())
            .collect::<Vec<_>>();
        for (part, original) in key.iter_mut().enumerate() {
            if lookups.iter().any(|coordinate| {
                !exact::policy_expression::expression_is_constant(original, *coordinate)
            }) {
                // Simultaneous map semantics keep lookup storage distinct from its keys.
                // A native foreign key is an event input tied by both equalities to that
                // same original lookup, not a separately chosen or prefiltered address.
                let coordinate = self.coordinate(
                    json!({"kind":"native_event_key",
                    "native_event":event.occurrence,"map":map,"access":access,"component":part,
                    "source_expression":scalar_expression_json(original)}),
                    Opt::None,
                );
                let difference = subtract_expression(&input(coordinate), original);
                event.constraints.push(difference.clone());
                event.constraints.push(Expr::Neg {
                    a: Box::new(difference),
                });
                *original = input(coordinate);
            }
        }
        let count = self.maps[map].declaration.schema.values.len();
        let values = (0..count)
            .map(|part| {
                self.coordinate(
                    json!({"native_event":event.occurrence,"map":map,"access":access,"part":part}),
                    Opt::None,
                )
            })
            .collect();
        event.maps[map].push(MapAccess {
            key,
            values,
            increments: vec![constant_expression(&Q::zero()); count],
        });
        access
    }

    pub fn finish(&mut self, event: EventBuilder) {
        let updated = event.globals.keys().copied().collect();
        let cash = event
            .maintenance
            .into_iter()
            .map(|(coordinate, required)| {
                let count = event.globals[&coordinate].len() + 1;
                CashMaintenance {
                    coordinate,
                    required: vec![required; count],
                }
            })
            .collect();
        let coordinates = event
            .globals
            .into_iter()
            .map(|(coordinate, postings)| SymbolicPath {
                opening: input(coordinate),
                postings,
            })
            .collect();
        self.events.push(SourceEvent {
            template_id: event.occurrence,
            meaning: event.meaning,
            event: InvariantEvent {
                updated,
                cash,
                transition: SymbolicTransition {
                    constraints: event.constraints,
                    coordinates,
                    elapsed: event.elapsed,
                },
            },
            maps: MapEvent {
                accesses: event.maps,
            },
            source_conditions: event.source_conditions,
        });
    }

    pub fn identity(&self) -> Value {
        let maps = Value::Array((self.maps.iter().enumerate().map(|(index,map)| {
            let cells = Value::Array((map.declaration.schema.initial.iter().map(|cell|
                json!({"key":super::identity::vector(&cell.key),"values":cell.values.iter().map(scalar_expression_json).collect::<Vec<_>>()}))).collect());
            let mut value = json!({"map":index,"meaning":map.meaning,"keys":map.declaration.schema.key,
                "values":map.declaration.schema.values,"default":super::identity::vector(&map.declaration.schema.default_values),
                "aggregates":map.declaration.aggregates.iter().map(|aggregate| json!({"coordinate":aggregate.coordinate,
                    "contribution":scalar_expression_json(&aggregate.contribution)})).collect::<Vec<_>>()});
            let object = value.as_object_mut().expect("map identity is an object");
            object.insert("initial".to_owned(), cells);
            object.insert("source_identities".to_owned(), map.identities.clone());
            value
        })).collect());
        let events = Value::Array((self.events.iter().map(|event| json!({
            "meaning":event.meaning,"conditions":event.source_conditions,"updated":event.event.updated,
            "constraints":event.event.transition.constraints.iter().map(scalar_expression_json).collect::<Vec<_>>(),
            "elapsed":scalar_expression_json(&event.event.transition.elapsed),
            "cash":event.event.cash.iter().map(|cash| json!({"coordinate":cash.coordinate,"required":cash.required.iter().map(scalar_expression_json).collect::<Vec<_>>()})).collect::<Vec<_>>(),
            "paths":event.event.transition.coordinates.iter().map(|path| json!({"opening":scalar_expression_json(&path.opening),
                "postings":path.postings.iter().map(|posting|json!({"occurrence":posting.occurrence_id,"term":posting.term.id,
                    "source_expression":scalar_expression_json(&posting.term.expression),"occurs":scalar_expression_json(&posting.occurs),
                    "inputs":posting.inputs.iter().map(scalar_expression_json).collect::<Vec<_>>()})).collect::<Vec<_>>() })).collect::<Vec<_>>(),
            "maps":event.maps.accesses.iter().map(|accesses| accesses.iter().map(|access| json!({
                "key":access.key.iter().map(scalar_expression_json).collect::<Vec<_>>(),"lookup":access.values,
                "increments":access.increments.iter().map(scalar_expression_json).collect::<Vec<_>>()
            })).collect::<Vec<_>>()).collect::<Vec<_>>()
        }))).collect());
        let mut identity = json!({"dimension":self.dimension,"state":self.state,"meanings":self.meanings,
            "observations":self.observations.iter().map(|value| match value {Opt::None=>Value::Null,Opt::Some{value}=>json!(qs(value))}).collect::<Vec<_>>(),
            "initial":self.initial.iter().map(scalar_expression_json).collect::<Vec<_>>(),
            "premises":self.premises.iter().map(scalar_expression_json).collect::<Vec<_>>(),
            "wealth":scalar_expression_json(&self.wealth),"controls":self.controls,
            "control_obligations":self.control_obligations.iter().map(scalar_expression_json).collect::<Vec<_>>()});
        let object = identity
            .as_object_mut()
            .expect("source program identity is an object");
        object.insert("maps".to_owned(), maps);
        object.insert("events".to_owned(), events);
        identity
    }

    pub fn lower(&self) -> Result<(InvariantProgram, MapProgram, Vec<StateConstraint>), String> {
        let mut initial = match exact::policy_invariant::observed_state_constraints(
            self.dimension,
            &self.state,
            &self.observations,
        ) {
            Opt::None => {
                return Err("source global observations have invalid dimensions".to_owned());
            }
            Opt::Some { value } => value,
        };
        initial.extend(
            self.initial
                .iter()
                .map(|expression| exact::policy_state::state_form(&self.state, expression)),
        );
        let program = InvariantProgram {
            dimension: self.dimension,
            state: self.state.clone(),
            initial,
            bounds: self.bounds.clone(),
            premises: self
                .premises
                .iter()
                .map(|expression| exact::policy_state::state_form(&self.state, expression))
                .collect(),
            events: self
                .events
                .iter()
                .map(|event| event.event.clone())
                .collect(),
            wealth: exact::policy_state::state_form(&self.state, &self.wealth),
        };
        let maps = MapProgram {
            maps: self
                .maps
                .iter()
                .map(|map| map.declaration.clone())
                .collect(),
            events: self.events.iter().map(|event| event.maps.clone()).collect(),
        };
        let obligations = self
            .control_obligations
            .iter()
            .map(|expression| exact::policy_state::state_form(&self.state, expression))
            .collect();
        Ok((program, maps, obligations))
    }
}

pub(super) struct EventBuilder {
    pub occurrence: u64,
    pub meaning: Value,
    pub elapsed: Expr,
    pub source_conditions: Vec<usize>,
    pub constraints: Vec<Expr>,
    globals: BTreeMap<usize, Vec<SymbolicPosting>>,
    maintenance: BTreeMap<usize, Expr>,
    pub maps: Vec<Vec<MapAccess>>,
}

impl EventBuilder {
    pub fn value(&self, map: usize, access: usize, part: usize) -> Expr {
        input(self.maps[map][access].values[part])
    }

    pub fn increment(&mut self, map: usize, access: usize, part: usize, amount: Expr) {
        let increment = &mut self.maps[map][access].increments[part];
        *increment = exact::policy_operator::add_expression(increment, &amount);
    }

    pub fn posting(&mut self, coordinate: usize, posting: SymbolicPosting) {
        self.globals.entry(coordinate).or_default().push(posting);
    }

    pub fn increment_global(&mut self, coordinate: usize, amount: Expr) {
        self.posting(
            coordinate,
            SymbolicPosting {
                occurrence_id: self.occurrence,
                occurs: constant_expression(&Q::one()),
                term: PostingTerm {
                    id: self.occurrence,
                    input_count: 1,
                    expression: input(0),
                },
                inputs: vec![amount],
            },
        );
    }

    pub fn require_cash(&mut self, coordinate: usize, required: Expr) {
        self.maintenance.insert(coordinate, required);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Values(Vec<Q>);
    impl exact::amount::Inputs<usize> for Values {
        fn value(&self, coordinate: &usize) -> Q {
            self.0[*coordinate].clone()
        }
    }

    #[test]
    fn dependent_native_key_keeps_exact_original_lookup_binding() {
        let mut source = SourceProgram::new();
        let cash = source.state(json!({"kind":"cash"}), Opt::Some { value: Q::one() });
        source.wealth = input(cash);
        let catalog = source.map(
            json!({"kind":"original_routes"}),
            &["route"],
            &["claim"],
            vec![MapCell {
                key: vec![Q::one()],
                values: vec![constant_expression(&Q::from_u64(7))],
            }],
            vec![Q::zero()],
            json!([]),
        );
        let positions = source.map(
            json!({"kind":"original_positions"}),
            &["claim"],
            &["quantity"],
            Vec::new(),
            vec![Q::zero()],
            json!([]),
        );
        let route = source.coordinate(json!({"kind":"native_route"}), Opt::None);
        let mut event = source.event(
            json!({"kind":"native_execution"}),
            constant_expression(&Q::one()),
            Vec::new(),
        );
        let from = source.lookup(&mut event, catalog, vec![input(route)]);
        let original = event.value(catalog, from, 0);
        let to = source.lookup(&mut event, positions, vec![original.clone()]);
        let Expr::Input { name: key } = event.maps[positions][to].key[0] else {
            panic!("independent exact key");
        };
        let Expr::Input { name: value } = original else {
            panic!("source lookup value");
        };
        assert_ne!(key, value);
        assert!(
            !source.state.contains(&key),
            "future native key is not controller information"
        );
        let mut observations = vec![Q::zero(); source.dimension];
        observations[value] = Q::from_u64(7);
        observations[key] = Q::from_u64(7);
        assert!(
            event
                .constraints
                .iter()
                .all(|condition| !condition.eval(&Values(observations.clone())).is_negative())
        );
        observations[key] = Q::from_u64(8);
        assert!(
            event
                .constraints
                .iter()
                .any(|condition| condition.eval(&Values(observations.clone())).is_negative()),
            "changing only the native foreign key violates its retained original relation"
        );
        source.finish(event);
        let (program, maps, _) = source.lower().expect("same native source relation");
        let witness = exact::policy_map_program::MapInvariantWitness {
            global: exact::policy_invariant::InvariantWitness {
                invariants: Vec::new(),
                positive_wealth_floor: Q::one(),
                proofs: Vec::new(),
            },
            predicates: vec![Vec::new(); maps.maps.len()],
        };
        assert!(exact::policy_map_program::map_program_valid(
            &program, &maps, &witness
        ));
        let mut wrong = maps.clone();
        wrong.events[0].accesses[positions][to].key[0] = input(value);
        assert!(
            !exact::policy_map_program::map_program_valid(&program, &wrong, &witness),
            "direct lookup-as-key remains rejected by the unchanged pure kernel"
        );
    }
}
