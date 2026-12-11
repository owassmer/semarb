//! The native source continuation over shared cash and arbitrary-key native maps.

use super::continuation::NativeContinuation;
use super::maps::{self, EventBuilder, Expr, SourceProgram};
use super::{NativeClaim, NativeOrder, NativePool, name, qs};
use exact::fees::FeeSchedule;
use exact::liquidity::{ResourceCapacity, RouteCapacity, RouteUse};
use exact::num::Q;
use exact::opt::Opt;
use exact::policy_interval::ScalarInterval;
use exact::policy_invariant::{ImplicationProof, InvariantProgram, StateConstraint};
use exact::policy_map::MapCell;
use exact::policy_map_program::{MapInvariantWitness, MapProgram};
use exact::policy_operator::{add_expression, constant_expression, subtract_expression};
use exact::schema::Side;
use reading::continuation::PostingLaw;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use view::{Key, View, scoped_key};

type ClaimKey = (String, Key);
fn input(index: usize) -> Expr {
    maps::input(index)
}
fn constant(value: u64) -> Expr {
    constant_expression(&Q::from_u64(value))
}
fn negate(value: Expr) -> Expr {
    Expr::Neg { a: Box::new(value) }
}
fn times(left: Expr, right: Expr) -> Expr {
    Expr::Mul {
        a: Box::new(left),
        b: Box::new(right),
    }
}
fn range(lower: Q, upper: Q) -> Opt<ScalarInterval> {
    Opt::Some {
        value: ScalarInterval { lower, upper },
    }
}
fn equality(event: &mut EventBuilder, left: Expr, right: Expr) {
    let difference = subtract_expression(&left, &right);
    event.constraints.push(difference.clone());
    event.constraints.push(negate(difference));
}
fn at_key(key: Expr, selected: &Q, expression: Expr) -> Expr {
    let selected = constant_expression(selected);
    Expr::IfLe {
        a: Box::new(key.clone()),
        b: Box::new(selected.clone()),
        when_le: Box::new(Expr::IfLe {
            a: Box::new(selected),
            b: Box::new(key),
            when_le: Box::new(expression),
            otherwise: Box::new(constant(0)),
        }),
        otherwise: Box::new(constant(0)),
    }
}
fn expression(
    index: usize,
    law: &PostingLaw,
    values: &BTreeMap<&str, Expr>,
) -> Result<Expr, String> {
    law.bound_expression(index, values)
}
fn dimension_identity(dimension: &exact::unit::Dimension) -> Value {
    match dimension {
        exact::unit::Dimension::Asset { asset } => json!({"asset":name(asset.id())}),
        exact::unit::Dimension::Nanoseconds => json!("nanoseconds"),
        exact::unit::Dimension::Ratio => json!("ratio"),
        exact::unit::Dimension::Probability => json!("probability"),
        exact::unit::Dimension::Count => json!("count"),
    }
}
fn unit_identity(unit: &exact::unit::UnitSpec) -> Value {
    json!({"numerator":dimension_identity(unit.numerator()),"denominator":match unit.denominator(){
        exact::unit::Denominator::One=>Value::Null,
        exact::unit::Denominator::Of{dimension}=>dimension_identity(dimension),
    },"scale":qs(&unit.scale().to_q())})
}

fn law<'a>(
    view: &View,
    source: &'a NativeContinuation,
    account: Option<&str>,
    claim_key: &ClaimKey,
    kind: &str,
    tags: &[(String, String)],
    parameter_sources: &mut Vec<exact::schema::SourceVersion>,
) -> Result<(usize, &'a PostingLaw), String> {
    let claim = source
        .source
        .claims
        .get(claim_key)
        .ok_or("native claim is absent from the source continuation")?;
    let selected = source.source.resolve_posting_law(
        view,
        &reading::continuation::PostingLawQuery {
            origin: &claim_key.0,
            account,
            listing: &claim.listing,
            kind,
            tags,
            parameters: source.term_query.query(),
        },
    )?;
    for version in selected.parameter_sources {
        if !parameter_sources.contains(&version) {
            parameter_sources.push(version);
        }
    }
    Ok((selected.index, selected.law))
}

/// A lifecycle law is selected for its original future occurrence. Its scope is not a
/// statement that the same lifecycle condition holds at the current information cut.
#[derive(Clone)]
struct LifecyclePostingLaw {
    index: usize,
    scope: view::TermScope,
    future: Vec<view::TermCondition>,
}

struct LifecycleTransition {
    occurrence: u64,
    law: usize,
    scope: view::TermScope,
}

impl LifecyclePostingLaw {
    fn identity(&self) -> Value {
        json!({"law":self.index,
            "scope":{"role":self.scope.role.map(|role|format!("{role:?}")),
                "when":self.scope.when.iter().map(|condition|json!({
                    "term":condition.term,"in":condition.values})).collect::<Vec<_>>()},
            "future_conditions":self.future.iter().map(|condition|json!({
                "term":condition.term,"in":condition.values})).collect::<Vec<_>>()})
    }

    fn bind(
        &self,
        original: &NativeContinuation,
        program: &mut SourceProgram,
        event: &mut EventBuilder,
        transition: &LifecycleTransition,
    ) -> Result<(), String> {
        let declaration = original
            .source
            .laws
            .get(self.index)
            .ok_or("lifecycle event law is outside its original source table")?;
        if transition.occurrence != event.occurrence
            || transition.law != self.index
            || transition.scope != self.scope
            || declaration.declaration.scope != self.scope
            || declaration.formula.posting_kind != "closed_position_quantity"
            || declaration.sources.is_err()
            || !event.source_conditions.contains(&self.index)
        {
            return Err(
                "lifecycle law does not bind this original event and declaration scope".to_owned(),
            );
        }
        let expected = self
            .scope
            .when
            .iter()
            .filter(|condition| condition.term == "native_instrument_state")
            .cloned()
            .collect::<Vec<_>>();
        if expected != self.future
            || self
                .future
                .iter()
                .any(|condition| condition.values.is_empty())
        {
            return Err(
                "lifecycle event changed the original future applicability conditions".to_owned(),
            );
        }
        let mut guards = Vec::new();
        for condition in &self.future {
            // The ordinal is an event input, never current controller information. Each
            // original admitted symbol has its own retained code; all other symbols map
            // to zero and cannot satisfy this occurrence's positive membership guard.
            let coordinate = program.coordinate(
                json!({"kind":"native_lifecycle_event_value",
                "event":event.occurrence,"law":self.index,"term":condition.term,
                "symbols":condition.values.iter().enumerate().map(|(index,value)|json!({
                    "value":value,"ordinal":index+1})).collect::<Vec<_>>(),
                "other_ordinal":0}),
                Opt::None,
            );
            let first = event.constraints.len();
            event
                .constraints
                .push(subtract_expression(&input(coordinate), &constant(1)));
            event.constraints.push(subtract_expression(
                &constant(
                    u64::try_from(condition.values.len())
                        .map_err(|_| "lifecycle scope exceeds source range")?,
                ),
                &input(coordinate),
            ));
            equality(
                event,
                input(coordinate),
                Expr::Round {
                    mode: exact::amount::Rounding::Down,
                    quantum: exact::num::PosQ::one(),
                    a: Box::new(input(coordinate)),
                },
            );
            guards.push(json!({"coordinate":coordinate,"conditions":(first..event.constraints.len()).collect::<Vec<_>>()}));
        }
        event.meaning["lifecycle_transition"] = json!({"source":self.identity(),"guards":guards});
        Ok(())
    }

    fn resolution_event(
        &self,
        original: &NativeContinuation,
        program: &mut SourceProgram,
        map: usize,
        elapsed: Expr,
        conditions: Vec<usize>,
    ) -> Result<EventBuilder, String> {
        let mut event = program.event(
            json!({"kind":"native_position_resolution","map":map}),
            elapsed,
            conditions,
        );
        let transition = LifecycleTransition {
            occurrence: event.occurrence,
            law: self.index,
            scope: self.scope.clone(),
        };
        self.bind(original, program, &mut event, &transition)?;
        Ok(event)
    }
}

fn lifecycle_law(
    view: &View,
    source: &NativeContinuation,
    account: &str,
    claim_key: &ClaimKey,
    parameter_sources: &mut Vec<exact::schema::SourceVersion>,
) -> Result<LifecyclePostingLaw, String> {
    let claim = source
        .source
        .claims
        .get(claim_key)
        .ok_or("lifecycle law claim is absent from its original continuation")?;
    let (context, sources) = view
        .venue_term_context_query(
            &claim_key.0,
            Some(account),
            &claim.listing,
            source.term_query.query(),
            &[],
        )
        .map_err(|reason| format!("{}: closed_position_quantity: {reason}", claim_key.0))?;
    for version in sources {
        if !parameter_sources.contains(&version) {
            parameter_sources.push(version);
        }
    }
    let mut future_values = BTreeSet::new();
    for candidate in &source.source.laws {
        if candidate.declaration.origin != claim_key.0
            || candidate.formula.posting_kind != "closed_position_quantity"
            || candidate.declaration.scope.role.is_some()
            || !view::terms::is_term_active_at(
                &candidate.declaration,
                source.term_query.query().at(),
            )
        {
            continue;
        }
        for condition in &candidate.declaration.scope.when {
            if condition.term == "native_instrument_state" {
                future_values.extend(condition.values.iter().cloned());
            }
        }
    }
    let future_values = if future_values.is_empty() {
        vec![None]
    } else {
        future_values.into_iter().map(Some).collect()
    };
    let mut selected = BTreeSet::new();
    for value in future_values {
        let mut event_context = context.clone();
        if let Some(value) = value {
            event_context.insert("native_instrument_state".to_owned(), value);
        }
        let candidate = view::terms::select_venue_term(
            source.source.laws.iter().map(|law| &law.declaration),
            &claim_key.0,
            None,
            &event_context,
            source.term_query.query().at(),
            |rule| match rule {
                view::VenueTermRule::PostingFormula(formula)
                    if formula.posting_kind == "closed_position_quantity" =>
                {
                    Some(formula)
                }
                view::VenueTermRule::PostingFormula(_)
                | view::VenueTermRule::FeeFormula(_)
                | view::VenueTermRule::OrderFeeFold(_)
                | view::VenueTermRule::Rebate(_)
                | view::VenueTermRule::BalancePrecision { .. }
                | view::VenueTermRule::LeastFill { .. }
                | view::VenueTermRule::PriceTick { .. }
                | view::VenueTermRule::ContractSpec(_)
                | view::VenueTermRule::OrderEndpoints(_)
                | view::VenueTermRule::RateQuota(_)
                | view::VenueTermRule::SharedBookMirror(_)
                | view::VenueTermRule::CashHistoryStreams(_)
                | view::VenueTermRule::FeedManifest(_) => None,
            },
        )
        .map_err(|reason| {
            format!(
                "{}: event-bound closed_position_quantity: {reason}",
                claim_key.0
            )
        })?;
        if let Some((declaration, _)) = candidate {
            let index = source
                .source
                .laws
                .iter()
                .position(|law| std::ptr::eq(&law.declaration, declaration))
                .ok_or("lifecycle law left its original immutable source table")?;
            selected.insert(index);
        }
    }
    if selected.len() != 1 {
        return Err(format!(
            "{}: source resolution requires exactly one complete lifecycle law, found {}",
            claim_key.0,
            selected.len()
        ));
    }
    let index = *selected.first().expect("one original lifecycle law");
    let original = &source.source.laws[index];
    if original.sources.is_err() {
        return Err(format!(
            "{}: original lifecycle source passages are not established",
            original.declaration.id
        ));
    }
    let future = original
        .declaration
        .scope
        .when
        .iter()
        .filter(|condition| condition.term == "native_instrument_state")
        .cloned()
        .collect();
    Ok(LifecyclePostingLaw {
        index,
        scope: original.declaration.scope.clone(),
        future,
    })
}

struct PositionFamily {
    account: usize,
    pool: u64,
    value_law: usize,
    cash_law: usize,
    quantity_law: usize,
    closure_law: Option<LifecyclePostingLaw>,
    full_payout: Q,
    price_bounds: Opt<ScalarInterval>,
    map: usize,
    aggregate: usize,
    members: BTreeSet<u64>,
}

struct OrderFamily {
    exemplar: NativeOrder,
    principal: usize,
    quantity: usize,
    basis: Option<usize>,
    paired_collateral: Option<usize>,
    position: usize,
    routes: Vec<MapCell>,
    bindings: Vec<Value>,
    source_orders: Vec<String>,
    catalog: usize,
    working: usize,
    cash: Vec<usize>,
    control_routes: Vec<NativeControlRoute>,
    commitment: usize,
}

#[derive(Clone)]
pub(super) struct NativeControlRoute {
    pub route_key: u64,
    pub native_order_id: String,
    pub level_index: usize,
    pub pool_id: u64,
    pub capacity: Q,
    pub price: Q,
}

pub(super) struct NativeControlFamily {
    pub family: usize,
    pub route_coordinate: usize,
    pub quantity_coordinate: usize,
    pub reserve_coordinate: usize,
    pub cash_coordinates: Vec<usize>,
    pub routes: Vec<NativeControlRoute>,
}

pub(super) struct NativeControlChoice {
    pub family: usize,
    pub route_key: u64,
    pub native_order_id: String,
    pub level_index: usize,
    pub quantity: Q,
    pub proposed_reserve: Q,
}

struct ControlGuard {
    event: usize,
    guards: Vec<usize>,
}

pub(super) struct NativeControlProof {
    pub event: usize,
    pub conditions: Vec<usize>,
    pub proofs: Vec<ImplicationProof>,
}

type FundedCandidate = (
    Vec<proposer::invariant::PoolSolvency>,
    Vec<StateConstraint>,
    Vec<Vec<Expr>>,
);

pub(super) struct NativeOperator {
    pub source: SourceProgram,
    pub pool_states: BTreeMap<u64, usize>,
    component_states: BTreeMap<(u64, Key), usize>,
    maintenance: BTreeMap<usize, Expr>,
    pub position_states: BTreeMap<(usize, usize), usize>,
    positions: Vec<PositionFamily>,
    orders: Vec<OrderFamily>,
    control_families: Vec<NativeControlFamily>,
    control_guards: Vec<ControlGuard>,
    pub retained_controls: usize,
    pub interpreted_controls: usize,
    pub source_faults: Vec<String>,
    pub parameter_sources: Vec<exact::schema::SourceVersion>,
    resource_map: usize,
    elapsed: usize,
    one_currency: bool,
}

impl NativeOperator {
    pub fn compile(
        view: &View,
        continuation: &NativeContinuation,
        orders: &[NativeOrder],
        claims: &BTreeMap<String, NativeClaim>,
        resources: &[ResourceCapacity],
        routes: &[RouteCapacity],
        reserved: &[RouteUse],
    ) -> Self {
        let mut out = Self {
            source: SourceProgram::new(),
            pool_states: BTreeMap::new(),
            component_states: BTreeMap::new(),
            maintenance: BTreeMap::new(),
            position_states: BTreeMap::new(),
            positions: Vec::new(),
            orders: Vec::new(),
            control_families: Vec::new(),
            control_guards: Vec::new(),
            retained_controls: continuation.controls.len(),
            interpreted_controls: 0,
            source_faults: Vec::new(),
            parameter_sources: Vec::new(),
            resource_map: 0,
            elapsed: 0,
            one_currency: true,
        };
        let pools = &continuation.funding_pools;
        let unit = pools.first().map(|pool| &pool.asset);
        out.one_currency = pools.iter().all(|pool| Some(&pool.asset) == unit);
        for pool in pools {
            let cash = out.source.state(
                json!({"kind":"cash","pool":pool.id,"origin":pool.origin,
                "account":pool.account,"asset":name(pool.asset.id())}),
                Opt::Some {
                    value: pool.settlement_cash.clone(),
                },
            );
            out.pool_states.insert(pool.id, cash);
            out.source.wealth = add_expression(&out.source.wealth, &input(cash));
            let hold = subtract_expression(
                &constant_expression(&pool.settlement_cash),
                &constant_expression(&pool.cash),
            );
            out.maintenance.insert(
                cash,
                add_expression(&hold, &constant_expression(&pool.encumbrance)),
            );
            let source_pool = &continuation.pools[&pool.id];
            if let Some(components) = &source_pool.scoped_components {
                let mut total = constant(0);
                for scope in components {
                    let component = &scope.original.component;
                    let coordinate=out.source.state(json!({"kind":"clearing_component_cash","pool":pool.id,
                        "component":name(component.component.id()),"clearing_account":name(scope.clearing_account.id()),
                        "original_cut":scope.original.cut,"attestation_cut":scope.attestation_cut}),
                        Opt::Some{value:component.amount.clone()});
                    out.component_states
                        .insert((pool.id, scoped_key(component.component.id())), coordinate);
                    out.maintenance.insert(coordinate, constant(0));
                    total = add_expression(&total, &input(coordinate));
                }
                let correspondence = subtract_expression(&input(cash), &total);
                out.source
                    .premises
                    .extend([correspondence.clone(), negate(correspondence)]);
                for reserve in &source_pool.reserves {
                    if reserve.amount.is_zero() {
                        continue;
                    }
                    let scopes = reserve
                        .claims
                        .iter()
                        .map(|claim| continuation.funding_component(pool.id, claim))
                        .collect::<Result<Vec<_>, _>>();
                    let component = match scopes {
                        Ok(scopes) => scopes.first().and_then(Clone::clone).filter(|first| {
                            !reserve.source_conflict
                                && scopes.iter().all(|scope| scope.as_ref() == Some(first))
                        }),
                        Err(_) => None,
                    };
                    if let Some(component) = component {
                        let coordinate = out.component_states[&(pool.id, component)];
                        let required = out
                            .maintenance
                            .get_mut(&coordinate)
                            .expect("source component exists");
                        *required = add_expression(required, &constant_expression(&reserve.amount));
                    } else {
                        out.source_faults.push(format!(
                            "{}:{}: reserve {} lacks its native clearing scope",
                            pool.origin, pool.account, reserve.client_order_id
                        ));
                    }
                }
            } else if source_pool.components_required {
                out.source_faults.push(format!(
                    "{}:{}: native clearing component correspondence is absent",
                    pool.origin, pool.account
                ));
            }
        }
        out.elapsed = out.source.coordinate(
            json!({"kind":"elapsed","unit":"nanosecond",
            "clock":"original monotonic source clock"}),
            Opt::None,
        );
        out.source.premises.push(input(out.elapsed));
        out.resource_map = out.source.map(
            json!({"kind":"shared_native_liquidity"}),
            &["resource"],
            &["available"],
            resources
                .iter()
                .map(|resource| MapCell {
                    key: vec![Q::from_u64(resource.id)],
                    values: vec![constant_expression(&resource.capacity)],
                })
                .collect(),
            vec![Q::zero()],
            super::identity::resource_capacities(resources),
        );
        let claims_by_key = claims
            .values()
            .map(|claim| {
                (
                    (claim.origin.clone(), scoped_key(claim.listing.id())),
                    claim,
                )
            })
            .collect::<BTreeMap<_, _>>();
        let claim_ids = continuation
            .source
            .claims
            .keys()
            .enumerate()
            .map(|(index, key)| {
                (
                    key.clone(),
                    u64::try_from(index).expect("native claim table fits u64") + 1,
                )
            })
            .collect::<BTreeMap<_, _>>();
        out.compile_positions(view, continuation, &claims_by_key, &claim_ids);
        out.compile_orders(view, continuation, orders, routes, &claim_ids);
        out.compile_entitlements(continuation);
        out.compile_events(continuation);
        if !reserved.is_empty() {
            // These source reservations remain explicit, including native aliases. They are
            // rechecked against the current selected joint plan; they are not added as depth.
            let identity = Value::Array(
                (reserved
                    .iter()
                    .map(|usage| json!({"route":usage.route_id,"quantity":qs(&usage.quantity)})))
                .collect(),
            );
            out.source.maps[out.resource_map].meaning["existing_reservations"] = identity;
        }
        out
    }

    fn cash_coordinates(
        &self,
        source: &NativeContinuation,
        pool: u64,
        claim: &ClaimKey,
    ) -> Result<Vec<usize>, String> {
        let mut result = vec![
            *self
                .pool_states
                .get(&pool)
                .ok_or("native cash pool is absent")?,
        ];
        if let Some(component) = source.funding_component(pool, claim)? {
            result.push(
                *self
                    .component_states
                    .get(&(pool, component))
                    .ok_or("native clearing component is absent")?,
            );
        }
        Ok(result)
    }

    fn compile_positions(
        &mut self,
        view: &View,
        source: &NativeContinuation,
        claims: &BTreeMap<ClaimKey, &NativeClaim>,
        ids: &BTreeMap<ClaimKey, u64>,
    ) {
        let mut groups = BTreeMap::<String, usize>::new();
        let mut cells = Vec::<Vec<MapCell>>::new();
        let mut identities = Vec::<Vec<Value>>::new();
        let mut records = Vec::new();
        for owned in &source.positions {
            let position = &source.source.accounts[owned.account].positions[owned.position];
            records.push((
                owned.account,
                Some(owned.position),
                owned.claim.clone(),
                position.qty.clone(),
                owned.basis.as_ref(),
                owned.cash_pools.as_slice(),
            ));
        }
        for absent in &source.absent_positions {
            records.push((
                absent.account,
                None,
                absent.claim.clone(),
                Q::zero(),
                absent.basis.as_ref(),
                absent.cash_pools.as_slice(),
            ));
        }
        for (owner, record, key, quantity, basis, pools) in records {
            let account = &source.source.accounts[owner];
            let Some(claim) = claims.get(&key) else {
                if !quantity.is_zero() {
                    self.source_faults.push(format!(
                        "{}:{}: owned position lacks its native amount domain",
                        account.origin, account.account
                    ));
                }
                continue;
            };
            let Some(pool) = pools
                .iter()
                .find(|id| {
                    source
                        .funding_pools
                        .iter()
                        .any(|pool| pool.id == **id && pool.asset == claim.asset)
                })
                .copied()
            else {
                self.source_faults.push(format!(
                    "{}:{}: position has no native settlement pool",
                    account.origin, account.account
                ));
                continue;
            };
            let values = law(
                view,
                source,
                Some(&account.account),
                &key,
                "position_market_value",
                &[],
                &mut self.parameter_sources,
            );
            let cash = law(
                view,
                source,
                Some(&account.account),
                &key,
                "settlement_cash",
                &[],
                &mut self.parameter_sources,
            );
            let closure = law(
                view,
                source,
                Some(&account.account),
                &key,
                "settlement_position",
                &[],
                &mut self.parameter_sources,
            );
            let ((value_index, value_law), (cash_index, _), (quantity_index, quantity_law)) =
                match (values, cash, closure) {
                    (Ok(value), Ok(cash), Ok(quantity)) => (value, cash, quantity),
                    (value, cash, quantity) => {
                        for result in [value, cash, quantity] {
                            if let Err(failure) = result {
                                self.source_faults.push(failure);
                            }
                        }
                        continue;
                    }
                };
            let needs_basis = value_law
                .formula
                .inputs
                .iter()
                .any(|name| name == "prepaid_no_basis");
            if needs_basis && basis.is_none() {
                self.source_faults.push(format!(
                    "{}:{}: signed position lacks its independent native basis receipt",
                    account.origin, account.account
                ));
                continue;
            }
            let basis_quantity = match basis {
                Some(basis) => basis.quantity.clone(),
                // The source expression was checked above not to consume a distinct basis.
                None => Q::zero(),
            };
            let closure_law = if quantity_law
                .formula
                .inputs
                .iter()
                .any(|name| name == "after_quantity")
            {
                match lifecycle_law(
                    view,
                    source,
                    &account.account,
                    &key,
                    &mut self.parameter_sources,
                ) {
                    Ok(binding) => Some(binding),
                    Err(reason) => {
                        self.source_faults.push(reason);
                        continue;
                    }
                }
            } else {
                None
            };
            let group_key = json!([
                owner,
                pool,
                value_index,
                cash_index,
                quantity_index,
                closure_law.as_ref().map(LifecyclePostingLaw::identity),
                qs(&claim.full_payout)
            ])
            .to_string();
            let group = if let Some(index) = groups.get(&group_key) {
                *index
            } else {
                let index = self.positions.len();
                groups.insert(group_key, index);
                self.positions.push(PositionFamily {
                    account: owner,
                    pool,
                    value_law: value_index,
                    cash_law: cash_index,
                    quantity_law: quantity_index,
                    closure_law,
                    full_payout: claim.full_payout.clone(),
                    price_bounds: claim.price_bounds.clone(),
                    map: 0,
                    aggregate: 0,
                    members: BTreeSet::new(),
                });
                cells.push(Vec::new());
                identities.push(Vec::new());
                index
            };
            let id = ids[&key];
            if !self.positions[group].members.insert(id) {
                continue;
            }
            let marked = if quantity.is_zero() && basis_quantity.is_zero() {
                constant(0)
            } else {
                let mark=self.source.coordinate(json!({"kind":"original_position_mark","origin":account.origin,
                    "account":account.account,"listing":name(claim.listing.id()),"law":value_index}),claim.price_bounds.clone());
                let values = BTreeMap::from([
                    ("position_quantity", constant_expression(&quantity)),
                    ("prepaid_no_basis", constant_expression(&basis_quantity)),
                    ("mark_price", input(mark)),
                    ("full_payout", constant_expression(&claim.full_payout)),
                ]);
                match expression(value_index, value_law, &values) {
                    Ok(value) => value,
                    Err(reason) => {
                        self.source_faults.push(reason);
                        continue;
                    }
                }
            };
            cells[group].push(MapCell {
                key: vec![Q::from_u64(id)],
                values: vec![
                    constant_expression(&quantity),
                    constant_expression(&basis_quantity),
                    marked,
                    constant(0),
                ],
            });
            identities[group].push(json!({"key":id,"origin":account.origin,"account":account.account,"listing":name(claim.listing.id()),
                "native_record":record,"quantity":qs(&quantity),"basis_receipt":basis.map(|basis|json!({"quantity":qs(&basis.quantity),
                    "cut":basis.attestation_cut,"occurrences":basis.occurrence_ids,"sources":basis.sources.iter().map(|source|source.digest.bytes()).collect::<Vec<_>>()}))}));
            if let Some(record) = record {
                self.position_states.insert((owner, record), group);
            }
        }
        for (index, (mut initial, identities)) in cells.into_iter().zip(identities).enumerate() {
            initial.sort_by(|left, right| match left.key[0].compare(&right.key[0]) {
                exact::num::Cmp::Less => std::cmp::Ordering::Less,
                exact::num::Cmp::Equal => std::cmp::Ordering::Equal,
                exact::num::Cmp::Greater => std::cmp::Ordering::Greater,
            });
            let map=self.source.map(json!({"kind":"native_positions","account":self.positions[index].account,
                "value_law":self.positions[index].value_law,"full_payout":qs(&self.positions[index].full_payout)}),
                &["native_claim"],&["signed_quantity","prepaid_no_basis","marked_value","unpaid_cash"],initial,vec![Q::zero();4],
                Value::Array((identities.into_iter()).collect()));
            let aggregate=self.source.state(json!({"kind":"whole_owned_position_value","map":map,"pool":self.positions[index].pool}),Opt::None);
            let schema = &self.source.maps[map].declaration.schema;
            let contribution = add_expression(&input(schema.values[2]), &input(schema.values[3]));
            let mut initial = constant(0);
            for cell in &schema.initial {
                initial =
                    add_expression(&initial, &add_expression(&cell.values[2], &cell.values[3]));
            }
            self.source.observe_expression(aggregate, initial);
            self.source.aggregate(map, aggregate, contribution);
            self.source.wealth = add_expression(&self.source.wealth, &input(aggregate));
            self.positions[index].map = map;
            self.positions[index].aggregate = aggregate;
        }
    }

    fn compile_orders(
        &mut self,
        view: &View,
        source: &NativeContinuation,
        orders: &[NativeOrder],
        routes: &[RouteCapacity],
        ids: &BTreeMap<ClaimKey, u64>,
    ) {
        let routes = routes
            .iter()
            .map(|route| (route.id, route))
            .collect::<BTreeMap<_, _>>();
        let mut families = BTreeMap::new();
        let mut interpreted = BTreeSet::new();
        for order in orders {
            let key = (order.origin.clone(), scoped_key(order.listing.id()));
            let Some(claim) = ids.get(&key).copied() else {
                self.source_faults
                    .push(format!("{}: native claim identity is absent", order.id));
                continue;
            };
            let Some(owner) = source.pools[&order.pool_id].account else {
                self.source_faults
                    .push(format!("{}: native keeper account is absent", order.id));
                continue;
            };
            let Some(position) = self.positions.iter().position(|family| {
                family.account == owner
                    && family.pool == order.pool_id
                    && family.members.contains(&claim)
            }) else {
                self.source_faults.push(format!(
                    "{}: native position and valuation program is absent",
                    order.id
                ));
                continue;
            };
            let principal = law(
                view,
                source,
                Some(&order.account),
                &key,
                "order_principal",
                &order.context,
                &mut self.parameter_sources,
            );
            let quantity = law(
                view,
                source,
                Some(&order.account),
                &key,
                "order_position",
                &order.context,
                &mut self.parameter_sources,
            );
            let ((principal, _), (quantity, _)) = match (principal, quantity) {
                (Ok(principal), Ok(quantity)) => (principal, quantity),
                (principal, quantity) => {
                    for result in [principal, quantity] {
                        if let Err(reason) = result {
                            self.source_faults.push(reason);
                        }
                    }
                    continue;
                }
            };
            let needs_basis = source.source.laws[self.positions[position].value_law]
                .formula
                .inputs
                .iter()
                .any(|name| name == "prepaid_no_basis");
            let basis = if needs_basis {
                match law(
                    view,
                    source,
                    Some(&order.account),
                    &key,
                    "order_position_basis",
                    &order.context,
                    &mut self.parameter_sources,
                ) {
                    Ok((index, _)) => Some(index),
                    Err(reason) => {
                        self.source_faults.push(reason);
                        continue;
                    }
                }
            } else {
                None
            };
            let cash = match self.cash_coordinates(source, order.pool_id, &key) {
                Ok(cash) => cash,
                Err(reason) => {
                    self.source_faults.push(reason);
                    continue;
                }
            };
            let paired_collateral = if source.source.laws.iter().any(|law| {
                law.declaration.origin == order.origin
                    && law.formula.posting_kind == "paired_collateral_step"
            }) {
                match law(
                    view,
                    source,
                    Some(&order.account),
                    &key,
                    "paired_collateral_step",
                    &order.context,
                    &mut self.parameter_sources,
                ) {
                    Ok((index, _)) => Some(index),
                    Err(reason) => {
                        self.source_faults.push(reason);
                        continue;
                    }
                }
            } else {
                None
            };
            let family_key = json!([
                order.pool_id,
                position,
                principal,
                quantity,
                basis,
                paired_collateral,
                super::fee_identity(&order.terms.taker_fee),
                order
                    .terms
                    .taker_trade_rounding
                    .as_ref()
                    .map(|(rounding, quantum)| json!([
                        super::rounding_name(*rounding),
                        qs(&quantum.to_q())
                    ])),
                qs(&order.terms.full_payout),
                qs(&order.terms.least_fill.to_q()),
                qs(&order.terms.price_tick.to_q()),
                super::side_string(order.side),
                cash
            ])
            .to_string();
            let family = if let Some(index) = families.get(&family_key) {
                *index
            } else {
                let index = self.orders.len();
                families.insert(family_key, index);
                let mut exemplar = order.clone();
                exemplar.levels.clear();
                self.orders.push(OrderFamily {
                    exemplar,
                    principal,
                    quantity,
                    basis,
                    paired_collateral,
                    position,
                    routes: Vec::new(),
                    bindings: Vec::new(),
                    source_orders: Vec::new(),
                    catalog: 0,
                    working: 0,
                    cash,
                    control_routes: Vec::new(),
                    commitment: 0,
                });
                index
            };
            self.orders[family].source_orders.push(order.id.clone());
            for (level_index, level) in order.levels.iter().enumerate() {
                let Some(route) = routes.get(&level.route_id) else {
                    self.source_faults.push(format!(
                        "{}: original native route {} is absent",
                        order.id, level.route_id
                    ));
                    continue;
                };
                self.orders[family].routes.push(MapCell {
                    key: vec![Q::from_u64(level.route_id)],
                    values: vec![
                        constant_expression(&Q::from_u64(route.resource_id)),
                        constant_expression(&Q::from_u64(claim)),
                        constant_expression(&match order.side {
                            Side::Buy => exact::amount::Rounding::Up
                                .apply(&order.terms.price_tick, &level.price),
                            Side::Sell => exact::amount::Rounding::Down
                                .apply(&order.terms.price_tick, &level.price),
                        }),
                        constant_expression(&route.units),
                        constant_expression(&route.capacity),
                        constant(1),
                    ],
                });
                self.orders[family].bindings.push(json!({"route":level.route_id,"resource":route.resource_id,
                    "claim":claim,"order":order.id,"context":order.context,"displayed_price":qs(&level.price),"source":order.provenance.to_json()}));
                self.orders[family].control_routes.push(NativeControlRoute {
                    route_key: level.route_id,
                    native_order_id: order.id.clone(),
                    level_index,
                    pool_id: order.pool_id,
                    capacity: level.capacity.clone(),
                    price: level.price.clone(),
                });
                interpreted.insert(level.route_id);
            }
        }
        self.interpreted_controls = interpreted.len();
        let mut original_orders = BTreeMap::new();
        let mut order_sources = Vec::new();
        let mut inventory_sources = Vec::new();
        for (owner, account) in source.source.accounts.iter().enumerate() {
            let inventories = view.order_inventories(&account.origin, &account.account);
            let inventory = inventories.iter().rev().find_map(|record| {
                view.order_inventory_at(
                    &account.origin,
                    &account.account,
                    record.inventory.source_cut,
                )
            });
            if let Some(inventory) = inventory {
                inventory_sources.push(json!({"origin":account.origin,"account":account.account,"id":inventory.id,
                    "original_cut":inventory.source_cut,"first_page_cut":inventory.first_page_cut,
                    "members":inventory.members.iter().map(|member|json!({"account":member.account,"order":member.order_id,"cut":member.source_cut})).collect::<Vec<_>>(),
                    "sources":inventory.sources.iter().map(|source|json!({"source":name(source.source.id()),"digest":source.digest.bytes()})).collect::<Vec<_>>()}));
            } else if self.orders.iter().any(|family| {
                family.exemplar.origin == account.origin
                    && family.exemplar.account == account.account
            }) {
                self.source_faults.push(format!("{}:{}: native working-order initial domain requires its complete original inventory",account.origin,account.account));
            }
            for ledger in view.accounts().values().filter(|ledger| {
                ledger.origin == account.origin && ledger.account == account.account
            }) {
                for order in ledger.orders.values() {
                    let key = (owner, order.order_id.clone());
                    let closure = view.reconciled_order_postings(
                        &account.origin,
                        &account.account,
                        &ledger.asset,
                        &order.client_order_id,
                    );
                    let mut discharged = closure.is_some();
                    let mut assessments = Vec::new();
                    if let Some(posting_ids) = &closure {
                        for id in posting_ids {
                            if !ledger.fee_posting_inputs.contains_key(id)
                                && !ledger.execution_fee_assessments.contains_key(id)
                            {
                                continue;
                            }
                            let Some(posting) = ledger.postings.get(id) else {
                                discharged = false;
                                continue;
                            };
                            match view.check_recorded_fee_assessment(ledger, id, &posting.amount) {
                                Ok(assessment) => {
                                    discharged &= matches!(
                                        assessment.verdict,
                                        exact::certificate::Verdict::Established { .. }
                                    );
                                    assessments.push(json!({"posting":id,"members":assessment.posting_ids,
                                        "scope":match assessment.scope {view::FeeAssessmentScope::Execution=>"execution",
                                            view::FeeAssessmentScope::OrderedExecutions=>"ordered_executions",
                                            view::FeeAssessmentScope::OrderTotal=>"order_total"},
                                        "issuer_occurrence":match assessment.basis {view::FeeAssessmentBasis::PublishedSchedule=>None,
                                            view::FeeAssessmentBasis::IssuerStatement{occurrence_id}=>Some(occurrence_id)}}));
                                }
                                Err(reason) => {
                                    discharged = false;
                                    self.source_faults.push(format!(
                                        "{}:{}: {}: {reason}",
                                        account.origin, account.account, order.order_id
                                    ));
                                }
                            }
                        }
                    }
                    if let Some(previous) = original_orders.get(&key) {
                        if *previous != (order.terminal, discharged) {
                            self.source_faults.push(format!(
                                "{}:{}: conflicting native working-order state",
                                account.origin, account.account
                            ));
                        }
                        continue;
                    }
                    original_orders.insert(key, (order.terminal, discharged));
                    order_sources.push(json!({"origin":account.origin,"account":account.account,"native_order":order.order_id,
                        "client_order":order.client_order_id,"listing":name(order.listing.id()),"status":order.status,"terminal":order.terminal,
                        "cut":order.cut,"context":order.context,"context_cut":order.context_cut,"native_limit":qs(&order.limit),
                        "closed_postings":closure,"fee_assessments":assessments,"discharged":discharged,
                        "configured_quantity":qs(&order.size.amount),"configured_unit":unit_identity(&order.size.unit),
                        "filled":order.filled.as_ref().map(|filled|json!({"quantity":qs(&filled.amount),"unit":unit_identity(&filled.unit)}))}));
                    if !discharged {
                        self.source_faults.push(format!("{}:{}: pending order {} requires its original size, price basis and accumulated assessment state",account.origin,account.account,order.order_id));
                    }
                }
            }
        }
        let original_commitments_known =
            original_orders.values().all(|(_, discharged)| *discharged);
        let mut initial = Vec::new();
        for (index, ((owner, _), (terminal, discharged))) in original_orders.into_iter().enumerate()
        {
            let mut values = vec![constant(0); 13];
            values[0] = constant(if discharged {
                3
            } else if terminal {
                2
            } else {
                1
            });
            values[1] = constant(u64::try_from(owner).expect("native account index fits u64"));
            // Only a complete native quantity/cash/assessment closure retires these fields.
            // A terminal status with an unperformed fee remains an owned obligation.
            if !discharged {
                for (part, value) in values.iter_mut().enumerate().skip(2) {
                    let coordinate = self.source.coordinate(
                        json!({"kind":"original_working_order_value","account":owner,
                        "native_order":index,"part":part}),
                        Opt::None,
                    );
                    *value = input(coordinate);
                }
            }
            initial.push(MapCell {
                key: vec![Q::from_u64(
                    u64::try_from(index).expect("native order index fits u64") + 1,
                )],
                values,
            });
        }
        let mut evidence = json!({"inventories":inventory_sources});
        evidence
            .as_object_mut()
            .expect("source order evidence is an object")
            .insert(
                "native_orders".to_owned(),
                Value::Array((order_sources.into_iter()).collect()),
            );
        let working = self.source.map(
            json!({"kind":"native_working_orders"}),
            &["native_order"],
            &[
                "phase",
                "account",
                "family",
                "claim",
                "unexecuted_quantity",
                "limit_price",
                "raw_fee",
                "collected_fee",
                "rounding_accumulator",
                "executed_quantity",
                "ticket_paid",
                "initial_quantity",
                "remaining_debit_commitment",
            ],
            initial,
            vec![Q::zero(); 13],
            evidence,
        );
        for index in 0..self.orders.len() {
            let family = &mut self.orders[index];
            family
                .routes
                .sort_by(|left, right| match left.key[0].compare(&right.key[0]) {
                    exact::num::Cmp::Less => std::cmp::Ordering::Less,
                    exact::num::Cmp::Equal => std::cmp::Ordering::Equal,
                    exact::num::Cmp::Greater => std::cmp::Ordering::Greater,
                });
            let cells = std::mem::take(&mut family.routes);
            let identities =
                Value::Array((std::mem::take(&mut family.bindings).into_iter()).collect());
            let catalog=self.source.map(json!({"kind":"native_order_controls","source_orders":family.source_orders,"context":family.exemplar.context,
                "principal_law":family.principal,"position_law":family.quantity,"basis_law":family.basis,"paired_collateral_law":family.paired_collateral}),&["route"],
                &["resource","claim","native_price","resource_units","route_capacity","available"],cells,vec![Q::zero();6],identities);
            family.catalog = catalog;
            family.working = working;
            let commitment = self.source.state(
                json!({"kind":"remaining_order_debit_commitments","family":index,
                    "cash_coordinates":family.cash}),
                if original_commitments_known {
                    Opt::Some { value: Q::zero() }
                } else {
                    Opt::None
                },
            );
            let schema = &self.source.maps[working].declaration.schema;
            let family_key = constant(u64::try_from(index).expect("native family fits u64"));
            let contribution = Expr::IfLe {
                a: Box::new(input(schema.values[2])),
                b: Box::new(family_key.clone()),
                when_le: Box::new(Expr::IfLe {
                    a: Box::new(family_key),
                    b: Box::new(input(schema.values[2])),
                    when_le: Box::new(input(schema.values[12])),
                    otherwise: Box::new(constant(0)),
                }),
                otherwise: Box::new(constant(0)),
            };
            self.source.aggregate(working, commitment, contribution);
            family.commitment = commitment;
        }
    }

    fn compile_entitlements(&mut self, source: &NativeContinuation) {
        for account in &source.source.accounts {
            for settlement in account.settlements() {
                if settlement.native.cash.is_empty() && !settlement.native.positions.is_empty() {
                    self.source_faults.push(format!(
                        "{}:{}: native settlement {} retains an unbound cash application",
                        account.origin, account.account, settlement.native.record_id
                    ));
                }
                for (index, cash) in settlement.native.cash.iter().enumerate() {
                    if settlement.cash_receipts()[index].is_some() {
                        continue;
                    }
                    let Some(term) = &settlement.cash_terms()[index] else {
                        self.source_faults.push(format!(
                            "{}:{}: native entitlement {} has no original cash law",
                            account.origin, account.account, settlement.native.record_id
                        ));
                        continue;
                    };
                    let coordinate=self.source.state(json!({"kind":"original_unpaid_entitlement","origin":account.origin,
                        "account":account.account,"record":settlement.native.record_id,"asset":name(cash.asset.id()),
                        "source":term.source.digest.bytes(),"term":term.term.id,"original_inputs":term.occurrence.inputs.iter().map(qs).collect::<Vec<_>>(),
                        "application":cash.posting.as_ref().map(|posting|qs(&posting.amount))}),Opt::None);
                    self.source.wealth = add_expression(&self.source.wealth, &input(coordinate));
                    self.source_faults.push(format!("{}:{}: source entitlement {} requires its independently checked remaining amount",account.origin,account.account,settlement.native.record_id));
                }
            }
            for custody in &account.custody {
                let coordinate=self.source.state(json!({"kind":"owned_custody_claim","origin":account.origin,"account":account.account,
                    "occurrence":custody.movement.occurrence_id,"asset":name(custody.asset.id()),"from":name(custody.movement.from.id()),
                    "to":name(custody.movement.to.id()),"native_type":custody.movement.native_type,
                    "assessed_quantity":qs(&custody.movement.assessed_quantity),"sources":custody.sources.iter().map(|source|source.digest.bytes()).collect::<Vec<_>>()}),Opt::None);
                self.source_faults.push(format!("{}:{}: custody occurrence {} retains its unobserved remaining entitlement at coordinate {}",account.origin,account.account,custody.movement.occurrence_id,coordinate));
            }
        }
    }

    fn compile_events(&mut self, source: &NativeContinuation) {
        let elapsed = input(self.elapsed);
        let resource_key = self
            .source
            .coordinate(json!({"kind":"native_liquidity_update_key"}), Opt::None);
        let available = self.source.coordinate(
            json!({"kind":"native_liquidity_update_quantity"}),
            Opt::None,
        );
        let mut book = self.source.event(
            json!({"kind":"native_book_quantity"}),
            elapsed.clone(),
            Vec::new(),
        );
        let access = self
            .source
            .lookup(&mut book, self.resource_map, vec![input(resource_key)]);
        let before = book.value(self.resource_map, access, 0);
        book.constraints.push(input(available));
        book.increment(
            self.resource_map,
            access,
            0,
            subtract_expression(&input(available), &before),
        );
        self.source.finish(book);
        for position in 0..self.positions.len() {
            if let Err(reason) = self.position_events(source, position) {
                self.source_faults.push(reason);
            }
        }
        let mut sequence = 0;
        if let Some(order) = self.orders.first() {
            sequence = self.source.maps[order.working]
                .declaration
                .schema
                .initial
                .len();
        }
        let next_order = self.source.state(
            json!({"kind":"next_native_order_identity"}),
            Opt::Some {
                value: Q::from_u64(
                    u64::try_from(sequence).expect("native order table fits u64") + 1,
                ),
            },
        );
        for family in 0..self.orders.len() {
            if let Err(reason) = self.order_events(source, family, next_order) {
                self.source_faults.push(reason);
            }
        }
    }

    fn position_events(&mut self, source: &NativeContinuation, index: usize) -> Result<(), String> {
        let family = &self.positions[index];
        let map = family.map;
        let aggregate = family.aggregate;
        let pool = family.pool;
        let value_index = family.value_law;
        let cash_index = family.cash_law;
        let quantity_index = family.quantity_law;
        let full_payout = family.full_payout.clone();
        let value_law = &source.source.laws[value_index];
        let key = self.source.coordinate(
            json!({"kind":"native_position_event_key","map":map}),
            Opt::None,
        );
        let mark = self.source.coordinate(
            json!({"kind":"source_mark_price","map":map,"law":value_index}),
            family.price_bounds.clone(),
        );
        let payout = self.source.coordinate(
            json!({"kind":"source_settlement_price","map":map,"law":cash_index}),
            family.price_bounds.clone(),
        );
        let mut revalue = self.source.event(
            json!({"kind":"native_position_mark","map":map}),
            input(self.elapsed),
            vec![value_index],
        );
        let access = self.source.lookup(&mut revalue, map, vec![input(key)]);
        let quantity = revalue.value(map, access, 0);
        let basis = revalue.value(map, access, 1);
        let previous = revalue.value(map, access, 2);
        let values = BTreeMap::from([
            ("position_quantity", quantity),
            ("prepaid_no_basis", basis),
            ("mark_price", input(mark)),
            ("full_payout", constant_expression(&full_payout)),
        ]);
        let value = expression(value_index, value_law, &values)?;
        let difference = subtract_expression(&value, &previous);
        revalue.increment(map, access, 2, difference.clone());
        revalue.increment_global(aggregate, difference);
        self.source.finish(revalue);

        let mut conditions = vec![cash_index, quantity_index];
        conditions.extend(family.closure_law.as_ref().map(|binding| binding.index));
        let after = if let Some(binding) = &family.closure_law {
            expression(
                binding.index,
                &source.source.laws[binding.index],
                &BTreeMap::new(),
            )?
        } else {
            constant(0)
        };
        let mut settlement = match &family.closure_law {
            Some(binding) => binding.resolution_event(
                source,
                &mut self.source,
                map,
                input(self.elapsed),
                conditions,
            )?,
            None => self.source.event(
                json!({"kind":"native_position_resolution","map":map}),
                input(self.elapsed),
                conditions,
            ),
        };
        let access = self.source.lookup(&mut settlement, map, vec![input(key)]);
        let quantity = settlement.value(map, access, 0);
        let basis = settlement.value(map, access, 1);
        let old_value = settlement.value(map, access, 2);
        let positive = |value: Expr| Expr::Greatest {
            a: Box::new(constant(0)),
            b: Box::new(value),
        };
        let values = BTreeMap::from([
            ("quantity", quantity.clone()),
            ("position_quantity", quantity.clone()),
            ("before_quantity", quantity.clone()),
            ("after_quantity", after),
            ("settlement_price", input(payout)),
            ("yes_count", positive(quantity.clone())),
            ("no_count", positive(negate(quantity.clone()))),
            ("full_payout", constant_expression(&full_payout)),
        ]);
        let cash = expression(cash_index, &source.source.laws[cash_index], &values)?;
        let discharged = expression(quantity_index, &source.source.laws[quantity_index], &values)?;
        let next_quantity = add_expression(&quantity, &discharged);
        let after_values = BTreeMap::from([
            ("position_quantity", next_quantity),
            ("prepaid_no_basis", basis.clone()),
            ("mark_price", input(payout)),
            ("full_payout", constant_expression(&full_payout)),
        ]);
        let next_value = expression(value_index, value_law, &after_values)?;
        settlement.increment(map, access, 0, discharged);
        settlement.increment(map, access, 2, subtract_expression(&next_value, &old_value));
        settlement.increment(map, access, 3, cash.clone());
        settlement.increment_global(
            aggregate,
            add_expression(&subtract_expression(&next_value, &old_value), &cash),
        );
        // The original signed-YES payment term never invents a separate NO-basis
        // discharge. That retained basis continues to contribute to owned capital.
        self.source.finish(settlement);

        let mut payment = self.source.event(
            json!({"kind":"native_cash_application","map":map,"pool":pool}),
            input(self.elapsed),
            vec![cash_index],
        );
        let access = self.source.lookup(&mut payment, map, vec![input(key)]);
        let pending = payment.value(map, access, 3);
        let fraction = self.source.coordinate(
            json!({"kind":"native_cash_application_fraction","map":map}),
            range(Q::zero(), Q::one()),
        );
        let applied = times(pending, input(fraction));
        payment.increment(map, access, 3, negate(applied.clone()));
        payment.increment_global(aggregate, negate(applied.clone()));
        let cash = self.pool_states[&pool];
        payment.increment_global(cash, applied);
        payment.require_cash(cash, self.maintenance[&cash].clone());
        self.source.finish(payment);
        Ok(())
    }

    fn order_events(
        &mut self,
        source: &NativeContinuation,
        index: usize,
        next_order: usize,
    ) -> Result<(), String> {
        let family = &self.orders[index];
        let catalog = family.catalog;
        let working = family.working;
        let position_index = family.position;
        let position = self.positions[position_index].map;
        let aggregate = self.positions[position_index].aggregate;
        let commitment = family.commitment;
        let full_payout = family.exemplar.terms.full_payout.clone();
        let route = self.source.coordinate(
            json!({"kind":"selected_native_route","family":index}),
            Opt::None,
        );
        let request = self.source.coordinate(
            json!({"kind":"requested_native_quantity","family":index}),
            Opt::None,
        );
        let reserve = self.source.coordinate(
            json!({"kind":"proposed_order_debit_commitment","family":index}),
            Opt::None,
        );
        self.source.controls.extend([route, request, reserve]);
        self.source
            .control_obligations
            .extend([input(request), input(reserve)]);
        self.control_families.push(NativeControlFamily {
            family: index,
            route_coordinate: route,
            quantity_coordinate: request,
            reserve_coordinate: reserve,
            cash_coordinates: family.cash.clone(),
            routes: family.control_routes.clone(),
        });
        let mut submit = self.source.event(
            json!({"kind":"native_order_submission","family":index}),
            input(self.elapsed),
            vec![family.principal, family.quantity],
        );
        let route_access = self.source.lookup(&mut submit, catalog, vec![input(route)]);
        let order_access = self
            .source
            .lookup(&mut submit, working, vec![input(next_order)]);
        let phase = submit.value(working, order_access, 0);
        equality(&mut submit, phase, constant(0));
        let available = submit.value(catalog, route_access, 5);
        let capacity = submit.value(catalog, route_access, 4);
        let claim = submit.value(catalog, route_access, 1);
        let limit = submit.value(catalog, route_access, 2);
        let activates = Expr::IfLe {
            a: Box::new(input(request)),
            b: Box::new(constant(0)),
            when_le: Box::new(constant(0)),
            otherwise: Box::new(constant(1)),
        };
        let guard_start = submit.constraints.len();
        submit.constraints.push(input(request));
        submit.constraints.push(input(reserve));
        submit
            .constraints
            .push(subtract_expression(&capacity, &input(request)));
        submit
            .constraints
            .push(subtract_expression(&available, &activates));
        let quantized = Expr::Round {
            mode: exact::amount::Rounding::Down,
            quantum: family.exemplar.terms.least_fill.clone(),
            a: Box::new(input(request)),
        };
        equality(&mut submit, input(request), quantized);
        equality(
            &mut submit,
            times(
                input(reserve),
                subtract_expression(&constant(1), &activates),
            ),
            constant(0),
        );
        self.control_guards.push(ControlGuard {
            event: self.source.events.len(),
            guards: (guard_start..submit.constraints.len()).collect(),
        });
        for (part, next) in [
            (0, activates.clone()),
            (
                2,
                constant(u64::try_from(index).expect("source family fits u64")),
            ),
            (3, claim),
            (4, input(request)),
            (5, limit),
            (6, constant(0)),
            (7, constant(0)),
            (8, constant(0)),
            (9, constant(0)),
            (10, constant(0)),
            (11, input(request)),
            (12, input(reserve)),
        ] {
            let before = submit.value(working, order_access, part);
            submit.increment(
                working,
                order_access,
                part,
                subtract_expression(&next, &before),
            );
        }
        submit.increment_global(next_order, activates);
        submit.increment_global(commitment, input(reserve));
        self.source.finish(submit);

        let order_key = self.source.coordinate(
            json!({"kind":"native_fill_order_key","family":index}),
            Opt::None,
        );
        let route_key = self.source.coordinate(
            json!({"kind":"native_fill_route_key","family":index}),
            Opt::None,
        );
        let fraction = self.source.coordinate(
            json!({"kind":"native_partial_fill_fraction","family":index}),
            range(Q::zero(), Q::one()),
        );
        let price = self.source.coordinate(
            json!({"kind":"native_execution_yes_price","family":index}),
            self.positions[position_index].price_bounds.clone(),
        );
        let mark = self.source.coordinate(
            json!({"kind":"native_execution_mark","family":index}),
            self.positions[position_index].price_bounds.clone(),
        );
        let mut conditions = vec![
            family.principal,
            family.quantity,
            self.positions[position_index].value_law,
        ];
        conditions.extend(family.basis);
        conditions.extend(family.paired_collateral);
        let mut fill = self.source.event(
            json!({"kind":"native_execution","family":index}),
            input(self.elapsed),
            conditions,
        );
        let order_access = self
            .source
            .lookup(&mut fill, working, vec![input(order_key)]);
        let route_access = self
            .source
            .lookup(&mut fill, catalog, vec![input(route_key)]);
        let claim = fill.value(working, order_access, 3);
        let position_access = self.source.lookup(&mut fill, position, vec![claim.clone()]);
        let resource = fill.value(catalog, route_access, 0);
        let resource_access = self
            .source
            .lookup(&mut fill, self.resource_map, vec![resource]);
        let phase = fill.value(working, order_access, 0);
        let family_value = fill.value(working, order_access, 2);
        let route_claim = fill.value(catalog, route_access, 1);
        equality(&mut fill, phase, constant(1));
        equality(
            &mut fill,
            family_value,
            constant(u64::try_from(index).expect("source family fits u64")),
        );
        equality(&mut fill, claim, route_claim);
        let remaining = fill.value(working, order_access, 4);
        let quantity = times(remaining.clone(), input(fraction));
        fill.constraints.push(remaining);
        equality(
            &mut fill,
            quantity.clone(),
            Expr::Round {
                mode: exact::amount::Rounding::Down,
                quantum: family.exemplar.terms.least_fill.clone(),
                a: Box::new(quantity.clone()),
            },
        );
        let limit = fill.value(working, order_access, 5);
        fill.constraints.push(match family.exemplar.side {
            Side::Buy => subtract_expression(&limit, &input(price)),
            Side::Sell => subtract_expression(&input(price), &limit),
        });
        let units = fill.value(catalog, route_access, 3);
        let used = times(units, quantity.clone());
        let depth = fill.value(self.resource_map, resource_access, 0);
        fill.constraints.push(subtract_expression(&depth, &used));
        let quoted = fill.value(catalog, route_access, 4);
        fill.constraints
            .push(subtract_expression(&quoted, &quantity));
        let available = fill.value(catalog, route_access, 5);
        equality(&mut fill, available, constant(1));
        fill.increment(self.resource_map, resource_access, 0, negate(used));
        fill.increment(working, order_access, 4, negate(quantity.clone()));
        let values = BTreeMap::from([
            ("quantity", quantity.clone()),
            ("yes_price", input(price)),
            ("full_payout", constant_expression(&full_payout)),
        ]);
        let principal = expression(
            family.principal,
            &source.source.laws[family.principal],
            &values,
        )?;
        let position_delta = expression(
            family.quantity,
            &source.source.laws[family.quantity],
            &values,
        )?;
        let basis_delta = if let Some(index) = family.basis {
            expression(index, &source.source.laws[index], &values)?
        } else {
            constant(0)
        };
        let old_quantity = fill.value(position, position_access, 0);
        let old_basis = fill.value(position, position_access, 1);
        let old_value = fill.value(position, position_access, 2);
        let paired_collateral = if let Some(law_index) = family.paired_collateral {
            let positive = |value: Expr| Expr::Greatest {
                a: Box::new(constant(0)),
                b: Box::new(value),
            };
            let before_yes = positive(old_quantity.clone());
            let before_no = positive(negate(old_quantity.clone()));
            let values = BTreeMap::from([
                ("before_yes", before_yes.clone()),
                ("before_no", before_no.clone()),
                (
                    "after_yes",
                    add_expression(&before_yes, &positive(position_delta.clone())),
                ),
                (
                    "after_no",
                    add_expression(&before_no, &positive(negate(position_delta.clone()))),
                ),
            ]);
            expression(law_index, &source.source.laws[law_index], &values)?
        } else {
            constant(0)
        };
        let value_index = self.positions[position_index].value_law;
        let values = BTreeMap::from([
            ("position_quantity", old_quantity.clone()),
            ("prepaid_no_basis", old_basis.clone()),
            ("mark_price", input(mark)),
            ("full_payout", constant_expression(&full_payout)),
        ]);
        let original_marked = expression(value_index, &source.source.laws[value_index], &values)?;
        equality(&mut fill, old_value.clone(), original_marked);
        let values = BTreeMap::from([
            (
                "position_quantity",
                add_expression(&old_quantity, &position_delta),
            ),
            ("prepaid_no_basis", add_expression(&old_basis, &basis_delta)),
            ("mark_price", input(mark)),
            ("full_payout", constant_expression(&full_payout)),
        ]);
        let next_value = expression(value_index, &source.source.laws[value_index], &values)?;
        let value_delta = subtract_expression(&next_value, &old_value);
        fill.increment(position, position_access, 0, position_delta);
        fill.increment(position, position_access, 1, basis_delta);
        fill.increment(position, position_access, 2, value_delta.clone());
        fill.increment_global(aggregate, value_delta);
        let unit_values = BTreeMap::from([
            ("quantity", constant(1)),
            ("yes_price", input(price)),
            ("full_payout", constant_expression(&full_payout)),
        ]);
        let unit_principal = expression(
            family.principal,
            &source.source.laws[family.principal],
            &unit_values,
        )?;
        let outlay = Expr::Greatest {
            a: Box::new(unit_principal.clone()),
            b: Box::new(negate(unit_principal)),
        };
        let fee = self.compile_fee(
            index,
            &mut fill,
            order_access,
            &exact::fee_expression::FeeFillExpressions {
                quantity,
                yes_price: input(price),
                outlay_price: outlay,
            },
        )?;
        let commitment_delta =
            subtract_expression(&add_expression(&principal, &paired_collateral), &fee);
        fill.increment(working, order_access, 12, commitment_delta.clone());
        fill.increment_global(commitment, commitment_delta);
        for coordinate in self.orders[index].cash.clone() {
            // Offsetting collateral and principal belong to this same native execution.
            fill.increment_global(coordinate, add_expression(&principal, &paired_collateral));
            fill.increment_global(coordinate, negate(fee.clone()));
            fill.require_cash(coordinate, self.maintenance[&coordinate].clone());
        }
        self.source.finish(fill);

        let mut terminal = self.source.event(
            json!({"kind":"native_order_terminal","family":index}),
            input(self.elapsed),
            Vec::new(),
        );
        let access = self
            .source
            .lookup(&mut terminal, working, vec![input(order_key)]);
        let phase = terminal.value(working, access, 0);
        let bound_family = terminal.value(working, access, 2);
        equality(&mut terminal, phase.clone(), constant(1));
        equality(
            &mut terminal,
            bound_family,
            constant(u64::try_from(index).expect("source family fits u64")),
        );
        let remaining = terminal.value(working, access, 4);
        let pending_fee = match &self.orders[index].exemplar.terms.taker_fee {
            FeeSchedule::FlatTicket { fee } => Expr::IfLe {
                a: Box::new(terminal.value(working, access, 9)),
                b: Box::new(constant(0)),
                when_le: Box::new(constant(0)),
                otherwise: Box::new(Expr::Greatest {
                    a: Box::new(constant(0)),
                    b: Box::new(subtract_expression(
                        &constant_expression(fee),
                        &terminal.value(working, access, 10),
                    )),
                }),
            },
            FeeSchedule::Zero
            | FeeSchedule::PerContract { .. }
            | FeeSchedule::Notional { .. }
            | FeeSchedule::Quadratic { .. }
            | FeeSchedule::QuadraticCumulative { .. }
            | FeeSchedule::QuadraticAccumulator { .. }
            | FeeSchedule::MinTicketPerContract { .. }
            | FeeSchedule::MinTicketNotional { .. }
            | FeeSchedule::TieredNotional { .. }
            | FeeSchedule::CarryFinancing { .. } => constant(0),
        };
        let release = subtract_expression(&pending_fee, &terminal.value(working, access, 12));
        terminal.increment(working, access, 12, release.clone());
        terminal.increment_global(commitment, release);
        terminal.increment(working, access, 4, negate(remaining));
        terminal.increment(
            working,
            access,
            0,
            subtract_expression(&constant(2), &phase),
        );
        self.source.finish(terminal);
        self.ticket_event(index, order_key)?;
        Ok(())
    }

    fn compile_fee(
        &mut self,
        index: usize,
        event: &mut EventBuilder,
        access: usize,
        fill: &exact::fee_expression::FeeFillExpressions,
    ) -> Result<Expr, String> {
        use exact::fee_expression::{
            CumulativeFeeTotalsExpressions, compile_accumulator_fee, compile_cumulative_fee_cap,
            compile_execution_fee,
        };
        let family = &self.orders[index];
        let working = family.working;
        let terms = &family.exemplar.terms;
        let fee = match &terms.taker_fee {
            FeeSchedule::QuadraticAccumulator {
                rate,
                trade_quantum,
                balance_precision,
            } => {
                let (rounding, quantum) = terms
                    .taker_trade_rounding
                    .as_ref()
                    .ok_or("source accumulator has no execution rounding rule")?;
                if quantum != trade_quantum {
                    return Err("source accumulator trade quanta conflict".to_owned());
                }
                let accumulated = event.value(working, access, 8);
                let Opt::Some { value } = compile_accumulator_fee(
                    rate,
                    *rounding,
                    trade_quantum,
                    balance_precision,
                    &terms.full_payout,
                    fill,
                    &accumulated,
                ) else {
                    return Err("source accumulator expression is invalid".to_owned());
                };
                event.increment(
                    working,
                    access,
                    8,
                    subtract_expression(&value.next_accumulated, &accumulated),
                );
                value.fee
            }
            FeeSchedule::QuadraticCumulative {
                rate,
                rounding,
                quantum,
                ..
            } => {
                let assessment = self.source.coordinate(
                    json!({"kind":"native_fee_assessment","family":index,"event":event.occurrence}),
                    Opt::None,
                );
                let raw = event.value(working, access, 6);
                let collected = event.value(working, access, 7);
                let Opt::Some { value } = compile_cumulative_fee_cap(
                    rate,
                    *rounding,
                    quantum,
                    &terms.full_payout,
                    fill,
                    &CumulativeFeeTotalsExpressions {
                        raw: raw.clone(),
                        collected: collected.clone(),
                    },
                    &input(assessment),
                ) else {
                    return Err("source cumulative fee cap expression is invalid".to_owned());
                };
                event.increment(
                    working,
                    access,
                    6,
                    subtract_expression(&value.next_raw, &raw),
                );
                event.increment(
                    working,
                    access,
                    7,
                    subtract_expression(&value.next_collected, &collected),
                );
                value.fee
            }
            FeeSchedule::FlatTicket { .. } => {
                event.increment(working, access, 9, fill.quantity.clone());
                exact::fee_expression::FeeExpression {
                    charge: constant(0),
                    domain: vec![fill.quantity.clone()],
                }
            }
            schedule @ (FeeSchedule::Zero
            | FeeSchedule::PerContract { .. }
            | FeeSchedule::Notional { .. }
            | FeeSchedule::Quadratic { .. }
            | FeeSchedule::MinTicketPerContract { .. }
            | FeeSchedule::MinTicketNotional { .. }
            | FeeSchedule::TieredNotional { .. }
            | FeeSchedule::CarryFinancing { .. }) => {
                let Opt::Some { value } = compile_execution_fee(
                    schedule,
                    &fill.quantity,
                    &fill.yes_price,
                    &fill.outlay_price,
                    &terms.full_payout,
                ) else {
                    return Err("native per-execution fee program is invalid".to_owned());
                };
                value
            }
        };
        event.constraints.extend(fee.domain);
        Ok(fee.charge)
    }

    fn ticket_event(&mut self, index: usize, key: usize) -> Result<(), String> {
        let family = &self.orders[index];
        let FeeSchedule::FlatTicket { fee } = &family.exemplar.terms.taker_fee else {
            return Ok(());
        };
        let fee = fee.clone();
        let working = family.working;
        let mut event = self.source.event(
            json!({"kind":"native_ticket_assessment","family":index}),
            input(self.elapsed),
            Vec::new(),
        );
        let access = self.source.lookup(&mut event, working, vec![input(key)]);
        let phase = event.value(working, access, 0);
        event
            .constraints
            .push(subtract_expression(&phase, &constant(1)));
        event
            .constraints
            .push(subtract_expression(&constant(2), &phase));
        let bound_family = event.value(working, access, 2);
        equality(
            &mut event,
            bound_family,
            constant(u64::try_from(index).expect("source family fits u64")),
        );
        let executed = event.value(working, access, 9);
        let paid = event.value(working, access, 10);
        let assessment = self.source.coordinate(
            json!({"kind":"native_ticket_assessment_amount","family":index}),
            Opt::None,
        );
        let Opt::Some { value } = exact::fee_expression::compile_ticket_assessment(
            &fee,
            &executed,
            &paid,
            &input(assessment),
        ) else {
            return Err("source ticket obligation is invalid".to_owned());
        };
        event.constraints.extend(value.fee.domain);
        event.increment(
            working,
            access,
            10,
            subtract_expression(&value.next_paid, &paid),
        );
        event.increment(working, access, 12, negate(value.fee.charge.clone()));
        event.increment_global(family.commitment, negate(value.fee.charge.clone()));
        for coordinate in family.cash.clone() {
            event.increment_global(coordinate, negate(value.fee.charge.clone()));
            event.require_cash(coordinate, self.maintenance[&coordinate].clone());
        }
        self.source.finish(event);
        Ok(())
    }

    pub fn control_program(
        &self,
        pools: &[NativePool],
    ) -> Result<(InvariantProgram, MapProgram, Vec<StateConstraint>), String> {
        self.program(pools, None)
    }

    pub fn invariant_program(
        &self,
        pools: &[NativePool],
        controls: &[(usize, Expr)],
    ) -> Result<(InvariantProgram, MapProgram, Vec<StateConstraint>), String> {
        self.program(pools, Some(controls))
    }

    fn program(
        &self,
        pools: &[NativePool],
        controls: Option<&[(usize, Expr)]>,
    ) -> Result<(InvariantProgram, MapProgram, Vec<StateConstraint>), String> {
        if !self.source_faults.is_empty() {
            return Err(self.source_faults.join("; "));
        }
        if !self.one_currency {
            return Err("joint native wealth requires the original conversion and numeraire laws for every owned asset".to_owned());
        }
        let ids = pools.iter().map(|pool| pool.id).collect::<BTreeSet<_>>();
        if ids.len() != pools.len() || ids != self.pool_states.keys().copied().collect() {
            return Err("native policy omits or duplicates an original capital pool".to_owned());
        }
        let (mut program, mut maps, mut obligations) = self.source.lower()?;
        let Some(controls) = controls else {
            return Ok((program, maps, obligations));
        };
        let expected = self
            .source
            .controls
            .iter()
            .copied()
            .collect::<BTreeSet<_>>();
        let observed = self
            .source
            .state
            .iter()
            .zip(&self.source.observations)
            .filter_map(|(coordinate, value)| {
                matches!(value, Opt::Some { .. }).then_some(*coordinate)
            })
            .collect::<Vec<_>>();
        let mut supplied = BTreeSet::new();
        let mut replacements = (0..self.source.dimension).map(input).collect::<Vec<_>>();
        for (coordinate, expression) in controls {
            if !expected.contains(coordinate)
                || !supplied.insert(*coordinate)
                || !exact::policy_invariant::state_expression(expression, &observed)
            {
                return Err("native feedback must bind each original control exactly once using observed information".to_owned());
            }
            replacements[*coordinate] = expression.clone();
        }
        if supplied != expected {
            return Err("native feedback omits an original control coordinate".to_owned());
        }
        let replace = |expression: &Expr| match exact::policy_operator::substitute_expression(
            expression,
            &replacements,
        ) {
            Opt::Some { value } => Ok(value),
            Opt::None => Err("native source expression has an invalid coordinate".to_owned()),
        };
        for event in &mut program.events {
            event.transition.constraints = event
                .transition
                .constraints
                .iter()
                .map(&replace)
                .collect::<Result<_, _>>()?;
            event.transition.elapsed = replace(&event.transition.elapsed)?;
            for path in &mut event.transition.coordinates {
                path.opening = replace(&path.opening)?;
                for posting in &mut path.postings {
                    posting.occurs = replace(&posting.occurs)?;
                    posting.inputs = posting
                        .inputs
                        .iter()
                        .map(&replace)
                        .collect::<Result<_, _>>()?;
                }
            }
            for cash in &mut event.cash {
                cash.required = cash
                    .required
                    .iter()
                    .map(&replace)
                    .collect::<Result<_, _>>()?;
            }
        }
        for event in &mut maps.events {
            for accesses in &mut event.accesses {
                for access in accesses {
                    access.key = access.key.iter().map(&replace).collect::<Result<_, _>>()?;
                    access.increments = access
                        .increments
                        .iter()
                        .map(&replace)
                        .collect::<Result<_, _>>()?;
                }
            }
        }
        obligations.clear();
        for expression in &self.source.control_obligations {
            obligations.push(exact::policy_state::state_form(
                &program.state,
                &replace(expression)?,
            ));
        }
        Ok((program, maps, obligations))
    }

    pub fn cash_coordinates_iter(&self) -> impl Iterator<Item = usize> + '_ {
        self.pool_states
            .values()
            .chain(self.component_states.values())
            .copied()
    }

    pub fn control_families(&self) -> &[NativeControlFamily] {
        &self.control_families
    }

    /// The vector is an evaluation frame, not a completion of missing observations.
    /// Every expression is checked against `observed_coordinates` before it may read it.
    pub fn current_observations(&self) -> Result<Vec<Q>, String> {
        if self.source.state.len() != self.source.observations.len() {
            return Err("native observation/state dimensions differ".to_owned());
        }
        let mut values = vec![Q::zero(); self.source.dimension];
        for (&coordinate, observation) in self.source.state.iter().zip(&self.source.observations) {
            if coordinate >= values.len() {
                return Err("native observation lies outside its source environment".to_owned());
            }
            if let Opt::Some { value } = observation {
                values[coordinate] = value.clone();
            }
        }
        Ok(values)
    }

    fn observed_coordinates(&self) -> Vec<usize> {
        self.source
            .state
            .iter()
            .zip(&self.source.observations)
            .filter_map(|(&coordinate, value)| {
                matches!(value, Opt::Some { .. }).then_some(coordinate)
            })
            .collect()
    }

    pub fn evaluate_feedback(
        &self,
        controls: &[(usize, Expr)],
    ) -> Result<Vec<NativeControlChoice>, String> {
        struct Observations<'a>(&'a [Q]);
        impl exact::amount::Inputs<usize> for Observations<'_> {
            fn value(&self, coordinate: &usize) -> Q {
                self.0[*coordinate].clone()
            }
        }
        let current = self.current_observations()?;
        let observed = self.observed_coordinates();
        let expected = self
            .source
            .controls
            .iter()
            .copied()
            .collect::<BTreeSet<_>>();
        let mut evaluated = BTreeMap::new();
        for (coordinate, expression) in controls {
            if !expected.contains(coordinate)
                || evaluated.contains_key(coordinate)
                || !exact::policy_invariant::state_expression(expression, &observed)
            {
                return Err(
                    "native feedback must bind each control once from actual observed coordinates"
                        .to_owned(),
                );
            }
            evaluated.insert(*coordinate, expression.eval(&Observations(&current)));
        }
        if evaluated.len() != expected.len() {
            return Err("native feedback omits an original control".to_owned());
        }
        let mut choices = Vec::new();
        for family in &self.control_families {
            let quantity = &evaluated[&family.quantity_coordinate];
            let reserve = &evaluated[&family.reserve_coordinate];
            if quantity.is_negative() || reserve.is_negative() {
                return Err("native quantity and debit commitment must be nonnegative".to_owned());
            }
            if quantity.is_zero() {
                if !reserve.is_zero() {
                    return Err(
                        "an idle control cannot create an unbound cash commitment".to_owned()
                    );
                }
                continue;
            }
            let key = &evaluated[&family.route_coordinate];
            let mut routes = family
                .routes
                .iter()
                .filter(|route| *key == Q::from_u64(route.route_key));
            let route = routes
                .next()
                .ok_or("native feedback route has no original current binding")?;
            if routes.next().is_some() {
                return Err("native feedback route binding is not unique".to_owned());
            }
            choices.push(NativeControlChoice {
                family: family.family,
                route_key: route.route_key,
                native_order_id: route.native_order_id.clone(),
                level_index: route.level_index,
                quantity: quantity.clone(),
                proposed_reserve: reserve.clone(),
            });
        }
        Ok(choices)
    }

    pub fn funded_invariant_candidate(
        &self,
        program: &InvariantProgram,
        maps: &MapProgram,
        controls: &[(usize, Expr)],
    ) -> Result<FundedCandidate, String> {
        // The current evaluation binds the proposed actions to original observations. It
        // does not replace the separate all-state control-admissibility proof.
        self.evaluate_feedback(controls)?;
        let mut pools = Vec::new();
        for coordinate in self.cash_coordinates_iter() {
            let reserved = self
                .orders
                .iter()
                .filter(|family| family.cash.contains(&coordinate))
                .fold(constant(0), |sum, family| {
                    add_expression(&sum, &input(family.commitment))
                });
            pools.push(proposer::invariant::PoolSolvency {
                cash_coordinate: coordinate,
                maintenance: self.maintenance[&coordinate].clone(),
                reserved,
            });
        }
        let mut replacements = (0..self.source.dimension).map(input).collect::<Vec<_>>();
        for (coordinate, expression) in controls {
            replacements[*coordinate] = expression.clone();
        }
        let mut obligations = Vec::new();
        for expression in &self.source.control_obligations {
            let Opt::Some { value } =
                exact::policy_operator::substitute_expression(expression, &replacements)
            else {
                return Err("native control obligation has an unbound coordinate".to_owned());
            };
            obligations.push(exact::policy_state::state_form(&program.state, &value));
        }
        let mut predicates = vec![Vec::new(); maps.maps.len()];
        predicates[self.resource_map].push(input(maps.maps[self.resource_map].schema.values[0]));
        for family in &self.positions {
            let values = &maps.maps[family.map].schema.values;
            // These are proof-search candidates. Signed quantity and unpaid cash are never
            // silently declared positive, and no quantity is capped at its opening value.
            predicates[family.map].extend([
                input(values[1]),
                add_expression(&input(values[0]), &input(values[1])),
                input(values[2]),
                add_expression(&input(values[2]), &input(values[3])),
            ]);
        }
        for (index, family) in self.orders.iter().enumerate() {
            let catalog = &maps.maps[family.catalog].schema;
            for part in [3, 4, 5] {
                predicates[family.catalog].push(input(catalog.values[part]));
            }
            predicates[family.catalog]
                .push(subtract_expression(&constant(1), &input(catalog.values[5])));
            let coordinate = self.control_families[index].route_coordinate;
            if let Some((_, Expr::Const { value: selected })) =
                controls.iter().find(|(part, _)| *part == coordinate)
            {
                if let Some(cell) = catalog
                    .initial
                    .iter()
                    .find(|cell| cell.key.as_slice() == std::slice::from_ref(selected))
                {
                    for (part, original) in cell.values.iter().enumerate() {
                        let difference =
                            subtract_expression(&input(catalog.values[part]), original);
                        for target in [difference.clone(), negate(difference)] {
                            predicates[family.catalog].push(at_key(
                                input(catalog.key[0]),
                                selected,
                                target,
                            ));
                        }
                    }
                }
            }
        }
        if let Some(family) = self.orders.first() {
            let working = &maps.maps[family.working];
            let values = &working.schema.values;
            predicates[family.working].extend([
                input(values[0]),
                subtract_expression(&constant(3), &input(values[0])),
                input(values[4]),
                input(values[9]),
                input(values[11]),
                input(values[12]),
                subtract_expression(&input(values[11]), &input(values[4])),
                subtract_expression(&input(values[11]), &input(values[9])),
                Expr::IfLe {
                    a: Box::new(input(values[0])),
                    b: Box::new(constant(0)),
                    when_le: Box::new(negate(input(values[12]))),
                    otherwise: Box::new(constant(0)),
                },
            ]);
            for aggregate in &working.aggregates {
                predicates[family.working].push(aggregate.contribution.clone());
                obligations.push(exact::policy_state::state_form(
                    &program.state,
                    &input(aggregate.coordinate),
                ));
            }
        }
        Ok((pools, obligations, predicates))
    }

    pub fn check_feedback_admissibility(
        &self,
        program: &InvariantProgram,
        maps: &MapProgram,
        invariant: &MapInvariantWitness,
    ) -> Result<Vec<NativeControlProof>, String> {
        let mut established = Vec::new();
        for guard in &self.control_guards {
            let Opt::Some { value: group } = exact::policy_map_program::map_control_claims(
                program,
                maps,
                invariant,
                guard.event,
                &guard.guards,
            ) else {
                return Err(format!(
                    "native submission {} has invalid source control conditions",
                    guard.event
                ));
            };
            let mut proofs = Vec::new();
            for (index, target) in group.claims.targets.iter().enumerate() {
                proofs.push(
                    proposer::invariant::prove_constraint(
                        &group.state,
                        target,
                        &group.claims.premises,
                        &group.claims.bounds,
                    )
                    .map_err(|error| {
                        format!(
                            "native submission {} control condition {}: {error}",
                            guard.event, guard.guards[index]
                        )
                    })?,
                );
            }
            proposer::qmath::verdict_to_result(
                exact::policy_map_program::check_map_control_admissibility(
                    program,
                    maps,
                    invariant,
                    guard.event,
                    &guard.guards,
                    &proofs,
                ),
            )
            .map_err(|error| {
                format!(
                    "native submission {} control certificate: {error}",
                    guard.event
                )
            })?;
            established.push(NativeControlProof {
                event: guard.event,
                conditions: guard.guards.clone(),
                proofs,
            });
        }
        Ok(established)
    }

    pub fn verify_feedback_admissibility(
        &self,
        program: &InvariantProgram,
        maps: &MapProgram,
        invariant: &MapInvariantWitness,
        certificates: &[NativeControlProof],
    ) -> Result<(), String> {
        if certificates.len() != self.control_guards.len() {
            return Err("native control certificate omits or adds source events".to_owned());
        }
        for (guard, certificate) in self.control_guards.iter().zip(certificates) {
            if certificate.event != guard.event || certificate.conditions != guard.guards {
                return Err(
                    "native control certificate changed the original condition coverage".to_owned(),
                );
            }
            proposer::qmath::verdict_to_result(
                exact::policy_map_program::check_map_control_admissibility(
                    program,
                    maps,
                    invariant,
                    guard.event,
                    &guard.guards,
                    &certificate.proofs,
                ),
            )
            .map_err(|error| {
                format!(
                    "native submission {} stored control certificate: {error}",
                    guard.event
                )
            })?;
        }
        Ok(())
    }

    pub fn initial_wealth_interval(
        &self,
        program: &InvariantProgram,
    ) -> Result<ScalarInterval, String> {
        let mut bounds = program.bounds.clone();
        for (coordinate, observation) in self.source.state.iter().zip(&self.source.observations) {
            if let Opt::Some { value } = observation {
                bounds[*coordinate] = Opt::Some {
                    value: exact::policy_interval::interval_singleton(value),
                };
            }
        }
        // The actual source initial equalities bind each complete map aggregate. Evaluating
        // their original right-hand sides gives an anchor; the growth checker still proves
        // its initial bias inequality from those exact equalities.
        let mut replacements = (0..self.source.dimension).map(input).collect::<Vec<_>>();
        for map in &self.source.maps {
            for aggregate in &map.declaration.aggregates {
                let mut total = constant(0);
                for index in 0..map.declaration.schema.initial.len() {
                    let Opt::Some { value } = exact::policy_map::map_initial_predicate(
                        program,
                        &map.declaration.schema,
                        Opt::Some { value: index },
                        &aggregate.contribution,
                    ) else {
                        return Err("original aggregate value binding is invalid".to_owned());
                    };
                    total = add_expression(&total, &value);
                }
                replacements[aggregate.coordinate] = total;
            }
        }
        let Opt::Some { value } =
            exact::policy_operator::substitute_expression(&self.source.wealth, &replacements)
        else {
            return Err("original wealth uses an invalid source coordinate".to_owned());
        };
        let Opt::Some { value } = exact::policy_interval::expression_interval(&value, &bounds)
        else {
            return Err(
                "original total wealth has no source-established finite upper anchor".to_owned(),
            );
        };
        Ok(value)
    }

    pub fn identity(&self) -> Value {
        json!({"source_program":self.source.identity(),"retained_book_routes":self.retained_controls,
            "native_control_routes":self.interpreted_controls,"source_faults":self.source_faults,
            "parameter_sources":self.parameter_sources.iter().map(|source|json!({"source":name(source.source.id()),"digest":source.digest.bytes()})).collect::<Vec<_>>()})
    }
}

#[cfg(test)]
mod lifecycle_tests {
    use super::*;
    use exact::name::{Agreement, Scoped};
    use tape::record::{Direction, Envelope, Record, Seq};

    fn original_public_fold() -> intake::Fold {
        let sources = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
        let mut frames = intake::provenance::load_source_bundle(&sources)
            .expect("original sources")
            .frames
            .into_iter()
            .map(|frame| (frame.origin, frame.channel, frame.payload))
            .collect::<Vec<_>>();
        for (channel, bytes) in [
            ("rest/events", include_bytes!("../../../rows/evidence/fixtures/polymarket-us/catalog/rest_events_price_range.json").as_slice()),
            ("rest/book", include_bytes!("../../../rows/evidence/fixtures/polymarket-us/catalog/rest_market_book.json").as_slice()),
        ] {
            let original: Value = serde_json::from_slice(bytes).expect("original public response");
            frames.push(("polymarket-us".to_owned(),channel.to_owned(),
                serde_json::to_vec(&original["payload"]).expect("native response")));
        }
        let mut fold = intake::Fold::new();
        for (index, (origin, channel, payload)) in frames.into_iter().enumerate() {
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
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload,
                },
            });
            assert!(outcome.decode_error.is_none());
        }
        fold.prepare_source_texts()
            .expect("retained governing passages");
        fold
    }

    struct Values(Vec<Q>);
    impl exact::amount::Inputs<usize> for Values {
        fn value(&self, index: &usize) -> Q {
            self.0[*index].clone()
        }
    }

    #[test]
    fn original_future_lifecycle_law_does_not_change_current_applicability() {
        let fold = original_public_fold();
        let input = super::super::compile_view(
            fold.view(),
            &reading::corpus::Corpus::default(),
            &fold.view().current_utc().expect("original receipt clock"),
        );
        let source = input.continuation.as_ref().expect("source continuation");
        let listing = Agreement::of(Scoped::of(
            b"polymarket-us market",
            b"cpc-btc-pricerange-yr-12-31-2026-47500",
        ));
        let key = ("polymarket-us".to_owned(), scoped_key(listing.id()));
        let query = |kind| reading::continuation::PostingLawQuery {
            origin: &key.0,
            account: None,
            listing: &listing,
            kind,
            tags: &[],
            parameters: source.term_query.query(),
        };
        assert!(
            source
                .source
                .resolve_posting_law(fold.view(), &query("position_market_value"))
                .is_ok()
        );
        assert!(
            source
                .source
                .resolve_posting_law(fold.view(), &query("closed_position_quantity"))
                .is_err(),
            "an open market does not acquire a current termination fact"
        );
        let binding = lifecycle_law(fold.view(), source, "", &key, &mut Vec::new())
            .expect("original future law");
        assert_eq!(
            source.source.laws[binding.index].declaration.id,
            "pmus.terminated_position_quantity"
        );
        assert_eq!(
            binding.future[0].values,
            vec!["INSTRUMENT_STATE_TERMINATED"]
        );
        let mut program = SourceProgram::new();
        let mut event = binding
            .resolution_event(source, &mut program, 0, constant(0), vec![binding.index])
            .expect("source resolution occurrence");
        assert!(
            program.state.is_empty(),
            "future lifecycle is not observed controller information"
        );
        assert!(
            event
                .constraints
                .iter()
                .all(|condition| !condition.eval(&Values(vec![Q::one()])).is_negative())
        );
        assert!(
            event
                .constraints
                .iter()
                .any(|condition| condition.eval(&Values(vec![Q::zero()])).is_negative()),
            "a nonmatching original lifecycle symbol cannot use this closure law"
        );
        assert!(
            source
                .source
                .resolve_posting_law(fold.view(), &query("closed_position_quantity"))
                .is_err()
        );

        let transition = LifecycleTransition {
            occurrence: event.occurrence,
            law: binding.index,
            scope: binding.scope.clone(),
        };
        let mut execution = program.event(
            json!({"kind":"native_execution"}),
            constant(0),
            vec![binding.index],
        );
        assert!(
            binding
                .bind(source, &mut program, &mut execution, &transition)
                .is_err(),
            "a resolution binding cannot be transferred to another native occurrence"
        );
        let mut changed = binding.clone();
        changed.scope.when[0].values = vec!["INSTRUMENT_STATE_ACTIVE".to_owned()];
        assert!(
            changed
                .bind(source, &mut program, &mut event, &transition)
                .is_err()
        );
        let mut changed = binding.clone();
        changed.future.clear();
        assert!(
            changed
                .bind(source, &mut program, &mut event, &transition)
                .is_err()
        );
    }
}
