//! Conditional one-release valuation. A response law supplies a distribution of
//! *ordered fills*, never a dollar return. Reconstruct each action on the private
//! side of the information boundary; do not send balances or routes to the issuer.
//! This forecast is not proof of keeper closure, intervention support or authority.

use std::collections::BTreeMap;

use exact::amount::{Rounding, ScalarExpr};
use exact::certificate::{check_pool_funding, CertPoolBalance, CertPoolEntry};
use exact::conservation::{
    binary_execution_claim, check_cash_path, claim_after, claim_value,
    remaining_commitment, ClaimPosition, Occurrence, PostingTerm, TermPosting,
};
use exact::fees::{FeeSchedule, FillTerm};
#[cfg(test)]
use exact::conservation::funded_binary_claim;
use exact::funding::{fill_debit, least_fills};
use intake::forecast::measured::Cash;
use exact::name::{Agreement, Scoped};
use exact::num::{PosMag, PosQ, Sign, Q};
use exact::opt::Opt;
use exact::policy_certificate::{
    InputScaling, PolicyAction, PolicyCoordinates, PolicyLaw, PolicyModel, PolicyOutcome,
    PolicyPool, PolicyPoolPath, PolicyPosting, PolicyState,
};
use exact::schema::Side;
use intake::forecast::NativeDomain;
use proposer::growth::{solve_recovery, verify_recovery, RecoverySolution, ReleaseSolution};
use reading::corpus::Corpus;
use serde_json::{json, Value};
use view::{scoped_key, OrderFeeFoldSpec, ResolvedVenueTerms, View};

use super::{
    checked, compile_routes, name, opt, order_debit, policy_model_json, positions, qs, role_fees, DeclaredPolicy,
    EconomicInput, NativePool,
};
use crate::settlement::response::{compile_strategy, Basket, Fill, Law, Leg, Responses, Strategy};

/// One indivisible conditional program. A policy coin chooses one program,
/// never the concatenation of every branch with positive mass.
pub struct Program {
    pub action: usize,
    pub strategy: Option<Strategy>,
    pub instructions: Vec<Instruction>,
    pub resources: Vec<(u64, Q)>,
}

pub struct Instruction {
    pub pool_id: u64,
    pub native_id: String,
    pub book_seq: Option<u64>,
    pub account: String,
    pub origin: String,
    pub listing: view::Key,
    pub buy: bool,
    pub reduce_only: bool,
    pub limit: Q,
    pub quantity: Q,
    pub condition: String,
    pub maximum_debit: Q,
    settlement: LegSettlement,
}

#[derive(Clone)]
enum LegSettlement {
    Claim(usize),
    Delivery {
        base_pool: u64,
        partition: Box<exact::funding::SpotPartition>,
        loss: Q,
    },
}

impl Instruction {
    /// Gross opening draw and settled quote return. A binary settlement
    /// also has a separate grade-dependent payoff. Its unit cannot be used
    /// to mark physical inventory.
    fn partition_at(
        &self, native: &super::NativeOrder, quantity: &Q, limit: &Q,
    ) -> Result<(Q, Q), String> {
        if quantity.is_zero() { return Ok((Q::zero(), Q::zero())); }
        let terms = &native.terms;
        match (&self.settlement, &native.binding) {
            (LegSettlement::Claim(_), super::NativeBinding::Claim { .. }) => {
                Ok((super::claim_partition(terms, native.side, quantity, limit)?, Q::zero()))
            }
            (LegSettlement::Delivery { .. }, super::NativeBinding::Delivery(d)) => {
                let spec = super::order_spec(terms, native.side, quantity, limit);
                let part = super::delivery_prefix(terms, &d.exchange, &spec, false)?;
                Ok((part.reserve.quote, part.recovered_quote))
            }
            _ => Err("native partition changed its delivery".into()),
        }
    }

    pub(super) fn maximum_loss(&self) -> &Q {
        match &self.settlement {
            LegSettlement::Claim(_) => &self.maximum_debit,
            LegSettlement::Delivery { loss, .. } => loss,
        }
    }

    pub(super) fn funding(&self) -> impl Iterator<Item = (u64, &Q)> {
        let base = match &self.settlement {
            LegSettlement::Claim(_) => None,
            LegSettlement::Delivery { base_pool, partition, .. } => {
                Some((*base_pool, &partition.reserve.base))
            }
        };
        std::iter::once((self.pool_id, &self.maximum_debit)).chain(base)
    }

    pub(super) fn receipt(&self) -> Value {
        let mut row = json!({"native":self.native_id,"book_seq":self.book_seq,"pool":self.pool_id,
            "origin":self.origin,"account":self.account,"listing":self.listing,"buy":self.buy,
            "reduce_only":self.reduce_only,"limit":qs(&self.limit),"quantity":qs(&self.quantity),
            "condition":self.condition,"maximum_debit":qs(&self.maximum_debit)});
        if let LegSettlement::Delivery { base_pool, partition, loss } = &self.settlement {
            row["delivery"] = json!({"base_pool":base_pool,"base_reserve":qs(&partition.reserve.base),
                "quote_reserve":qs(&partition.reserve.quote),"maximum_loss":qs(loss),
                "completed_quote_credit":qs(&partition.recovered_quote)});
        }
        row
    }
}

impl Program {
    /// The wire encoder serves both the production admission path and the
    /// independent commitment checker. A prefix by itself cannot promise
    /// the value of a later cancellation, resubmission or hedge.
    fn check_immediate(&self) -> Result<(), String> {
        use crate::settlement::response::Transition;
        let Some(strategy) = &self.strategy else { return Ok(()) };
        let cursor = strategy.cursor();
        let Some(((0, _), commands)) = cursor.commands() else {
            return Err("no currently executable command".into());
        };
        if strategy.needs_successor()
            || commands.len() != self.instructions.len()
            || commands.iter().enumerate().any(|(i, (leg, cmd))| {
                *leg != i || !matches!(cmd, Transition::Submit)
            })
        {
            return Err("conditional successor needs its own fresh activation".into());
        }
        Ok(())
    }

    pub fn receipt(&self) -> Value {
        json!({"action":self.action,"epochs":self.strategy.as_ref().map(Strategy::receipt),
            "resources":self.resources.iter().map(|(id,q)|json!([id,qs(q)])).collect::<Vec<_>>(),
            "instructions":self.instructions.iter().map(Instruction::receipt).collect::<Vec<_>>()})
    }
}

/// Each action names a whole basket and each outcome a single release of
/// segregated balances. No proceeds are reused between mutually exclusive paths.
pub struct Valuation {
    pub(crate) unit: view::Key,
    /// Distinct vertices of a survivor share one settlement envelope.
    survivors: Vec<[u8; 32]>,
    route_scope: Option<std::sync::Arc<BTreeMap<view::Key, Agreement>>>,
    pub policy: DeclaredPolicy,
    pub solution: RecoverySolution,
    /// Original action indices. A censor that leaves the final fill count
    /// open is not a known reward with merely an unknown delivery time.
    pub action_indices: Vec<usize>,
    pub open_executions: Vec<usize>,
    open_programs: Vec<OpenAllocation>,
    committed: Vec<Q>,
    last_occurrence: u64,
    pub excluded_allocations: Vec<Value>,
    pub(crate) programs: Vec<Program>,
    pub(crate) hold: usize,
    /// Grade and clock at compilation, independent of any subsequent signal.
    pub(super) grades: Vec<Vec<usize>>,
    // Time of every posting in exactly CashBook::release order. Mutually
    // exclusive outcomes retain separate clocks, even on zero-mass paths.
    posting_ns: Vec<Vec<Vec<Vec<u64>>>>,
    /// Per-pool upper credit of holding the opening inventory through an
    /// arbitrary review. A comparison envelope, never a source of cash.
    review_hold: Vec<Q>,
    /// Credited only to the comparison with holding. A disjoint paid-in-
    /// full right needs no prediction of its fixing to bound its value.
    external_hold: Vec<Q>,
    pub(super) censored: Vec<Vec<bool>>,
    pub(super) cut: u64,
    pub(super) source: [u8; 32],
}

/// Keep observed prefixes even if another outcome of the same allocation
/// leaves a live order. Such rows have no fixed release reward. The finite
/// horizon compiler can still charge their entire unreturned reservation.
struct OpenAllocation {
    program: Program,
    paths: Vec<Vec<PolicyPoolPath>>,
    posting_ns: Vec<Vec<Vec<u64>>>,
    probabilities: Vec<Vec<Q>>,
}

impl Valuation {
    pub(crate) fn allocations(&self) -> impl Iterator<Item=&Program> {
        self.programs.iter().chain(self.open_programs.iter().map(|a| &a.program))
    }
    pub(crate) fn program(&self,index:usize)->Result<&Program,String>{self.allocations().nth(index).ok_or_else(||"foreign native allocation".into())}

    pub fn beats_hold(&self) -> bool {
        self.solution.lower.is_positive()
            && self
                .solution
                .lower
                .sub(&self.solution.pure[self.hold].1)
                .is_positive()
    }
    /// Inverse CDF at a caller's independent unit-interval draw. This is a
    /// model-relative choice only; it cannot be spent at the order boundary.
    pub fn choose(&self, draw: &Q) -> Result<&Program, String> {
        if draw.is_negative() || !Q::one().sub(draw).is_positive() {
            return Err("draw outside [0,1)".into());
        }
        if !self.beats_hold() {
            return Ok(&self.programs[self.hold]);
        }
        let mut mass = Q::zero();
        for (p, program) in self.solution.action_probability.iter().zip(&self.programs) {
            mass = mass.add(p);
            if mass.sub(draw).is_positive() {
                return Ok(program);
            }
        }
        Err("policy distribution lost mass".into())
    }
    /// Check a private program against the same physical cut as its source.
    /// Returns digests only. No executable instruction can escape a trial.
    /// Time/queue treatment is committed before the fill, never fitted later.
    pub fn wire_commitments(
        &self,
        view: &View,
        draw: &Q,
        prefix: &str,
        deadline: u64,
    ) -> Result<Vec<[u8; 32]>, String> {
        if self.cut != view.cut_u64() || prefix.is_empty() || deadline == 0 {
            return Err("stale or unbound policy".into());
        }
        let at = view.current_utc().ok_or("missing economic clock")?;
        let input = compile_routes(view, &Corpus::from_view(view), &at, self.route_scope.as_deref());
        if self.source != crate::persistence::input_identity_digest(&input.identity)? {
            return Err("foreign policy evidence".into());
        }
        let program=self.choose(draw)?;
        Ok(Self::encode(&input,view,program,prefix,deadline)?.iter().map(|b|tape::blob::sha256_bytes(b)).collect())
    }
    pub(crate) fn encode(input:&EconomicInput,view:&View,program:&Program,prefix:&str,deadline:u64)->Result<Vec<Vec<u8>>,String>{
        use intake::order_wire::OutboundOrderIntent;
        use view::OrderIntent;
        if input.cut!=view.cut_u64() || prefix.is_empty() || deadline==0 {return Err("stale native instruction".into());}
        program.check_immediate()?;
        let mut wires = Vec::new();
        for (i, p) in program.instructions.iter().enumerate() {
            let native = input
                .orders
                .iter()
                .find(|o| {
                    o.id == p.native_id
                        && o.pool_id == p.pool_id
                        && o.origin == p.origin
                        && o.account == p.account
                        && scoped_key(o.listing.id()) == p.listing
                })
                .ok_or("missing native order allocation")?;
            let pool = input
                .pools
                .iter()
                .find(|pool| pool.id == p.pool_id)
                .ok_or("missing native cash pool")?;
            let time_in_force=crate::settlement::response::time_in_force(&p.condition)?;
            let intent = if matches!(&native.binding, super::NativeBinding::Delivery(_)) {
                OrderIntent::from_two_way_side(native.side)
            } else { match (p.buy, p.reduce_only) {
                (true, false) => OrderIntent::BuyLong,
                (false, false) => OrderIntent::BuyShort,
                (true, true) => OrderIntent::SellShort,
                (false, true) => OrderIntent::SellLong,
            }};
            let client_order_id = format!("{prefix}-{i}");
            if view.has_client_order_id(&p.origin, &p.account, &client_order_id) {
                return Err("reused policy client identity".into());
            }
            let order = OutboundOrderIntent {
                origin: p.origin.clone(),
                account: p.account.clone(),
                client_order_id,
                listing_code: std::str::from_utf8(native.listing.id().code())
                    .map_err(|e| e.to_string())?
                    .to_owned(),
                intent,
                qty: p.quantity.clone(),
                limit_price: p.limit.clone(),
                worst_debit: p.maximum_debit.clone(),
                worst_loss: p.maximum_loss().clone(),
                time_in_force,
                post_only: false,
                deadline_monotonic_ns: deadline,
            };
            let bytes = super::reserve::checked_wire(view, &pool.asset, &order)?;
            wires.push(bytes);
        }
        Ok(wires)
    }
    pub fn receipt(&self) -> Value {
        let s = &self.solution;
        let witness = |w: &ReleaseSolution| json!({"lower":qs(&w.lower),"upper":qs(&w.upper),"x":w.action_probability.iter().map(qs).collect::<Vec<_>>(),"dual":w.upper_weights.iter().map(qs).collect::<Vec<_>>()});
        json!({"scope":"fixed terminal cash conditional on final executions and unchanged charges through release; one period only; elapsed on censored rows is a lower endpoint, not a release; open executions outside both bounds",
            "excluded_allocations":self.excluded_allocations,
            "actions":self.action_indices,"open_executions":self.open_executions,"right_censored":s.right_censored,
            "conditional_policy":{"programs":self.programs.iter().map(Program::receipt).collect::<Vec<_>>(),"hold":self.hold,"beats_hold":self.beats_hold()},
            "endpoint_witness":witness(&s.endpoints),"bounded_columns":s.bounded_actions,"bounded_witness":s.bounded.as_ref().map(witness),
            "pure_rate_brackets":s.pure.iter().map(|(l,u)|json!([qs(l),qs(u)])).collect::<Vec<_>>(),
            "model":policy_model_json(&self.policy),"lower_per_second":qs(&s.lower),"upper_per_second":qs(&s.upper),
            "action_probability":s.action_probability.iter().map(qs).collect::<Vec<_>>()})
    }
}

/// Terminal payoff sensitivity is identifiable even when every clock is
/// right-censored. This projection is explicitly BEFORE charges and NOT a
/// realized balance, a release time or an authorization to use an empirical law.
pub fn terminal_sensitivity(response: &Responses<'_>) -> Result<Value, String> {
    let assessment = response.assessment();
    sensitivity(
        assessment.view(),
        &assessment.issue().manifest.domain,
        response.actions(),
        response.laws(),
    )
}

pub(super) fn sensitivity(
    view: &View,
    domain: &NativeDomain,
    actions: &[Basket],
    forecasts: &[Law],
) -> Result<Value, String> {
    let flows_by_action = gross_paths(view, domain, actions)?;
    let mut report = Vec::new();
    for (i, (action, flows)) in actions.iter().zip(flows_by_action).enumerate() {
        let mut censored = Vec::new();
        let mut filled = Vec::new();
        for path in &action.outcomes {
            censored.push(if path.released { Q::zero() } else { Q::one() });
            filled.push(if path.fills.iter().any(|x| !x.is_empty()) {
                Q::one()
            } else {
                Q::zero()
            });
        }
        let mut laws = Vec::new();
        for law in forecasts {
            let p = law.probabilities.get(i).ok_or("missing intervention law")?;
            if !exact::growth_certificate::probability_law(p) {
                return Err("invalid action mass".into());
            }
            let expected = |v: &[Q]| {
                proposer::qmath::q_dot(p, v)
                    .map(|q| qs(&q))
                    .map_err(|e| e.to_string())
            };
            let mut amounts = Vec::new();
            for (asset, flow) in &flows {
                amounts.push(json!({"asset":asset,"gross":expected(flow)?}));
            }
            laws.push(json!({"id":law.id,"vertex":law.vertex,"fill_probability":expected(&filled)?,
                "censored_probability":expected(&censored)?,"expected_terminal_pnl_before_charges":amounts}));
        }
        report.push(json!({"basket":action.tag,"paths":action.outcomes.len(),"laws":laws}));
    }
    Ok(Value::Array(report))
}

fn delivery(view: &View, leg: &Leg) -> Result<super::shadow::Delivery, String> {
    let id = Agreement::of(Scoped::of(&leg.listing.0, &leg.listing.1));
    let listing = view.listing(&id).ok_or("missing exchange agreement")?;
    super::shadow::delivery(view, &listing)?
        .filter(|d| d.origin == leg.origin)
        .ok_or_else(|| "leg outside native claims and cited exchanges".into())
}

/// Price each decision with the holding arm in its settlement unit.
/// Keep original arm and law coordinates throughout. Sibling tickets
/// are alternatives and can have wholly unrelated funding requirements.
#[derive(serde::Serialize)]
pub(super) struct Exclusion {
    pub(super) action: usize,
    pub(super) reason: String,
    units: Vec<view::Key>,
}

#[derive(Default)]
pub(super) struct Scopes {
    pub(super) units: BTreeMap<view::Key, Vec<usize>>,
    pub(super) excluded: Vec<Exclusion>,
}

pub(super) fn scopes(view: &View, domain: &NativeDomain, actions: &[Basket]) -> Scopes {
    let claims = domain.factors.iter().flat_map(|factor| {
        factor.claims.iter().map(|key| (key, &factor.asset))
    }).collect::<BTreeMap<_, _>>();
    let mut result = Scopes::default();
    let mut holds = Vec::new();
    for (i, action) in actions.iter().enumerate() {
        if action.legs.is_empty() {
            holds.push(i);
            continue;
        }
        let keys = action.legs.iter().map(|leg| match claims.get(&leg.listing) {
            Some(&asset) => Ok(asset.clone()),
            None => delivery(view, leg).map(|d| scoped_key(d.exchange.quote.id())),
        }).collect::<Result<std::collections::BTreeSet<_>,_>>();
        let mut units = match keys {
            Ok(units) => units,
            Err(reason) => {
                result.excluded.push(Exclusion{action:i,reason,units:Vec::new()});
                continue;
            }
        };
        if units.len() != 1 {
            result.excluded.push(Exclusion{action:i,units:units.into_iter().collect(),
                reason:"joint release requires an executable native conversion path".into()});
            continue;
        }
        if let Some(unit) = units.pop_first() {
            result.units.entry(unit).or_default().push(i);
        }
    }
    if result.units.is_empty() {
        for f in &domain.factors {
            result.units.entry(f.asset.clone()).or_default();
        }
    }
    for arms in result.units.values_mut() {
        arms.extend_from_slice(&holds);
        arms.sort_unstable();
    }
    result
}

/// Gross terminal cash increments on precisely the issued paths. They do
/// not include the unobserved tail of any open execution.
pub(super) fn gross_paths(
    view: &View,
    domain: &NativeDomain,
    actions: &[Basket],
) -> Result<Vec<BTreeMap<view::Key, Vec<Q>>>, String> {
    let claims = domain
        .claims()
        .enumerate()
        .map(|(i, id)| {
            let listing = view.listing(&id).ok_or("missing public response claim")?;
            let law = super::shadow::settlement(view, &listing)?;
            let funding = law.award_funding()?;
            Ok((scoped_key(id.id()), (i, law.asset, funding)))
        })
        .collect::<Result<BTreeMap<_, _>, String>>()?;
    let outcomes = domain.cash_bounds()?;
    let mut result = Vec::new();
    for action in actions {
        let mut flows = BTreeMap::<view::Key, Vec<Q>>::new();
        let exchanges = action.legs.iter().map(|leg| {
            if claims.contains_key(&leg.listing) {
                Ok(None)
            } else {
                delivery(view, leg).map(|d| Some(d.exchange))
            }
        }).collect::<Result<Vec<_>, String>>()?;
        for (j, path) in action.outcomes.iter().enumerate() {
            let row = outcomes
                .get(path.settlement_row)
                .ok_or("missing joint payout row")?;
            if path.fills.len() != action.legs.len() {
                return Err("incomplete execution path".into());
            }
            for ((leg, fills), exchange) in action.legs.iter().zip(&path.fills).zip(&exchanges) {
                if let Some(x) = exchange {
                    for fill in fills {
                        let change = opt(exact::funding::spot_exchange(
                            leg.side, &fill.quantity, &x.units, &fill.price,
                        ), "invalid physical fill")?;
                        for (asset, amount) in [(&x.base, change.base), (&x.quote, change.quote)] {
                            let flow = flows.entry(scoped_key(asset.id()))
                                .or_insert_with(|| vec![Q::zero(); action.outcomes.len()]);
                            flow[j] = flow[j].add(&amount);
                        }
                    }
                    continue;
                }
                let (column, asset, funding) =
                    claims.get(&leg.listing).ok_or("foreign response claim")?;
                let profit = flows
                    .entry(scoped_key(asset.id()))
                    .or_insert_with(|| vec![Q::zero(); action.outcomes.len()]);
                for fill in fills {
                    let claim = checked(funding.position(leg.side, &fill.quantity))?;
                    let outlay = opt(
                        funding.outlay(leg.side, &fill.price),
                        "unbounded response fill",
                    )?;
                    profit[j] = profit[j]
                        .add(&claim_value(&claim, row[*column].adverse(leg.side)?))
                        .sub(&fill.quantity.mul(&outlay));
                }
            }
        }
        result.push(flows);
    }
    Ok(result)
}

/// The actual decision carries the complete joint path distribution, including
/// censored paths and all structural zeros. A rate, when present, is a
/// certificate for the supplied model; it does not confer wire authority.
pub struct Intervention {
    pub terminal: std::sync::Arc<Value>,
    pub paths: std::sync::Arc<Value>,
    pub unit: view::Key,
    pub(super) indices: Vec<usize>,
    pub release: Result<Valuation, String>,
}

impl Intervention {
    pub fn receipt(&self) -> Value {
        let rate = match &self.release {
            Ok(valuation) => valuation.receipt(),
            Err(reason) => json!({"refused":reason}),
        };
        json!({"unit":self.unit,"paths":self.paths.as_ref(),"pre_fee_execution_hypothesis":self.terminal.as_ref(),"one_release":rate})
    }
}

pub struct Population {
    pub(super) alternatives: Vec<Intervention>,
    pub(super) excluded: Vec<Exclusion>,
}

impl Population {
    pub fn receipt(&self) -> Value {
        json!({"by_unit":self.alternatives.iter().map(Intervention::receipt).collect::<Vec<_>>(),
            "excluded":self.excluded})
    }
}

pub(super) fn intervention_at(view:&View,input:&EconomicInput,r:&Responses<'_>)->Result<Population,String>{
    let gap = proposer::q_ratio_u64(1, 1_000_000_000).map_err(|e| e.to_string())?;
    at_input(view, r, input, 12, &gap)
}

fn response_paths(r: &Responses<'_>) -> Value {
    json!({
        "actions":r.actions().iter().map(|a|json!({"tag":a.tag,
            "legs":a.legs.iter().map(|l|{
                let mut leg=json!({"origin":l.origin,"listing":l.listing,"side":super::side_string(l.side),"limit":qs(&l.limit),"quantity":qs(&l.quantity),"condition":l.condition,"book_cut":l.book_seq});
                if l.reduce_only {leg["reduce_only"]=json!(true);}
                leg
            }).collect::<Vec<_>>(),
            "outcomes":a.outcomes.iter().map(|o| {
                let mut path = json!({"row":o.settlement_row,"successor":o.successor,"elapsed_ns":o.elapsed_ns,"released":o.released,
                    "fills":o.fills.iter().map(|leg|leg.iter().map(|f|json!({"role":format!("{:?}",f.role),"quantity":qs(&f.quantity),"price":qs(&f.price),"elapsed_ns":f.elapsed_ns})).collect::<Vec<_>>()).collect::<Vec<_>>()});
                if let Some(steps) = &o.trajectory { path["trajectory"] = json!(steps); }
                path
            }).collect::<Vec<_>>()})).collect::<Vec<_>>(),
        "laws":r.laws().iter().map(|law|json!({"id":law.id,"vertex":law.vertex,"action_path_probabilities":super::identity::rows(&law.probabilities)})).collect::<Vec<_>>()})
}

/// Only an issued, authenticated assessment can enter this public constructor.
/// A protocol with no response commitment cannot be retrofitted after the fact.
pub fn value(
    response: &Responses<'_>,
    log_terms: u64,
    gap_per_second: &Q,
) -> Result<Population, String> {
    let assessment = response.assessment();
    let view = assessment.view();
    let at = view.current_utc().ok_or("no issue clock")?;
    let blobs = assessment.desk().blob_store();
    let corpus = Corpus::from_view_with_loader(view, |id| blobs.get_verified(id))?;
    let manifest = &assessment.issue().manifest;
    let mut scope = manifest.domain.claims().map(|id| (scoped_key(id.id()), id)).collect::<BTreeMap<_, _>>();
    for leg in response.actions().iter().flat_map(|a| &a.legs) {
        scope.entry(leg.listing.clone()).or_insert_with(|| Agreement::of(Scoped::of(&leg.listing.0, &leg.listing.1)));
    }
    let input = compile_routes(view, &corpus, &at, Some(&scope));
    at_input(view,response, &input, log_terms, gap_per_second)
}

fn at_input(
    view:&View,
    response: &Responses<'_>,
    input: &EconomicInput,
    log_terms: u64,
    gap_per_second: &Q,
) -> Result<Population, String> {
    let assessment = response.assessment();
    let issue = assessment.issue();
    if input.cut < issue.manifest.cut || view.cut_u64() != input.cut {
        return Err("release cut differs from issue".into());
    }
    let terminal = std::sync::Arc::new(match terminal_sensitivity(response) {
        Ok(value) => value,
        Err(reason) => json!({"measurement_error":reason}),
    });
    let paths = std::sync::Arc::new(response_paths(response));
    let domain = &issue.manifest.domain;
    let Scopes { units, excluded } = scopes(view, domain, response.actions());
    let mut alternatives = Vec::new();
    for (unit, indices) in units {
        let mut release = compile_component(view, input, domain, response.actions(), response.laws(),
            (&unit, &indices), (log_terms, gap_per_second));
        if let Ok(valuation) = &mut release {
            valuation.policy.evidence.push(json!({"tape":issue.tape,"issue":issue.seq,
                "cut":issue.manifest.cut,"manifest":issue.manifest_sha256,
                "economic_source":valuation.source,"unit":unit,"actions":indices}));
        }
        alternatives.push(Intervention { unit, indices, terminal: terminal.clone(), paths: paths.clone(), release });
    }
    Ok(Population { alternatives, excluded })
}

fn ordinal(i: usize) -> Result<u64, String> {
    u64::try_from(i).map_err(|_| "native policy index overflow".into())
}

fn multiple(q: &Q, grid: &PosQ) -> Result<(), String> {
    opt(least_fills(q, grid), "response off native grid").map(|_| ())
}

/// The fee is an output of the shared, ordered fee fold; it is not supplied by
/// the forecast. Neither round a whole order once nor apply a ticket per fill.
fn fees(
    terms: &ResolvedVenueTerms,
    executions: &[Fill],
    fills: &[FillTerm],
) -> Result<Vec<Q>, String> {
    let Some(first) = executions.first() else {
        return Ok(Vec::new());
    };
    if executions.iter().all(|f| f.role == first.role) {
        let mut charges = role_fees(terms, first.role, fills)?;
        if charges.len() == 1 && fills.len() > 1 {
            charges.resize(fills.len(), Q::zero());
        }
        if charges.len() != fills.len() {
            return Err("fee fold did not cover execution path".into());
        }
        return Ok(charges);
    }
    // Splitting an accumulator by role would create two different rounding
    // accounts. Only independently charged fills can be separated here.
    if !matches!(terms.order_fold, OrderFeeFoldSpec::PerFill)
        || matches!(terms.taker_fee, FeeSchedule::FlatTicket { .. })
        || matches!(terms.maker_fee, Some(FeeSchedule::FlatTicket { .. }))
    {
        return Err("mixed roles need a common order-level fee fold".into());
    }
    executions
        .iter()
        .zip(fills)
        .map(|(f, x)| {
            let mut row = role_fees(terms, f.role, std::slice::from_ref(x))?;
            row.pop().ok_or_else(|| "missing fill charge".to_owned())
        })
        .collect()
}

/// The evaluator verifies the signed application and path, including the
/// rounding expression. All occurrences here are hypothetical, locally interned.
pub(super) fn posting(
    id: u64,
    inputs: Vec<Q>,
    expression: ScalarExpr<usize>,
    amount: Q,
) -> PolicyPosting {
    PolicyPosting {
        term_input_scaling: vec![InputScaling::Fixed; inputs.len()],
        term: PostingTerm {
            id,
            input_count: inputs.len(),
            expression,
        },
        occurrence: Occurrence { id, inputs },
        posting: TermPosting {
            occurrence_id: id,
            term_id: id,
            amount,
        },
    }
}

fn product() -> ScalarExpr<usize> {
    ScalarExpr::Mul {
        a: Box::new(ScalarExpr::Input { name: 0 }),
        b: Box::new(ScalarExpr::Input { name: 1 }),
    }
}

struct Binding<'a> {
    order: &'a super::NativeOrder,
    pool: usize,
    settlement: LegSettlement,
    leg: &'a Leg,
    terms: &'a ResolvedVenueTerms,
    cap: Q,
}

/// Consume only originally owned rights. The two endpoint payoffs recover
/// the exact independent YES and NO amounts including prepaid complements.
/// No projected acquisition or unsettled credit creates a sellable lot.
fn dispose(owned: &ClaimPosition, side: Side, qty: &Q, full: &Q) -> Result<ClaimPosition, String> {
    let one = Q::one();
    let (direction, no) = match side {
        Side::Sell => (one.neg(), Q::zero()),
        Side::Buy => (one.clone(), one.clone()),
    };
    let change = checked(binary_execution_claim(qty, &one, &direction, &no, full))?;
    let after = claim_after(owned, &change);
    if claim_value(&after, &Q::zero()).is_negative() || claim_value(&after, full).is_negative() {
        return Err("disposal exceeds original keeper inventory".into());
    }
    Ok(after)
}

type Inventory = BTreeMap<(usize, usize), ClaimPosition>;

#[cfg(test)]
#[test]
fn exits_do_not_retain_a_claim_or_reuse_a_complement() {
    let full = Q::one();
    let quantity = Q::from_u64(8);
    let yes = checked(funded_binary_claim(Side::Buy, &quantity, &full)).unwrap();
    let no = checked(funded_binary_claim(Side::Sell, &quantity, &full)).unwrap();
    let both = claim_after(&yes, &no);
    assert!(both.quantity.is_zero() && both.cash_entitlement == quantity);
    let remaining = dispose(&both, Side::Sell, &quantity, &full).unwrap();
    assert!(remaining == no);
    assert!(dispose(&remaining, Side::Sell, &full, &full).is_err());
    let done = dispose(&remaining, Side::Buy, &quantity, &full).unwrap();
    assert!(done.quantity.is_zero() && done.cash_entitlement.is_zero());
}

impl Binding<'_> {
    /// A delivered unit enters its own wallet. This cash projection
    /// counts only settled quote postings. The base leg is conserved at
    /// each fill and never marked to the order's price as a cash credit.
    fn deliver(
        &self,
        executions: &[Fill],
        end: u64,
        book: &mut CashBook,
        partition: &exact::funding::SpotPartition,
    ) -> Result<(), String> {
        let mut fills = Vec::with_capacity(executions.len());
        let mut left = self.leg.quantity.clone();
        let mut at = 0;
        for f in executions {
            if f.elapsed_ns < at || f.elapsed_ns > end {
                return Err("delivery report outside physical lifetime".into());
            }
            at = f.elapsed_ns;
            multiple(&f.quantity, &self.terms.least_fill)?;
            left = checked(remaining_commitment(&left, &f.quantity))?;
            let price = match self.leg.side {
                Side::Buy => {
                    checked(remaining_commitment(&self.leg.limit, &f.price))?;
                    f.price.clone()
                }
                Side::Sell => {
                    checked(remaining_commitment(&f.price, &self.leg.limit))?;
                    f.price.neg()
                }
            };
            fills.push(FillTerm {
                qty: f.quantity.clone(), yes_price: f.price.clone(), outlay_price: price,
            });
        }
        let charges = fees(self.terms, executions, &fills)?;
        let mut quote = partition.reserve.quote.clone();
        let mut base = partition.reserve.base.clone();
        let grid = &self.terms.balance_grid;
        for ((fill, charge), execution) in fills.into_iter().zip(charges).zip(executions) {
            let exchange = opt(exact::funding::spot_exchange(
                self.leg.side, &fill.qty, &self.terms.contract_size, &fill.yes_price,
            ), "invalid delivery quantity or price")?;
            let units = if exchange.base.is_negative() {
                let sold = exchange.base.neg();
                base = checked(remaining_commitment(&base, &sold))?;
                sold
            } else {
                exchange.base
            };
            // Separate charge and principal. An unsettled sale cannot fund
            // even its own commission without an explicit netting term.
            for (inputs, expr, amount) in [
                (vec![units, fill.outlay_price], product(), exchange.quote.neg()),
                (vec![charge.clone()], ScalarExpr::Input { name: 0 }, charge),
            ] {
                let draw = Rounding::Up.apply(grid, &amount);
                if draw.is_zero() { continue; }
                let credit = draw.is_negative();
                if !credit {
                    quote = checked(remaining_commitment(&quote, &draw))?;
                }
                let rounded = ScalarExpr::Neg {
                    a: Box::new(ScalarExpr::Round {
                        mode: Rounding::Up, quantum: grid.clone(), a: Box::new(expr),
                    }),
                };
                let item = posting(book.id()?, inputs, rounded, draw.neg());
                let time = if credit { end } else { execution.elapsed_ns };
                book.flows[self.pool].push((time, credit, item));
            }
        }
        Ok(())
    }

    fn append(
        &self,
        executions: &[Fill],
        row: &[Cash],
        end: u64,
        book: &mut CashBook,
        inventory: &mut Inventory,
    ) -> Result<(), String> {
        let claim = match &self.settlement {
            LegSettlement::Claim(column) => *column,
            LegSettlement::Delivery { partition, .. } => {
                return self.deliver(executions, end, book, partition);
            }
        };
        let funding = self.terms.award_funding()?;
        let payout = row.get(claim).ok_or("unbound execution payout")?.adverse(self.leg.side)?;
        let mut remaining = self.leg.quantity.clone();
        let mut at = 0;
        let mut fills = Vec::new();
        for execution in executions {
            if execution.elapsed_ns < at
                || execution.elapsed_ns > end
                || !execution.quantity.is_positive()
            {
                return Err("unbound execution time or size".into());
            }
            at = execution.elapsed_ns;
            multiple(&execution.quantity, &self.terms.least_fill)?;
            remaining = checked(remaining_commitment(&remaining, &execution.quantity))?;
            let outlay = opt(
                funding.outlay(self.leg.side, &execution.price),
                "execution outside native payout range",
            )?;
            let limit = opt(
                funding.outlay(self.leg.side, &self.leg.limit),
                "limit outside native payout range",
            )?;
            checked(remaining_commitment(&limit, &outlay))?;
            fills.push(FillTerm {
                qty: execution.quantity.clone(),
                yes_price: execution.price.clone(),
                outlay_price: outlay,
            });
        }
        if self.leg.reduce_only
            && matches!(self.terms.order_fold, OrderFeeFoldSpec::FeeAccumulator)
        {
            let full = self.terms.binary_unit()?;
            if fills.iter().any(|f| {
                let credit = f.qty.mul(full);
                Rounding::Up.apply(&self.terms.balance_grid, &credit) != credit
            }) {
                return Err("exit accumulator requires an aligned collateral return".into());
            }
        }
        let charges = fees(self.terms, executions, &fills)?;
        let mut reserve = self.cap.clone();
        for ((fill, fee), execution) in fills.into_iter().zip(charges).zip(executions) {
            // The outlay on a disposal is minus the proceeds. Reusing a
            // complementary buy here would postpone cash until resolution.
            let price = if self.leg.reduce_only {
                let owned = inventory
                    .get_mut(&(claim, self.pool))
                    .ok_or("missing disposal inventory")?;
                let full = self.terms.binary_unit()?;
                *owned = dispose(owned, self.leg.side, &fill.qty, full)?;
                fill.outlay_price.sub(full)
            } else {
                fill.outlay_price
            };
            let debit = fill_debit(&fill.qty, &price, &fee, &self.terms.balance_grid);
            reserve = checked(remaining_commitment(&reserve, &debit))?;
            let expr = ScalarExpr::Neg {
                a: Box::new(ScalarExpr::Round {
                    mode: Rounding::Up,
                    quantum: self.terms.balance_grid.clone(),
                    a: Box::new(ScalarExpr::Add {
                        a: Box::new(product()),
                        b: Box::new(ScalarExpr::Input { name: 2 }),
                    }),
                }),
            };
            let item = posting(
                book.id()?,
                vec![fill.qty.clone(), price, fee],
                expr,
                debit.neg(),
            );
            book.flows[self.pool].push((execution.elapsed_ns, debit.is_negative(), item));
            if self.leg.reduce_only {
                continue;
            }
            let claim = checked(funding.position(self.leg.side, &fill.qty))?;
            let unit = match self.leg.side {
                Side::Buy => payout.clone(),
                Side::Sell => checked(remaining_commitment(self.terms.binary_unit()?, payout))?,
            };
            book.credit(self.pool, end, fill.qty, unit, claim_value(&claim, payout))?;
        }
        Ok(())
    }
}

#[path="economic_continuation.rs"]
pub(in crate::economic) mod continuation;

#[path="economic_horizon.rs"]
pub(crate) mod horizon;

struct CashBook {
    next: u64,
    flows: Vec<Vec<(u64, bool, PolicyPosting)>>,
}
impl CashBook {
    fn id(&mut self) -> Result<u64, String> {
        self.next = self.next.checked_add(1).ok_or("occurrence overflow")?;
        Ok(self.next)
    }
    fn credit(&mut self, pool: usize, end: u64, qty: Q, unit: Q, value: Q) -> Result<(), String> {
        let item = posting(self.id()?, vec![qty, unit], product(), value);
        self.flows[pool].push((end, true, item));
        Ok(())
    }
    fn release(
        &mut self,
        initial: &PolicyState,
        floors: &[Q],
        state_id: u64,
    ) -> Result<(PolicyState, Vec<PolicyPoolPath>), String> {
        let mut state = initial.clone();
        state.information_class = state_id;
        let mut paths = Vec::new();
        for ((flow, pool), floor) in self.flows.iter_mut().zip(&mut state.pools).zip(floors) {
            // At tied times an unposted credit cannot cover a debit.
            flow.sort_by_key(|(elapsed, credit, _)| (*elapsed, *credit));
            let postings: Vec<_> = flow.drain(..).map(|(_, _, p)| p).collect();
            let amounts: Vec<_> = postings.iter().map(|p| p.posting.amount.clone()).collect();
            let maintenance = vec![floor.clone(); amounts.len() + 1];
            pool.opening_cash =
                checked(check_cash_path(&pool.opening_cash, &amounts, &maintenance))?;
            paths.push(PolicyPoolPath {
                postings,
                maintenance,
            });
        }
        Ok((state, paths))
    }
}

/// Lift one joint law onto each private allocation. Keep a mixed-radix
/// cursor instead of materializing the Cartesian product of account lists.
/// The first leg changes fastest, preserving the original program ordinals.
fn allocations<'a>(
    action: &Basket,
    input: &'a EconomicInput,
) -> Result<impl Iterator<Item = Vec<&'a super::NativeOrder>>, String> {
    let mut routes = Vec::with_capacity(action.legs.len());
    for leg in &action.legs {
        let orders = input.orders.iter().filter(|o| {
            o.origin == leg.origin
                && scoped_key(o.listing.id()) == leg.listing
                && o.side == leg.side
        }).collect::<Vec<_>>();
        if orders.is_empty() {
            return Err("response has no matching native route".into());
        }
        routes.push(orders);
    }
    let mut digits = vec![0; routes.len()];
    let mut done = false;
    Ok(std::iter::from_fn(move || {
        if done { return None; }
        let allocation = routes.iter().zip(&digits).map(|(r, &i)| r[i]).collect();
        // Empty roster (holding) has exactly one assignment.
        done = true;
        for (i, orders) in digits.iter_mut().zip(&routes) {
            *i += 1;
            if *i < orders.len() {
                done = false;
                break;
            }
            *i = 0;
        }
        Some(allocation)
    }))
}

fn bind<'a>(
    action: &'a Basket,
    pools: &[&NativePool],
    allocation: &[&'a super::NativeOrder],
    held: &Inventory,
    claims: &BTreeMap<view::Key, usize>,
    input: &EconomicInput,
) -> Result<Vec<Binding<'a>>, String> {
    let mut result = Vec::new();
    let mut sides = BTreeMap::new();
    let mut reserved = held.clone();
    for (leg, &order) in action.legs.iter().zip(allocation) {
        let buy = leg.side == Side::Buy;
        if sides
            .insert((&leg.origin, &leg.listing, buy), &leg.limit)
            .is_some()
        {
            return Err("split response order".into());
        }
        if let Some(&other) = sides.get(&(&leg.origin, &leg.listing, !buy)) {
            let (bid, ask) = if buy {
                (&leg.limit, other)
            } else {
                (other, &leg.limit)
            };
            if !ask.sub(bid).is_positive() {
                return Err("crossed response orders".into());
            }
        }
        let pool = pools
            .iter()
            .position(|p| p.id == order.pool_id)
            .ok_or("unknown action pool")?;
        if leg.book_seq.is_some_and(|cut| cut != order.provenance.cut) || leg.condition.is_empty() {
            return Err("response and execution book disagree".into());
        }
        let terms = &order.terms;
        if let super::NativeBinding::Delivery(d) = &order.binding {
            if claims.contains_key(&leg.listing) || (leg.reduce_only && buy) {
                return Err("inconsistent delivery or disposal direction".into());
            }
            let base_pool = input.pools.iter().find(|p| p.origin == order.origin
                && p.account == order.account && p.asset == d.exchange.base)
                .ok_or("missing independently covered delivery wallet")?;
            let spec = super::order_spec(terms, leg.side, &leg.quantity, &leg.limit);
            let partition = super::delivery_partition(terms, &d.exchange, &spec, false)?;
            let loss = opt(exact::funding::spot_loss(&partition.reserve, &Opt::None),
                "missing fee-inclusive cost of inventory disposed")?;
            result.push(Binding {
                order, pool, terms, leg, cap: partition.reserve.quote.clone(),
                settlement: LegSettlement::Delivery { base_pool: base_pool.id, partition: Box::new(partition), loss },
            });
            continue;
        }
        let claim = *claims.get(&leg.listing).ok_or("leg outside forecast")?;
        if leg.reduce_only {
            if !terms.admits_sell {
                return Err("disposal prohibited by source terms".into());
            }
            let owned = reserved
                .get_mut(&(claim, pool))
                .ok_or("disposal requires verified existing holdings")?;
            *owned = dispose(owned, leg.side, &leg.quantity, terms.binary_unit()?)?;
        }
        let cap = order_debit(terms, leg.side, &leg.quantity, &leg.limit)?;
        result.push(Binding {
            order,
            pool,
            settlement: LegSettlement::Claim(claim),
            terms,
            leg,
            cap,
        });
    }
    Ok(result)
}

/// Establish simultaneous gross coverage before quoting the chosen
/// allocation. Report the full funding vector even if more than one
/// pool is short; never invent a transfer from another free balance.
fn funding(
    input: &EconomicInput,
    unit: &view::Key,
    bindings: &[Binding<'_>],
) -> Result<(), Value> {
    let mut debits = Vec::new();
    for b in bindings {
        debits.push(CertPoolEntry { pool_id: b.order.pool_id, amount: b.cap.clone() });
        if let LegSettlement::Delivery { base_pool, partition, .. } = &b.settlement {
            debits.push(CertPoolEntry {
                pool_id: *base_pool, amount: partition.reserve.base.clone(),
            });
        }
    }
    let balances = input.pools
        .iter()
        .filter(|p| &scoped_key(p.asset.id()) == unit || debits.iter().any(|entry| entry.pool_id == p.id))
        .map(|p| CertPoolBalance {
            pool_id: p.id,
            cash: p.cash.min(&p.settlement_cash),
            existing_encumbrance: p.encumbrance.clone(),
        })
        .collect::<Vec<_>>();
    if let Err(reason) = checked(check_pool_funding(&balances, &debits, &[])) {
        let requirements = balances.iter().map(|pool| {
            let demand = exact::conservation::sum_postings(&debits.iter()
                .filter(|entry| entry.pool_id == pool.pool_id)
                .map(|entry| entry.amount.clone()).collect::<Vec<_>>());
            let required = pool.existing_encumbrance.add(&demand);
            json!({"pool":pool.pool_id,"opening":qs(&pool.cash),
                "prior":qs(&pool.existing_encumbrance),"additional":qs(&demand),
                "required":qs(&required),"shortfall":qs(&required.sub(&pool.cash).max(&Q::zero()))})
        }).collect::<Vec<_>>();
        return Err(json!({"reason":reason,"funding":requirements}));
    }
    Ok(())
}

/// A missing terminal count is *not* a zero-fill outcome. Only a complete
/// path (or an affirmative closure of the order after its last execution)
/// allows the payment to be held fixed while varying the recovery clock.
pub(crate) fn final_executions(action: &Basket, path: &crate::settlement::response::Path) -> bool {
    use crate::settlement::response::Transition;
    if action.legs.len() != path.fills.len() {
        return false;
    }
    if path.trajectory.is_none() && path.released {
        return true;
    }
    action
        .legs
        .iter()
        .zip(&path.fills)
        .enumerate()
        .all(|(i, (leg, fills))| {
            let total = exact::conservation::sum_postings(
                &fills.iter().map(|f| f.quantity.clone()).collect::<Vec<_>>(),
            );
            let Some(steps) = &path.trajectory else {
                return total == leg.quantity;
            };
            let mut open = false;
            let mut final_count = None;
            for step in steps.iter().filter(|s| s.leg == i) {
                match step.event {
                    Transition::Submit => open = true,
                    Transition::Rejected => open = false,
                    Transition::FinalCount { ref quantity } => {
                        final_count = Some(quantity);
                    }
                    Transition::Canceled | Transition::Expired => {}
                    Transition::Acknowledged
                    | Transition::CancelRequested
                    | Transition::CancelAcknowledged
                    | Transition::Execution { .. }
                    | Transition::Depth { .. } => {}
                }
            }
            match final_count {
                Some(q) => matches!(intake::forecast::number(q),Ok(v) if v==total),
                None => !open || total == leg.quantity,
            }
        })
}

/// Native balances are not homothetic templates. This finite control values
/// the actual opening cash denominator with existing held claims paid on each
/// path (including hold). It never marks inventory at touch as spendable cash.
#[cfg(test)]
pub(super) fn compile(
    view: &View, input: &EconomicInput, domain: &NativeDomain, actions: &[Basket],
    laws: &[Law], terms: u64, gap: &Q,
) -> Result<Valuation, String> {
    let mut groups = scopes(view, domain, actions);
    if !groups.excluded.is_empty() || groups.units.len() != 1 {
        return Err("expected one complete native component".into());
    }
    let (unit, arms) = groups.units.pop_first().ok_or("missing funded comparison")?;
    compile_component(view,input,domain,actions,laws,(&unit,&arms),(terms,gap))
}

pub(super) fn compile_component(
    view: &View,
    input: &EconomicInput,
    domain: &NativeDomain,
    actions: &[Basket],
    laws: &[Law],
    (asset, indices): (&view::Key, &[usize]),
    (terms, gap): (u64, &Q),
) -> Result<Valuation, String> {
    let unit = asset.clone();
    let pools: Vec<_> = input
        .pools
        .iter()
        .filter(|p| &scoped_key(p.asset.id()) == asset)
        .collect();
    if pools.is_empty() || input.cut != view.cut_u64() || !input.reservation_coverage_complete {
        return Err("missing same-cut native cash or reservation coverage".into());
    }
    let mut floors = Vec::new();
    let mut opening = Vec::new();
    for pool in &pools {
        let free = horizon::opening(pool)?;
        floors.push(checked(remaining_commitment(&pool.settlement_cash, &free))?);
        opening.push(PolicyPool {
            pool_id: pool.id,
            unit_id: 1,
            opening_cash: pool.settlement_cash.clone(),
            numeraire_rate: Q::one(),
        });
    }
    let mut states = vec![PolicyState {
        information_class: 0,
        pools: opening,
    }];
    let mut book = CashBook {
        next: 0,
        flows: vec![Vec::new(); pools.len()],
    };
    let claims: BTreeMap<_, _> = domain
        .claims()
        .enumerate()
        .map(|(i, a)| (scoped_key(a.id()), i))
        .collect();
    let payouts = domain.cash_bounds()?;
    let mut held = Inventory::new();
    let mut review_hold = vec![Q::zero(); pools.len()];
    let mut external_hold = vec![Q::zero(); pools.len()];
    for holding in positions::compile(view, &input.pools) {
        let Some(pool) = pools.iter()
            .position(|p| p.origin == holding.origin && p.account == holding.account)
        else { continue };
        let key = scoped_key(holding.listing.id());
        let unit = holding.asset.as_ref().map(|a| scoped_key(a.id()))
            .or_else(||domain.factors.iter().find(|f| f.claims.contains(&key)).map(|f|f.asset.clone()));
        if unit.as_ref().is_some_and(|u| u != asset) {
            continue;
        }
        let (claim, _) = holding.claim?;
        if claim.quantity.is_zero() && claim.cash_entitlement.is_zero() {
            continue;
        }
        let listing = view.listing(&holding.listing).ok_or("unbound held contract")?;
        let (denomination, full) = super::shadow::public_payout(view, &listing)?;
        if &scoped_key(denomination.id()) != asset {
            return Err("inconsistent holding and settlement denomination".into());
        }
        let a = claim_value(&claim, &Q::zero());
        let b = claim_value(&claim, &full);
        if a.is_negative() || b.is_negative() {
            return Err("held review liability requires a maintenance path".into());
        }
        let maximum = a.max(&b);
        review_hold[pool] = review_hold[pool].add(&maximum);
        let Some(&column) = claims.get(&key) else {
            external_hold[pool] = external_hold[pool].add(&maximum);
            continue;
        };
        if held.insert((column, pool), claim).is_some() {
            return Err("duplicate held lot".into());
        }
    }
    let mut rows = Vec::new();
    let mut evidence = Vec::new();
    let mut mask = Vec::new();
    let mut action_indices = Vec::new();
    let mut open_executions = Vec::new();
    let mut open_programs=Vec::new();
    let mut posting_ns = Vec::new();
    let mut excluded_allocations = Vec::new();
    let mut programs = Vec::new();
    let mut hold = None;
    if laws.is_empty()
        || laws.iter().any(|l| {
            l.probabilities.len() != actions.len()
                || l.probabilities.iter().zip(actions).any(|(p, a)| {
                    p.len() != a.outcomes.len() || !exact::growth_certificate::probability_law(p)
                })
        })
    {
        return Err("incomplete joint action probabilities".into());
    }
    for &i in indices {
        let action = actions.get(i).ok_or("foreign release arm")?;
        let choices = match allocations(action, input) {
            Ok(choices) => choices,
            Err(reason) => {
                excluded_allocations.push(json!({"action":i,"reason":reason}));
                continue;
            }
        };
        for allocation in choices {
            let strategy = compile_strategy(&action.outcomes)?;
            let bindings = match bind(action, &pools, &allocation, &held, &claims, input) {
                Ok(bindings) => bindings,
                Err(reason) => {
                    excluded_allocations.push(json!({"action":i,"native":allocation.iter().map(|o|&o.id).collect::<Vec<_>>(),"reason":reason}));
                    continue;
                }
            };
            if let Err(mut refused) = funding(input, asset, &bindings) {
                refused["action"] = json!(i);
                refused["native"] = json!(allocation.iter().map(|o| &o.id).collect::<Vec<_>>());
                excluded_allocations.push(refused);
                continue;
            }
            // Immediate contra depth is one common physical resource across
            // mirrored routes. Future contingent activations need fresh depth
            // at dispatch; never count a speculative replenishment as present.
            let mut uses = Vec::new();
            for (leg, b) in bindings.iter().enumerate() {
                if let Some(strategy) = &strategy {
                    if !strategy
                        .cursor()
                        .commands()
                        .is_some_and(|((t, _), commands)| {
                            t == 0
                                && commands.iter().any(|(l, c)| {
                                    *l == leg
                                        && matches!(
                                            c,
                                            crate::settlement::response::Transition::Submit
                                        )
                                })
                        })
                    {
                        continue;
                    }
                }
                let mut left = b.leg.quantity.clone();
                for level in &b.order.levels {
                    let improvement = match b.leg.side {
                        Side::Buy => b.leg.limit.sub(&level.price),
                        Side::Sell => level.price.sub(&b.leg.limit),
                    };
                    if improvement.is_negative() || left.is_zero() {
                        break;
                    }
                    let q = left.min(&level.capacity);
                    left = checked(remaining_commitment(&left, &q))?;
                    uses.push(exact::liquidity::RouteUse {
                        route_id: level.route_id,
                        quantity: q,
                    });
                }
            }
            let resources = match super::verify_used_liquidity(input, &uses) {
                Ok(r) => r,
                Err(reason) => {
                    excluded_allocations.push(json!({"action":i,"native":allocation.iter().map(|o|&o.id).collect::<Vec<_>>(),"reason":reason}));
                    continue;
                }
            };
            let mut unresolved = false;
            let from = states.len();
            let mut outcomes = Vec::new();
            let mut times = Vec::new();
            for path in &action.outcomes {
                if path.elapsed_ns == 0 {
                    return Err("nonpositive time endpoint".into());
                }
                if !final_executions(action, path) {
                    if path.released {
                        return Err("release with live unfilled quantity".into());
                    }
                    unresolved = true;
                }
                let payout = payouts
                    .get(path.settlement_row)
                    .ok_or("unbound settlement row")?;
                if path.fills.len() != bindings.len() {
                    return Err("missing execution coordinate".into());
                }
                let mut remaining = held.clone();
                for (leg, fills) in bindings.iter().zip(&path.fills) {
                    leg.append(
                        fills,
                        payout,
                        path.elapsed_ns,
                        &mut book,
                        &mut remaining,
                    )?;
                }
                for ((column, pool), claim) in &remaining {
                    // Existing rights count against a proposed action at
                    // their highest possible value under hold. A proposal
                    // receives only its own guaranteed credit.
                    let high = action.legs.is_empty() != claim.quantity.is_negative();
                    let endpoint = payout[*column].adverse(if high { Side::Sell } else { Side::Buy })?;
                    let value = claim_value(claim, endpoint);
                    if value.is_negative() {
                        return Err("existing liability requires a maintenance path".into());
                    }
                    let expr = ScalarExpr::Add {
                        a: Box::new(product()),
                        b: Box::new(ScalarExpr::Input { name: 2 }),
                    };
                    let item = posting(
                        book.id()?,
                        vec![
                            claim.quantity.clone(),
                            endpoint.clone(),
                            claim.cash_entitlement.clone(),
                        ],
                        expr,
                        value,
                    );
                    book.flows[*pool].push((path.elapsed_ns, true, item));
                }
                let next_state = states.len();
                let clocks = book.flows.iter().map(|flow| {
                    let mut stamps = flow.iter().map(|(t, _, _)| *t).collect::<Vec<_>>();
                    stamps.sort_unstable();
                    stamps
                }).collect();
                times.push(clocks);
                let (state, pool_paths) =
                    book.release(&states[0], &floors, ordinal(next_state)?)?;
                states.push(state);
                let elapsed = Q::from_u64_ratio(
                    Sign::Pos,
                    path.elapsed_ns,
                    PosMag::from_u64(1_000_000_000).expect("ns per second"),
                );
                outcomes.push(PolicyOutcome {
                    next_state,
                    elapsed,
                    pool_paths,
                });
            }
            let program=Program {
                action: i,
                resources,
                strategy,
                instructions: bindings
                    .iter()
                    .map(|b| Instruction {
                        pool_id: b.order.pool_id,
                        native_id: b.order.id.clone(),
                        book_seq: b.leg.book_seq,
                        origin: b.order.origin.clone(),
                        account: b.order.account.clone(),
                        listing: b.leg.listing.clone(),
                        buy: matches!(b.leg.side, Side::Buy),
                        reduce_only: b.leg.reduce_only,
                        limit: b.leg.limit.clone(),
                        quantity: b.leg.quantity.clone(),
                        condition: b.leg.condition.clone(),
                        maximum_debit: b.cap.clone(),
                        settlement: b.settlement.clone(),
                    })
                    .collect(),
            };
            // All observed cash prefixes, including zero-law-mass ones, passed
            // funding above. An open order's future executions have no fixed gain.
            if unresolved {
                states.truncate(from);
                open_programs.push(OpenAllocation {
                    program,
                    paths: outcomes.into_iter().map(|o| o.pool_paths).collect(),
                    posting_ns: times,
                    probabilities: laws.iter().map(|law| law.probabilities[i].clone()).collect(),
                });
                if open_executions.last() != Some(&i) {
                    open_executions.push(i);
                }
                continue;
            }
            if bindings.is_empty() && hold.replace(rows.len()).is_some() {
                return Err("multiple hold baselines".into());
            }
            posting_ns.push(times);
            programs.push(program);
            action_indices.push(i);
            mask.push(
                action
                    .outcomes
                    .iter()
                    .map(|p| !p.released)
                    .collect::<Vec<_>>(),
            );
            rows.push(PolicyAction {
                from_state: 0,
                decision_id: ordinal(rows.len())?,
                outcomes,
            });
            evidence.push(json!({"tag":action.tag,"legs":bindings.iter().map(|b|json!({"pool":pools[b.pool].id,"claim":claims.get(&b.leg.listing),"cap":qs(&b.cap),"condition":b.leg.condition,"book_cut":b.leg.book_seq,"terms":b.terms.term_ids_used})).collect::<Vec<_>>(),
            "outcomes":action.outcomes.iter().map(|p|json!({"row":p.settlement_row,"successor":p.successor,"release_ns":p.released.then_some(p.elapsed_ns),"elapsed_lower_ns":p.elapsed_ns})).collect::<Vec<_>>() }));
        }
    }
    evidence.push(json!({"native_asset":name(pools[0].asset.id()),"cash_pools":pools.iter().map(|p|p.id).collect::<Vec<_>>(),"outside_native_scope":input.pools.len()-pools.len(),
        "outside_grade_hold_credit_upper":external_hold.iter().map(qs).collect::<Vec<_>>(),
        "laws":laws.iter().map(|l|json!([l.id,l.vertex])).collect::<Vec<_>>() }));
    let kernels = laws
        .iter()
        .enumerate()
        .map(|(i, law)| {
            Ok(PolicyLaw {
                law_id: ordinal(i)?,
                probabilities: action_indices
                    .iter()
                    .map(|&a| law.probabilities[a].clone())
                    .collect(),
            })
        })
        .collect::<Result<_, String>>()?;
    let model = PolicyModel {
        coordinates: PolicyCoordinates::NativeBalances,
        states,
        actions: rows,
        laws: kernels,
    };
    if action_indices.is_empty() {
        return Err("no fixed execution cash path".into());
    }
    let solution = solve_recovery(&model, &mask, terms, gap).map_err(|e| e.to_string())?;
    verify_recovery(&model, &mask, &solution, gap).map_err(|e| e.to_string())?;
    let policy = DeclaredPolicy {
        model,
        evidence,
        maximum_gap: gap.clone(),
        log_terms: terms,
        action_ids: action_indices
            .iter()
            .map(|&a| actions[a].tag.clone())
            .collect(),
        initial_state: 0,
    };
    let grades = programs
        .iter()
        .map(|program| {
            actions[program.action]
                .outcomes
                .iter()
                .map(|o| o.settlement_row)
                .collect()
        })
        .collect();
    Ok(Valuation {
        unit,
        survivors: laws.iter().map(|law| law.id).collect(),
        route_scope: input.route_scope.clone(),
        posting_ns,
        review_hold,
        external_hold,
        grades,
        censored: mask,
        policy,
        solution,
        action_indices,
        open_executions,
        open_programs,
        committed: floors,
        last_occurrence: book.next,
        excluded_allocations,
        programs,
        hold: hold.ok_or("missing portfolio hold comparator")?,
        cut: input.cut,
        source: crate::persistence::input_identity_digest(&input.identity)?,
    })
}
