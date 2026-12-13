//! Conditional one-release valuation. A response law supplies a distribution of
//! *ordered fills*, never a dollar return. Reconstruct each action on the private
//! side of the information boundary; do not send balances or routes to the issuer.
//! This forecast is not proof of keeper closure, intervention support or authority.

use std::collections::BTreeMap;

use exact::amount::{Rounding, ScalarExpr};
use exact::certificate::{check_pool_funding, CertPoolBalance, CertPoolEntry};
use exact::conservation::{
    binary_execution_claim, check_cash_path, claim_after, claim_value, funded_binary_claim,
    remaining_commitment, ClaimPosition, Occurrence, PostingTerm, TermPosting,
};
use exact::fees::{FeeSchedule, FillTerm};
use exact::funding::{binary_order_debit, binary_unit_outlay, fill_debit, least_fills, OrderSpec};
use exact::num::{PosMag, PosQ, Sign, Q};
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
    checked, compile_view, name, opt, policy_model_json, positions, qs, role_fees, DeclaredPolicy,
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
}

impl Program {
    pub fn receipt(&self) -> Value {
        json!({"action":self.action,"epochs":self.strategy.as_ref().map(Strategy::receipt),
            "resources":self.resources.iter().map(|(id,q)|json!([id,qs(q)])).collect::<Vec<_>>(),
            "instructions":self.instructions.iter().map(|i|json!({"native":i.native_id,"book_seq":i.book_seq,"pool":i.pool_id,"origin":i.origin,"account":i.account,"listing":i.listing,"buy":i.buy,"reduce_only":i.reduce_only,"limit":qs(&i.limit),"quantity":qs(&i.quantity),"condition":i.condition,"maximum_debit":qs(&i.maximum_debit)})).collect::<Vec<_>>()})
    }
}

/// Each action names a whole basket and each outcome a single release of
/// segregated balances. No proceeds are reused between mutually exclusive paths.
pub struct Valuation {
    pub policy: DeclaredPolicy,
    pub solution: RecoverySolution,
    /// Original action indices. A censor that leaves the final fill count
    /// open is not a known reward with merely an unknown delivery time.
    pub action_indices: Vec<usize>,
    pub open_executions: Vec<usize>,
    open_programs: Vec<Program>,
    pub excluded_allocations: Vec<Value>,
    pub(crate) programs: Vec<Program>,
    pub(crate) hold: usize,
    /// Grade and clock at compilation, independent of any subsequent signal.
    pub(super) grades: Vec<Vec<usize>>,
    /// Per-pool upper credit of holding the opening inventory through an
    /// arbitrary review. A comparison envelope, never a source of cash.
    review_hold: Vec<Q>,
    pub(super) censored: Vec<Vec<bool>>,
    pub(super) cut: u64,
    pub(super) source: [u8; 32],
}

impl Valuation {
    pub(crate) fn allocations(&self)->impl Iterator<Item=&Program>{self.programs.iter().chain(&self.open_programs)}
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
        let input = compile_view(view, &Corpus::from_view(view), &at);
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
            let intent = match (p.buy, p.reduce_only) {
                (true, false) => OrderIntent::BuyLong,
                (false, false) => OrderIntent::BuyShort,
                (true, true) => OrderIntent::SellShort,
                (false, true) => OrderIntent::SellLong,
            };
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
                worst_loss: p.maximum_debit.clone(),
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
            let (asset, full) = super::shadow::public_payout(view, &listing)?;
            Ok((scoped_key(id.id()), (i, asset, full)))
        })
        .collect::<Result<BTreeMap<_, _>, String>>()?;
    let outcomes = domain.payouts()?;
    let mut result = Vec::new();
    for action in actions {
        let mut flows = BTreeMap::<view::Key, Vec<Q>>::new();
        for (j, path) in action.outcomes.iter().enumerate() {
            let row = outcomes
                .get(path.settlement_row)
                .ok_or("missing joint payout row")?;
            if path.fills.len() != action.legs.len() {
                return Err("incomplete execution path".into());
            }
            for (leg, fills) in action.legs.iter().zip(&path.fills) {
                let (column, asset, full) =
                    claims.get(&leg.listing).ok_or("foreign response claim")?;
                let profit = flows
                    .entry(scoped_key(asset.id()))
                    .or_insert_with(|| vec![Q::zero(); action.outcomes.len()]);
                for fill in fills {
                    let claim = checked(funded_binary_claim(leg.side, &fill.quantity, full))?;
                    let outlay = opt(
                        binary_unit_outlay(leg.side, &fill.price, full),
                        "unbounded response fill",
                    )?;
                    profit[j] = profit[j]
                        .add(&claim_value(&claim, &row[*column]))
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
    pub terminal: Value,
    pub paths: Value,
    pub release: Result<Valuation, String>,
}

impl Intervention {
    pub fn receipt(&self) -> Value {
        let rate = match &self.release {
            Ok(valuation) => valuation.receipt(),
            Err(reason) => json!({"refused":reason}),
        };
        json!({"paths":self.paths,"pre_fee_execution_hypothesis":self.terminal,"one_release":rate})
    }
}

pub(super) fn intervention(
    input: &EconomicInput,
    r: &Responses<'_>,
) -> Result<Intervention, String> {
    intervention_at(r.assessment().view(),input,r)
}

pub(crate) fn intervention_at(view:&View,input:&EconomicInput,r:&Responses<'_>)->Result<Intervention,String>{
    let terminal = terminal_sensitivity(r)?;
    let paths = json!({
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
        "laws":r.laws().iter().map(|law|json!({"id":law.id,"vertex":law.vertex,"action_path_probabilities":super::identity::rows(&law.probabilities)})).collect::<Vec<_>>()});
    let gap = proposer::q_ratio_u64(1, 1_000_000_000).map_err(|e| e.to_string())?;
    let release = at_input(view,r, input, 12, &gap);
    Ok(Intervention {
        terminal,
        paths,
        release,
    })
}

/// Only an issued, authenticated assessment can enter this public constructor.
/// A protocol with no response commitment cannot be retrofitted after the fact.
pub fn value(
    response: &Responses<'_>,
    log_terms: u64,
    gap_per_second: &Q,
) -> Result<Valuation, String> {
    let assessment = response.assessment();
    let view = assessment.view();
    let at = view.current_utc().ok_or("no issue clock")?;
    let blobs = assessment.desk().blob_store();
    let corpus = Corpus::from_view_with_loader(view, |id| blobs.get_verified(id))?;
    let input = compile_view(view, &corpus, &at);
    at_input(view,response, &input, log_terms, gap_per_second)
}

fn at_input(
    view:&View,
    response: &Responses<'_>,
    input: &EconomicInput,
    log_terms: u64,
    gap_per_second: &Q,
) -> Result<Valuation, String> {
    let assessment = response.assessment();
    let issue = assessment.issue();
    if input.cut < issue.manifest.cut || view.cut_u64() != input.cut {
        return Err("release cut differs from issue".into());
    }
    if input.pools.is_empty()
        && response
            .actions()
            .iter()
            .flat_map(|b| &b.outcomes)
            .all(|p| !p.released)
    {
        return Err("censored release cannot supply a recovery clock".into());
    }
    let mut result = compile(
        view,
        input,
        &issue.manifest.domain,
        response.actions(),
        response.laws(),
        log_terms,
        gap_per_second,
    )?;
    result.policy.evidence.push(json!({"tape":issue.tape,"issue":issue.seq,"cut":issue.manifest.cut,"manifest":issue.manifest_sha256,
        "economic_source":crate::persistence::input_identity_digest(&input.identity)?}));
    Ok(result)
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
    claim: usize,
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
    fn append(
        &self,
        executions: &[Fill],
        payout: &Q,
        end: u64,
        book: &mut CashBook,
        inventory: &mut Inventory,
    ) -> Result<(), String> {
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
                binary_unit_outlay(self.leg.side, &execution.price, &self.terms.full_payout),
                "execution outside native payout range",
            )?;
            let limit = opt(
                binary_unit_outlay(self.leg.side, &self.leg.limit, &self.terms.full_payout),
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
            && fills.iter().any(|f| {
                let credit = f.qty.mul(&self.terms.full_payout);
                Rounding::Up.apply(&self.terms.balance_grid, &credit) != credit
            })
        {
            return Err("exit accumulator requires an aligned collateral return".into());
        }
        let charges = fees(self.terms, executions, &fills)?;
        let mut reserve = self.cap.clone();
        for ((fill, fee), execution) in fills.into_iter().zip(charges).zip(executions) {
            // The outlay on a disposal is minus the proceeds. Reusing a
            // complementary buy here would postpone cash until resolution.
            let price = if self.leg.reduce_only {
                let owned = inventory
                    .get_mut(&(self.claim, self.pool))
                    .ok_or("missing disposal inventory")?;
                *owned = dispose(owned, self.leg.side, &fill.qty, &self.terms.full_payout)?;
                fill.outlay_price.sub(&self.terms.full_payout)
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
            let claim = checked(funded_binary_claim(
                self.leg.side,
                &fill.qty,
                &self.terms.full_payout,
            ))?;
            let unit = match self.leg.side {
                Side::Buy => payout.clone(),
                Side::Sell => checked(remaining_commitment(&self.terms.full_payout, payout))?,
            };
            book.credit(self.pool, end, fill.qty, unit, claim_value(&claim, payout))?;
        }
        Ok(())
    }
}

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

/// Lift the public whole-action law onto each distinct private allocation.
/// No copy of a leg may choose its own probability vertex. This iterates
/// assignment alternatives, not the exponentially many partial-fill subsets.
fn allocations<'a>(
    action: &Basket,
    input: &'a EconomicInput,
) -> Result<Vec<Vec<&'a super::NativeOrder>>, String> {
    let mut assignments = vec![Vec::new()];
    for leg in &action.legs {
        let mut next = Vec::new();
        for order in input.orders.iter().filter(|o| {
            o.origin == leg.origin
                && scoped_key(o.listing.id()) == leg.listing
                && o.side == leg.side
        }) {
            for prefix in &assignments {
                let mut row = prefix.clone();
                row.push(order);
                next.push(row);
            }
        }
        if next.is_empty() {
            return Err("response has no matching native route".into());
        }
        assignments = next;
    }
    Ok(assignments)
}

fn bind<'a>(
    action: &'a Basket,
    pools: &[&NativePool],
    allocation: &[&'a super::NativeOrder],
    held: &Inventory,
    claims: &BTreeMap<view::Key, usize>,
) -> Result<Vec<Binding<'a>>, String> {
    let mut result = Vec::new();
    let mut sides = BTreeMap::new();
    let mut debits = Vec::new();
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
        let claim = *claims.get(&leg.listing).ok_or("leg outside forecast")?;
        let pool = pools
            .iter()
            .position(|p| p.id == order.pool_id)
            .ok_or("unknown action pool")?;
        if leg.book_seq.is_some_and(|cut| cut != order.provenance.cut) || leg.condition.is_empty() {
            return Err("response and execution book disagree".into());
        }
        let terms = &order.terms;
        if leg.reduce_only {
            if !terms.admits_sell {
                return Err("disposal prohibited by source terms".into());
            }
            let owned = reserved
                .get_mut(&(claim, pool))
                .ok_or("disposal requires verified existing holdings")?;
            *owned = dispose(owned, leg.side, &leg.quantity, &terms.full_payout)?;
        }
        multiple(&leg.limit, &terms.price_tick)?;
        let spec = OrderSpec {
            side: leg.side,
            quantity: leg.quantity.clone(),
            limit: leg.limit.clone(),
            least_fill: terms.least_fill.clone(),
            price_tick: terms.price_tick.clone(),
        };
        let mut schedules = vec![terms.taker_fee.clone()];
        if let Some(maker) = &terms.maker_fee {
            schedules.push(maker.clone());
        }
        let cap = opt(
            binary_order_debit(&spec, &terms.full_payout, &schedules, &terms.balance_grid),
            "no native partition bound",
        )?;
        debits.push(CertPoolEntry {
            pool_id: order.pool_id,
            amount: cap.clone(),
        });
        result.push(Binding {
            order,
            pool,
            claim,
            terms,
            leg,
            cap,
        });
    }
    let balances: Vec<_> = pools
        .iter()
        .map(|p| CertPoolBalance {
            pool_id: p.id,
            cash: p.cash.clone(),
            existing_encumbrance: p.encumbrance.clone(),
        })
        .collect();
    checked(check_pool_funding(&balances, &debits, &[]))?;
    Ok(result)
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
pub(super) fn compile(
    view: &View,
    input: &EconomicInput,
    domain: &NativeDomain,
    actions: &[Basket],
    laws: &[Law],
    terms: u64,
    gap: &Q,
) -> Result<Valuation, String> {
    let asset = &domain.factors.first().ok_or("empty release domain")?.asset;
    if domain.factors.iter().any(|f| &f.asset != asset) {
        return Err("joint release requires native conversion paths".into());
    }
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
        let free = checked(remaining_commitment(&pool.cash, &pool.encumbrance))?;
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
    let payouts = domain.payouts()?;
    let mut held = Inventory::new();
    for holding in positions::compile(view) {
        let unit = holding.asset.ok_or("unresolved holding denomination")?;
        if &scoped_key(unit.id()) != asset {
            continue;
        }
        let (claim, _) = holding.claim?;
        if claim.quantity.is_zero() && claim.cash_entitlement.is_zero() {
            continue;
        }
        let column = *claims
            .get(&scoped_key(holding.listing.id()))
            .ok_or("held claim outside joint response support")?;
        let pool = pools
            .iter()
            .position(|p| p.origin == holding.origin && p.account == holding.account)
            .ok_or("held claim without a pool")?;
        if held.insert((column, pool), claim).is_some() {
            return Err("duplicate held lot".into());
        }
    }
    let mut review_hold = vec![Q::zero(); pools.len()];
    if !held.is_empty() {
        let ids = domain.claims().collect::<Vec<_>>();
        for (&(column,pool), claim) in &held {
            let listing = view.listing(&ids[column]).ok_or("unbound held contract")?;
            let (_, full) = super::shadow::public_payout(view, &listing)?;
            let a = claim_value(claim, &Q::zero());
            let b = claim_value(claim, &full);
            if a.is_negative() || b.is_negative() {
                return Err("held review liability requires a maintenance path".into());
            }
            review_hold[pool] = review_hold[pool].add(&a.max(&b));
        }
    }
    let mut rows = Vec::new();
    let mut evidence = Vec::new();
    let mut mask = Vec::new();
    let mut action_indices = Vec::new();
    let mut open_executions = Vec::new();
    let mut open_programs=Vec::new();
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
    for (i, action) in actions.iter().enumerate() {
        let choices = match allocations(action, input) {
            Ok(choices) => choices,
            Err(reason) => {
                excluded_allocations.push(json!({"action":i,"reason":reason}));
                continue;
            }
        };
        for allocation in choices {
            let strategy = compile_strategy(&action.outcomes)?;
            let bindings = match bind(action, &pools, &allocation, &held, &claims) {
                Ok(bindings) => bindings,
                Err(reason) => {
                    excluded_allocations.push(json!({"action":i,"native":allocation.iter().map(|o|&o.id).collect::<Vec<_>>(),"reason":reason}));
                    continue;
                }
            };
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
                        &payout[leg.claim],
                        path.elapsed_ns,
                        &mut book,
                        &mut remaining,
                    )?;
                }
                for ((column, pool), claim) in &remaining {
                    let value = claim_value(claim, &payout[*column]);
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
                            payout[*column].clone(),
                            claim.cash_entitlement.clone(),
                        ],
                        expr,
                        value,
                    );
                    book.flows[*pool].push((path.elapsed_ns, true, item));
                }
                let next_state = states.len();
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
                    })
                    .collect(),
            };
            // All observed cash prefixes, including zero-law-mass ones, passed
            // funding above. An open order's future executions have no fixed gain.
            if unresolved {
                states.truncate(from);
                open_programs.push(program);
                if open_executions.last() != Some(&i) {
                    open_executions.push(i);
                }
                continue;
            }
            if bindings.is_empty() && hold.replace(rows.len()).is_some() {
                return Err("multiple hold baselines".into());
            }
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
            evidence.push(json!({"tag":action.tag,"legs":bindings.iter().map(|b|json!({"pool":pools[b.pool].id,"claim":b.claim,"cap":qs(&b.cap),"condition":b.leg.condition,"book_cut":b.leg.book_seq,"terms":b.terms.term_ids_used})).collect::<Vec<_>>(),
            "outcomes":action.outcomes.iter().map(|p|json!({"row":p.settlement_row,"successor":p.successor,"release_ns":p.released.then_some(p.elapsed_ns),"elapsed_lower_ns":p.elapsed_ns})).collect::<Vec<_>>() }));
        }
    }
    evidence.push(json!({"native_asset":name(pools[0].asset.id()),"cash_pools":pools.iter().map(|p|p.id).collect::<Vec<_>>(),"outside_native_scope":input.pools.len()-pools.len(),"laws":laws.iter().map(|l|json!([l.id,l.vertex])).collect::<Vec<_>>() }));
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
        review_hold,
        grades,
        censored: mask,
        policy,
        solution,
        action_indices,
        open_executions,
        open_programs,
        excluded_allocations,
        programs,
        hold: hold.ok_or("missing portfolio hold comparator")?,
        cut: input.cut,
        source: crate::persistence::input_identity_digest(&input.identity)?,
    })
}
