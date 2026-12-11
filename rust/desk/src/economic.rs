//! Current-cut native economic compiler and joint, independently checked decision.
//!
//! Book quantities are optimization coordinates, never independent scope tickets. Native
//! fee/reserve coordinates retain order-level rounding and non-convex charges in the executable
//! lower witness. Their continuous relaxation gives an upper bound without pretending fractional
//! tickets are executable. Independent hard-support factors are eliminated by exact inequalities,
//! so binary claims do not require a Cartesian enumeration of the entire desk's worlds.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use exact::certificate::{
    CertPoolBalance, CertPoolEntry, Verdict, check_partial_fill_exposure, check_pool_funding,
};
use exact::fees::{
    FeeSchedule, FillTerm, eval_accumulator_order_fees, eval_cumulative_cap_order_fees,
    eval_rebate, fill_fee,
};
use exact::funding::{OrderSpec, binary_order_debit};
use exact::growth_certificate::ProjectedCredalDomain;
use exact::instant::UtcInstant;
use exact::liquidity::{ResourceCapacity, RouteCapacity, RouteUse};
use exact::name::{Agreement, Asset};
use exact::num::{Int, PosQ, Q};
use exact::opt::Opt;
use exact::policy_binding::{
    PolicyPlanBinding, check_policy_bindings, check_policy_plan_funding,
    check_policy_plan_liquidity,
};
use exact::policy_certificate::PolicyModel;
use exact::schema::{ParamValue, Side};
use exact::sparse::{
    SparseCoefficient, SparseGrowthProblem, SparseMatrix, check_sparse_primal, sparse_matrix_vector,
};
use proposer::growth::{CertifiedPolicySolution, solve_certified_policy};
use proposer::portfolio::CertifiedPortfolio;
use proposer::qmath::{q_lt, q_to_ratio_string, verdict_to_result};
use proposer::sparse_portfolio::{certify_static_portfolio, solve_static_portfolio};
use reading::corpus::Corpus;
use serde_json::{Value, json};
use view::{Listing, OrderFeeFoldSpec, ResolvedVenueTerms, View, scoped_key};

use crate::policy_entropy::{PolicyEntropyContext, PolicyEntropyReceipt};

#[path = "economic_continuation.rs"]
mod continuation;
#[path = "economic_identity.rs"]
mod identity;
#[path = "economic_law.rs"]
mod law;
#[path = "economic_maps.rs"]
mod maps;
#[path = "economic_native.rs"]
mod operator;
#[path = "economic_policy.rs"]
mod source_policy;

type NameKey = (Vec<u8>, Vec<u8>);

struct EconomicProfile(Option<std::time::Instant>);
impl EconomicProfile {
    fn new() -> Self {
        Self(std::env::var_os("SEMARB_ECONOMIC_PROFILE").map(|_| std::time::Instant::now()))
    }
    fn mark(&self, stage: &str) {
        if let Some(start) = self.0 {
            let memory = match std::fs::read_to_string("/proc/self/status") {
                Ok(status) => status
                    .lines()
                    .filter(|line| {
                        line.split_whitespace()
                            .next()
                            .is_some_and(|key| key == "VmRSS:" || key == "VmHWM:")
                    })
                    .collect::<Vec<_>>()
                    .join(" "),
                Err(error) => format!("memory_unavailable={error}"),
            };
            eprintln!(
                "economic stage={stage} elapsed_ms={} {memory}",
                start.elapsed().as_millis()
            );
        }
    }
}

fn name(name: &exact::name::Scoped) -> Value {
    // Native identifiers are normally UTF-8. Retain arbitrary bytes losslessly when they
    // are not; expanding every ordinary source URL into a JSON value per byte duplicates
    // the source universe in memory without adding any evidence.
    let bytes = |value: &[u8]| match std::str::from_utf8(value) {
        Ok(text) => Value::String(text.to_owned()),
        Err(_) => json!(value),
    };
    json!({"registry": bytes(name.registry()), "code": bytes(name.code())})
}

fn qs(q: &Q) -> String {
    q_to_ratio_string(q)
}

fn verdict_json(verdict: &Verdict<Q>) -> Value {
    match verdict {
        Verdict::Established { checked } => json!({"kind":"established","value":qs(checked)}),
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => json!({
            "kind":"refuted","witness":proposer::qmath::witness_kind_name(*kind),
            "location":proposer::qmath::witness_loc_string(*loc),"violation":qs(violation),
        }),
        Verdict::Rejected { reason } => json!({
            "kind":"rejected","reason":proposer::qmath::reject_reason_name(*reason),
        }),
    }
}
fn rounding_name(value: exact::amount::Rounding) -> &'static str {
    match value {
        exact::amount::Rounding::Down => "down",
        exact::amount::Rounding::Up => "up",
        exact::amount::Rounding::HalfUp => "half_up",
        exact::amount::Rounding::HalfEven => "half_even",
    }
}
fn fee_identity(schedule: &FeeSchedule) -> Value {
    match schedule {
        FeeSchedule::Zero => json!({"kind":"zero"}),
        FeeSchedule::FlatTicket { fee } => json!({"kind":"flat_ticket","fee":qs(fee)}),
        FeeSchedule::PerContract {
            rate,
            rounding,
            quantum,
        } => {
            json!({"kind":"per_contract","rate":qs(rate),"rounding":rounding_name(*rounding),"quantum":qs(&quantum.to_q())})
        }
        FeeSchedule::Notional {
            rate,
            rounding,
            quantum,
        } => {
            json!({"kind":"notional","rate":qs(rate),"rounding":rounding_name(*rounding),"quantum":qs(&quantum.to_q())})
        }
        FeeSchedule::Quadratic {
            rate,
            rounding,
            quantum,
        } => {
            json!({"kind":"quadratic","rate":qs(rate),"rounding":rounding_name(*rounding),"quantum":qs(&quantum.to_q())})
        }
        FeeSchedule::QuadraticCumulative {
            rate,
            rounding,
            quantum,
            rebate_rate,
        } => {
            json!({"kind":"quadratic_cumulative","rate":qs(rate),"rounding":rounding_name(*rounding),"quantum":qs(&quantum.to_q()),"rebate_rate":qs(rebate_rate)})
        }
        FeeSchedule::QuadraticAccumulator {
            rate,
            trade_quantum,
            balance_precision,
        } => {
            json!({"kind":"quadratic_accumulator","rate":qs(rate),"trade_quantum":qs(&trade_quantum.to_q()),"balance_precision":qs(&balance_precision.to_q())})
        }
        FeeSchedule::MinTicketPerContract {
            rate,
            min_fee,
            rounding,
            quantum,
        }
        | FeeSchedule::MinTicketNotional {
            rate,
            min_fee,
            rounding,
            quantum,
        } => {
            let kind = if matches!(schedule, FeeSchedule::MinTicketPerContract { .. }) {
                "min_ticket_per_contract"
            } else {
                "min_ticket_notional"
            };
            json!({"kind":kind,"rate":qs(rate),"minimum":qs(min_fee),"rounding":rounding_name(*rounding),"quantum":qs(&quantum.to_q())})
        }
        FeeSchedule::TieredNotional {
            tiers,
            rounding,
            quantum,
        } => {
            json!({"kind":"tiered_notional","rounding":rounding_name(*rounding),"quantum":qs(&quantum.to_q()),"tiers":tiers.iter().map(|t|json!({"rate":qs(&t.rate),"upper":match &t.upper_notional{Opt::Some{value}=>Some(qs(value)),Opt::None=>None}})).collect::<Vec<_>>()})
        }
        FeeSchedule::CarryFinancing {
            rate_per_period,
            periods,
            rounding,
            quantum,
        } => {
            json!({"kind":"carry_financing","rate":qs(rate_per_period),"periods":qs(periods),"rounding":rounding_name(*rounding),"quantum":qs(&quantum.to_q())})
        }
    }
}
fn terms_identity(terms: &ResolvedVenueTerms) -> Value {
    json!({"origin":terms.origin,"is_binary":terms.is_binary,"short_unbounded":terms.short_unbounded,"admits_sell":terms.admits_sell,
        "full_payout":qs(&terms.full_payout),"contract_size":qs(&terms.contract_size),"least_fill":qs(&terms.least_fill.to_q()),"price_tick":qs(&terms.price_tick.to_q()),"balance_grid":qs(&terms.balance_grid.to_q()),
        "taker_fee":fee_identity(&terms.taker_fee),"maker_fee":terms.maker_fee.as_ref().map(fee_identity),"taker_rate":qs(&terms.taker_rate),"maker_rate":terms.maker_rate.as_ref().map(qs),
        "taker_trade_rounding":terms.taker_trade_rounding.as_ref().map(|(r,q)|json!([rounding_name(*r),qs(&q.to_q())])),
        "maker_trade_rounding":terms.maker_trade_rounding.as_ref().map(|(r,q)|json!([rounding_name(*r),qs(&q.to_q())])),
        "order_fold":match &terms.order_fold{OrderFeeFoldSpec::PerFill=>json!({"kind":"per_fill"}),OrderFeeFoldSpec::FeeAccumulator=>json!({"kind":"fee_accumulator"}),OrderFeeFoldSpec::CumulativeCap{rounding,quantum,empirical_buy_per_price_level}=>json!({"kind":"cumulative_cap","rounding":rounding_name(*rounding),"quantum":qs(&quantum.to_q()),"empirical_buy_per_price_level":empirical_buy_per_price_level})},
        "rebate":terms.taker_rebate.as_ref().map(|r|json!({"rate":qs(&r.rate),"quantum":qs(&r.quantum.to_q()),"rounding":rounding_name(r.rounding),"timing":format!("{:?}",r.timing)})),"term_ids":terms.term_ids_used,
        "parameter_sources":terms.parameter_sources.iter().map(|source| json!({"source":name(source.source.id()),"digest":source.digest.bytes()})).collect::<Vec<_>>()})
}

fn scalar_expression_json(expression: &exact::amount::ScalarExpr<usize>) -> Value {
    use exact::amount::ScalarExpr;
    match expression {
        ScalarExpr::Const { value } => json!({"constant":qs(value)}),
        ScalarExpr::Input { name } => json!({"input":name}),
        ScalarExpr::Neg { a } => json!({"negate":scalar_expression_json(a)}),
        ScalarExpr::Add { a, b } => {
            json!({"operation":"add","a":scalar_expression_json(a),"b":scalar_expression_json(b)})
        }
        ScalarExpr::Mul { a, b } => {
            json!({"operation":"multiply","a":scalar_expression_json(a),"b":scalar_expression_json(b)})
        }
        ScalarExpr::Least { a, b } => {
            json!({"operation":"least","a":scalar_expression_json(a),"b":scalar_expression_json(b)})
        }
        ScalarExpr::Greatest { a, b } => {
            json!({"operation":"greatest","a":scalar_expression_json(a),"b":scalar_expression_json(b)})
        }
        ScalarExpr::DivOr { a, b, otherwise } => {
            json!({"operation":"divide_or","a":scalar_expression_json(a),"b":scalar_expression_json(b),"otherwise":scalar_expression_json(otherwise)})
        }
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            json!({"operation":"if_less_or_equal","a":scalar_expression_json(a),"b":scalar_expression_json(b),"when_le":scalar_expression_json(when_le),"otherwise":scalar_expression_json(otherwise)})
        }
        ScalarExpr::Round { mode, quantum, a } => {
            json!({"operation":"round","mode":rounding_name(*mode),"quantum":qs(&quantum.to_q()),"a":scalar_expression_json(a)})
        }
    }
}

fn cash_path_json(path: &exact::policy_certificate::PolicyPoolPath) -> Value {
    json!({"maintenance":path.maintenance.iter().map(qs).collect::<Vec<_>>(),
        "postings":path.postings.iter().map(|p|json!({
            "occurrence":{"id":p.occurrence.id,"inputs":p.occurrence.inputs.iter().map(qs).collect::<Vec<_>>()},
            "term":{"id":p.term.id,"input_count":p.term.input_count,"expression":scalar_expression_json(&p.term.expression)},
            "posting":{"occurrence_id":p.posting.occurrence_id,"term_id":p.posting.term_id,"amount":qs(&p.posting.amount)},
            "term_input_scaling":p.term_input_scaling.iter().map(|s|match s{exact::policy_certificate::InputScaling::Fixed=>"fixed",exact::policy_certificate::InputScaling::Capital=>"capital"}).collect::<Vec<_>>()
        })).collect::<Vec<_>>()})
}

fn policy_model_json(policy: &DeclaredPolicy) -> Value {
    json!({"coordinates":match policy.model.coordinates{exact::policy_certificate::PolicyCoordinates::CapitalNormalized=>"capital_normalized",exact::policy_certificate::PolicyCoordinates::NativeBalances=>"native_balances"},
        "states":policy.model.states.iter().map(|s|json!({"information_class":s.information_class,
            "pools":s.pools.iter().map(|p|json!({"pool_id":p.pool_id,"unit_id":p.unit_id,"opening_cash":qs(&p.opening_cash),"numeraire_rate":qs(&p.numeraire_rate)})).collect::<Vec<_>>() })).collect::<Vec<_>>(),
        "actions":policy.model.actions.iter().map(|a|json!({"from_state":a.from_state,"decision_id":a.decision_id,
            "outcomes":a.outcomes.iter().map(|o|json!({"next_state":o.next_state,"clock":{"earliest":qs(&o.clock.earliest),"latest":match &o.clock.latest {Opt::Some {value}=>Some(qs(value)),Opt::None=>None}},"pool_paths":o.pool_paths.iter().map(cash_path_json).collect::<Vec<_>>() })).collect::<Vec<_>>() })).collect::<Vec<_>>(),
        "laws":policy.model.laws.iter().map(|l|json!({"law_id":l.law_id,"constraints":identity::matrix(&l.domain.constraints),"rhs":identity::vector(&l.domain.rhs),"probability_projection":identity::matrix(&l.domain.probability),"occupation_projection":identity::matrix(&l.domain.occupation) })).collect::<Vec<_>>(),
        "plans":policy.plans.iter().map(|plan|json!({
            "action":plan.binding.action,
            "acts":plan.acts.iter().map(|act|json!({"act_id":act.act_id,"native_id":act.native_id,"quantity":qs(&act.quantity)})).collect::<Vec<_>>(),
            "legs":plan.binding.legs.iter().map(|leg|json!({
                "act_id":leg.act_id,
                "route_uses":leg.route_uses.iter().map(|r|json!({"route_id":r.route_id,"quantity":qs(&r.quantity)})).collect::<Vec<_>>(),
                "pool_debits":leg.pool_debits.iter().map(|p|json!({"pool_id":p.pool_id,"amount":qs(&p.amount)})).collect::<Vec<_>>(),
                "outcome_postings":leg.outcome_postings.iter().map(|row|row.iter().map(|p|json!({"pool_id":p.pool_id,"occurrence_id":p.occurrence_id,"term_id":p.term_id})).collect::<Vec<_>>()).collect::<Vec<_>>()
            })).collect::<Vec<_>>()
        })).collect::<Vec<_>>(),
        "initial_state":policy.initial_state,"log_terms":policy.log_terms,
        "maximum_gap":qs(&policy.maximum_gap),"evidence":policy.evidence})
}

fn conservation_obligation_json(
    origin: &str,
    account: &str,
    obligation: &view::ConservationObligation,
) -> Value {
    use view::{ConservationRequirement as Required, ConservationSubject as Subject};
    let subject = match &obligation.subject {
        Subject::Account => json!({"coordinate":"account"}),
        Subject::Cash(asset) => json!({"coordinate":"cash","asset":name(asset.id())}),
        Subject::Position(listing) => json!({"coordinate":"position","listing":name(listing.id())}),
    };
    let required = match &obligation.required {
        Required::KeeperAttestation => json!({"kind":"keeper_attestation"}),
        Required::HistoryScopeDeclaration => json!({"kind":"history_scope_declaration"}),
        Required::InceptionCoverage {
            attestation_cut,
            required_streams,
        } => {
            json!({"kind":"inception_coverage","attestation_cut":attestation_cut,"required_streams":required_streams})
        }
        Required::CompletePositionInventory => json!({"kind":"complete_position_inventory"}),
        Required::RecordedOccurrence { posting_id } => {
            json!({"kind":"recorded_occurrence","posting_id":posting_id})
        }
        Required::OccurrenceEffectiveTime { posting_id } => {
            json!({"kind":"occurrence_effective_time","posting_id":posting_id})
        }
        Required::RetainedOccurrenceSource { posting_id } => {
            json!({"kind":"retained_occurrence_source","posting_id":posting_id})
        }
        Required::ApplicablePostingTerm {
            posting_id,
            posting_kind,
        } => {
            json!({"kind":"applicable_posting_term","posting_id":posting_id,"posting_kind":posting_kind})
        }
        Required::RetainedDocument { source } => {
            json!({"kind":"retained_document","source":name(source.source.id()),"digest":source.digest.bytes()})
        }
        Required::ConflictingRecords { details } => {
            json!({"kind":"conflicting_records","details":details})
        }
    };
    json!({"origin":origin,"account":account,"subject":subject,"required":required})
}
fn on_grid(quantity: &Q, grid: &PosQ) -> Q {
    match quantity.over(exact::num::Sign::Pos, grid).floored().floor {
        Int::Of {
            sign: exact::num::Sign::Pos,
            mag,
        } => PosQ::whole(mag).times(grid).to_q(),
        Int::Zero
        | Int::Of {
            sign: exact::num::Sign::Neg,
            ..
        } => Q::zero(),
    }
}
fn sum(values: impl IntoIterator<Item = Q>) -> Q {
    values.into_iter().fold(Q::zero(), |a, b| a.add(&b))
}
fn opt<T>(value: Opt<T>, why: &str) -> Result<T, String> {
    match value {
        Opt::Some { value } => Ok(value),
        Opt::None => Err(why.to_owned()),
    }
}
fn checked<T>(value: Verdict<T>) -> Result<T, String> {
    verdict_to_result(value).map_err(|e| e.to_string())
}
fn integer(value: &Int) -> String {
    match value {
        Int::Zero => "0".to_owned(),
        Int::Of { sign, mag } => qs(&Q::Of {
            sign: *sign,
            size: PosQ::whole(mag.clone()),
        }),
    }
}
fn mag_string(value: &exact::num::Mag) -> String {
    match exact::num::PosMag::from_mag(value.clone()) {
        Some(value) => qs(&PosQ::whole(value).to_q()),
        None => "0".to_owned(),
    }
}
fn side_string(side: Side) -> &'static str {
    if matches!(side, Side::Buy) {
        "buy"
    } else {
        "sell"
    }
}
fn book_observation_json(source: &view::liquidity::BookObservation) -> Value {
    json!({"origin":source.origin,"listing":name(source.listing.id()),"stream_id":source.stream_id,"epoch":source.epoch,"cut":source.cut,"sequence":source.sequence})
}

#[derive(Clone, PartialEq, Eq)]
pub struct EvidenceObligation {
    pub subject: String,
    pub required: String,
    pub acquisition: Value,
}

#[derive(Clone)]
pub struct NativePool {
    pub id: u64,
    pub origin: String,
    pub account: String,
    pub asset: Asset,
    pub cash: Q,
    pub settlement_cash: Q,
    pub encumbrance: Q,
    /// Normalization of the static terminal-cash objective, observed independently of prices.
    /// This is current keeper total cash, not an inferred net liquidation value.
    pub reference_cash: Q,
    pub conservation_established: bool,
    pub capital_identity: Option<Arc<view::CapitalAccountIdentity>>,
    pub evidence: Value,
}

#[derive(Clone, PartialEq, Eq)]
pub struct BookProvenance {
    pub origin: String,
    pub stream_id: u64,
    pub epoch: u64,
    pub cut: u64,
    pub sequence: Option<u64>,
    pub listing: Agreement,
    pub rule_sources: Vec<Value>,
}

impl BookProvenance {
    pub fn to_json(&self) -> Value {
        json!({"origin":self.origin,"stream_id":self.stream_id,"epoch":self.epoch,
            "cut":self.cut,"sequence":self.sequence,"listing":name(self.listing.id()),
            "rule_sources":self.rule_sources})
    }
}

#[derive(Clone)]
pub struct NativeLevel {
    pub route_id: u64,
    pub price: Q,
    pub capacity: Q,
}

/// The temporal query actually used to resolve an order's native parameters. A reported
/// current rate is meaningful at its original observation, not at a later encoding time.
#[derive(Clone, PartialEq, Eq)]
pub enum NativeTermQuery {
    Effective(UtcInstant),
    Observed { at: UtcInstant, cut: u64 },
}

impl NativeTermQuery {
    fn from_query(query: view::terms::TermParameterQuery<'_>) -> Self {
        match query {
            view::terms::TermParameterQuery::Effective(at) => Self::Effective(at.clone()),
            view::terms::TermParameterQuery::Observed { at, cut } => Self::Observed {
                at: at.clone(),
                cut,
            },
        }
    }

    pub(crate) fn query(&self) -> view::terms::TermParameterQuery<'_> {
        match self {
            Self::Effective(at) => view::terms::TermParameterQuery::Effective(at),
            Self::Observed { at, cut } => {
                view::terms::TermParameterQuery::Observed { at, cut: *cut }
            }
        }
    }

    fn identity(&self) -> Value {
        match self {
            Self::Effective(at) => json!({"effective_utc_ns":integer(at.ticks_ns())}),
            Self::Observed { at, cut } => {
                json!({"observed_utc_ns":integer(at.ticks_ns()),"original_cut":cut})
            }
        }
    }
}

#[derive(Clone)]
pub struct NativeOrder {
    pub id: String,
    /// Open vocabulary: the same portfolio mechanism consumes declared actions of any kind.
    pub kind: String,
    pub origin: String,
    pub account: String,
    pub listing: Agreement,
    pub side: Side,
    /// Original protocol fields distinguish controls with the same YES-price direction.
    pub context: Vec<(String, String)>,
    pub pool_id: u64,
    pub terms: ResolvedVenueTerms,
    pub term_query: NativeTermQuery,
    pub levels: Vec<NativeLevel>,
    pub provenance: BookProvenance,
}

#[derive(Clone)]
pub struct PayoffFactor {
    pub id: String,
    pub asset: Asset,
    pub claims: Vec<Agreement>,
    pub outcomes: Vec<Vec<Q>>,
    pub holdings: Vec<Q>,
    /// Native settlement cash of the existing positions, evaluated through sourced laws.
    pub existing_cash_by_outcome: Result<Vec<Q>, String>,
    pub authority: Vec<Value>,
}

#[derive(Clone)]
struct NativeClaim {
    origin: String,
    listing: Agreement,
    payout_bounds: Opt<exact::policy_interval::ScalarInterval>,
    observed_payout: Option<Q>,
    price_bounds: Opt<exact::policy_interval::ScalarInterval>,
    asset: Asset,
    full_payout: Q,
    authority: Value,
}

/// A source-bound closed action path. Fixed fees belong in its complete native postings, never
/// in a per-unit proxy. A single occurrence is indivisible; fractional copies are upper-bound
/// relaxation coordinates only. Support rows may share a factor with other declared actions.
#[derive(Clone)]
pub struct DeclaredAction {
    pub id: String,
    pub kind: String,
    pub pool_debits: Vec<CertPoolEntry>,
    pub resource_uses: Vec<RouteUse>,
    pub factor_id: String,
    pub cash_by_outcome: Vec<Q>,
    /// Complete native signed postings, with one path for every structural outcome.
    pub cash_paths: Vec<Vec<NativeCashPath>>,
    pub evidence: Vec<Value>,
}

#[derive(Clone)]
pub struct NativeCashPath {
    pub pool_id: u64,
    pub path: exact::policy_certificate::PolicyPoolPath,
}

/// Full persistent laws and all structural transitions are supplied together. The exact policy
/// checker enforces information consistency, native cash paths and every probability-zero path.
/// The source compiler must supply the binding for elapsed times, support and posting terms.
/// A model supplied to `decide_input` is still conditional on that source correspondence;
/// neither these native identities nor arbitrary evidence JSON establishes it.
#[derive(Clone)]
pub struct DeclaredPolicy {
    pub model: PolicyModel,
    pub evidence: Vec<Value>,
    pub maximum_gap: Q,
    pub log_terms: u64,
    /// One complete native joint plan for each model action, including idle alternatives.
    pub plans: Vec<NativeJointPlan>,
    pub initial_state: usize,
    /// A shadow result may retain the distribution without a sampled action. Any execution
    /// needs a separately recorded unbiased draw; market-state hashing is not that source.
    pub entropy: Option<PolicyEntropyReceipt>,
}

#[derive(Clone)]
pub struct NativePlanAct {
    pub act_id: u64,
    pub native_id: String,
    pub quantity: Q,
}

#[derive(Clone)]
pub struct NativeJointPlan {
    pub binding: PolicyPlanBinding,
    pub acts: Vec<NativePlanAct>,
}

#[derive(Clone)]
pub struct EconomicInput {
    cut: u64,
    identity: Value,
    pools: Vec<NativePool>,
    orders: Vec<NativeOrder>,
    factors: Vec<PayoffFactor>,
    /// One immutable full inventory is shared by every native-currency problem.
    resources: Arc<[ResourceCapacity]>,
    routes: Arc<[RouteCapacity]>,
    reserved: Vec<RouteUse>,
    obligations: Vec<EvidenceObligation>,
    declarations: Vec<DeclaredAction>,
    policy: Option<DeclaredPolicy>,
    source_entropy: Option<PolicyEntropyReceipt>,
    /// Immutable canonical source state; constructed only by the production compiler.
    continuation: Option<Arc<continuation::NativeContinuation>>,
    authorized_loss_room: Option<Q>,
    authorized_loss_asset: Option<Asset>,
    reservation_coverage_complete: bool,
}

impl EconomicInput {
    pub fn cut(&self) -> u64 {
        self.cut
    }
    pub fn identity(&self) -> &Value {
        &self.identity
    }
    pub(crate) fn record_parameter_query_reason(&mut self, reason: &str) {
        self.identity["parameter_query_reason"] = json!(reason);
    }
    pub fn pools(&self) -> &[NativePool] {
        &self.pools
    }
    pub fn orders(&self) -> &[NativeOrder] {
        &self.orders
    }
    pub fn factors(&self) -> &[PayoffFactor] {
        &self.factors
    }
    pub fn resources(&self) -> &[ResourceCapacity] {
        &self.resources
    }
    pub fn routes(&self) -> &[RouteCapacity] {
        &self.routes
    }
    pub fn declarations(&self) -> &[DeclaredAction] {
        &self.declarations
    }
    pub fn policy(&self) -> Option<&DeclaredPolicy> {
        self.policy.as_ref()
    }

    /// A supplied model remains a conditional study. Retained market/account inputs remain
    /// readable, but the study cannot inherit authority from the production source compiler.
    pub fn with_policy_study(mut self, policy: DeclaredPolicy) -> Self {
        self.policy = Some(policy);
        self.continuation = None;
        self.source_entropy = None;
        self
    }
}

#[derive(Clone)]
pub struct SelectedOrder {
    pub id: String,
    pub origin: String,
    pub account: String,
    pub listing: Agreement,
    pub side: Side,
    pub context: Vec<(String, String)>,
    pub term_query: NativeTermQuery,
    pub quantity: Q,
    pub limit_price: Q,
    pub gross_fee: Q,
    pub rebate: Q,
    /// Covers native fee rounding, fill fragmentation and movement to the order limit.
    pub fee_and_slippage_bound: Q,
    pub worst_debit: Q,
    pub route_uses: Vec<RouteUse>,
    pub provenance: BookProvenance,
}

#[derive(Clone)]
pub struct EconomicDecision {
    pub cut: u64,
    pub input_identity: Value,
    pub selected: Vec<SelectedOrder>,
    pub selected_declarations: Vec<String>,
    pub portfolio: Option<CertifiedPortfolio>,
    pub policy: Option<CertifiedPolicySolution>,
    /// The single sampled model action. A positive-probability support is not an order list.
    pub policy_selection: Option<usize>,
    /// Complete independent entropy prefix, bound to this source model and distribution.
    pub policy_entropy: Option<PolicyEntropyReceipt>,
    pub pool_shadow_prices: Vec<(u64, Q)>,
    pub resource_used: Vec<(u64, Q)>,
    pub funding: Vec<(u64, Q)>,
    pub admitted: bool,
    pub partial_fill_floor: Option<Q>,
    pub policy_evidence: Vec<Value>,
    pub admission_reasons: Vec<String>,
    pub obligations: Vec<EvidenceObligation>,
    pub failure: Option<String>,
    /// Native currencies remain separate until a source-bound common numeraire exists.
    pub currency_results: Vec<EconomicDecision>,
    /// Only the production source checker can mint this binding. Public study outputs,
    /// admission labels and independently supplied selections confer no wire authority.
    admission: Option<[u8; 32]>,
    commitment: Option<Arc<crate::policy_entropy::CommittedPolicyPlan>>,
    source_policy: Option<Arc<source_policy::NativePolicy>>,
    source_continuation: bool,
}

fn obligation(
    obligations: &mut Vec<EvidenceObligation>,
    subject: impl Into<String>,
    required: &str,
    acquisition: Value,
) {
    obligations.push(EvidenceObligation {
        subject: subject.into(),
        required: required.to_owned(),
        acquisition,
    });
}

fn listing_param<'a>(listing: &'a Listing, key: &[u8]) -> Option<&'a ParamValue> {
    listing
        .params
        .iter()
        .find(|p| p.quantity.id().code() == key)
        .map(|p| &p.value)
}

fn rule_sources(view: &View, terms: &ResolvedVenueTerms) -> Vec<Value> {
    terms.term_ids_used.iter().filter_map(|id| view.venue_terms().get(&(terms.origin.clone(), id.clone())))
        .map(|term| json!({"id":term.id,"origin":term.origin,
            "from":term.effective_from.as_ref().map(|t|integer(t.ticks_ns())),
            "until":term.effective_until.as_ref().map(|t|integer(t.ticks_ns())),
            "citations":term.provenance.iter().map(|p|json!({"source":p.doc_key,
                "sha256":p.sha256.bytes(),"from":p.from,"through":p.through})).collect::<Vec<_>>()
        })).collect()
}

/// Compile every current native route/account pair. A native exclusivity flag is retained as
/// evidence, but only a complete-basis cash relation can narrow joint hard support.
/// Absence of a law means the full probability simplex, not an estimated probability.
pub fn compile_view(view: &View, corpus: &Corpus, at: &UtcInstant) -> EconomicInput {
    compile_view_query(view, corpus, view::terms::TermParameterQuery::Effective(at))
}

/// Compile a source point using the same explicit parameter query that its native wire
/// encoder will consume. This does not extend an observed snapshot's validity interval.
pub fn compile_view_query(
    view: &View,
    corpus: &Corpus,
    query: view::terms::TermParameterQuery<'_>,
) -> EconomicInput {
    let at = query.at();
    let profile = EconomicProfile::new();
    profile.mark("compile_view_begin");
    let mut input = EconomicInput {
        cut: view.cut_u64(),
        identity: Value::Null,
        pools: Vec::new(),
        orders: Vec::new(),
        factors: Vec::new(),
        resources: Arc::from([]),
        routes: Arc::from([]),
        reserved: Vec::new(),
        obligations: Vec::new(),
        declarations: Vec::new(),
        policy: None,
        source_entropy: None,
        continuation: None,
        authorized_loss_room: None,
        authorized_loss_asset: view.word().map(|w| w.bound_asset.clone()),
        reservation_coverage_complete: view.open_reserves().is_empty()
            && view.liquidity_reservations().is_empty()
            && view.liquidity_reservation_conflicts().is_empty(),
    };
    if !input.reservation_coverage_complete {
        obligation(
            &mut input.obligations,
            "outstanding-orders",
            "map every unclosed order to its authoritative resource observation and conserved release",
            json!({"open_orders":view.open_reserves().keys().collect::<Vec<_>>()}),
        );
    }
    if let Some(word) = view.word() {
        if let Some(origin) = word.acting.first() {
            if let Some(exact::funding::LossRoom::Within { remaining }) =
                view.check_loss_room(origin, &word.bound_asset, &Q::zero())
            {
                input.authorized_loss_room = Some(remaining);
            }
        }
    }
    for ((origin, account, _), ledger) in view.accounts() {
        profile.mark(&format!("cash_pool_{}_begin", input.pools.len()));
        let Some(cash) = ledger.attested_available.as_ref() else {
            obligation(
                &mut input.obligations,
                format!("{origin}:{account}"),
                "keeper cash attestation",
                json!({"origin":origin,"account":account}),
            );
            continue;
        };
        let Some(total_cash) = ledger.attested_total_cash.as_ref() else {
            obligation(
                &mut input.obligations,
                format!("{origin}:{account}"),
                "keeper total cash for the native static terminal-cash objective",
                json!({"origin":origin,"account":account,"asset":name(ledger.asset.id()),"available":qs(cash),
                    "reason":"available funds do not establish total cash or net liquidation; this pool is unvalued outside the bracket"}),
            );
            continue;
        };
        if cash.is_negative() {
            obligation(
                &mut input.obligations,
                format!("{origin}:{account}"),
                "native liability and margin paths for negative available cash",
                json!({"origin":origin,"account":account,"asset":name(ledger.asset.id()),"available":qs(cash)}),
            );
        }
        let encumbrance = sum(view
            .open_reserves()
            .values()
            .filter(|r| r.origin == *origin && r.account == *account && r.asset == ledger.asset)
            .map(|r| r.worst_debit.clone()));
        let conservation = view.conservation_evidence(origin, account);
        profile.mark(&format!("cash_pool_{}_conservation", input.pools.len()));
        let conserved = matches!(conservation.verdict, Verdict::Established { .. });
        if !conserved {
            obligation(
                &mut input.obligations,
                format!("{origin}:{account}"),
                "source-bound cash and position conservation",
                json!({"origin":origin,"account":account,"asset":name(ledger.asset.id())}),
            );
            for missing in view.account_conservation_obligations(origin, account) {
                obligation(
                    &mut input.obligations,
                    format!("{origin}:{account}"),
                    "the identified native conservation evidence",
                    conservation_obligation_json(origin, account, &missing),
                );
            }
        }
        let id = u64::try_from(input.pools.len()).expect("pool index fits u64") + 1;
        let capital_identity = view
            .account_capital_identity(origin, account, &ledger.asset)
            .map(Arc::new);
        if capital_identity.is_none() {
            obligation(
                &mut input.obligations,
                format!("capital-environment:{origin}:{account}"),
                "source-attested account capital environment and clearing identity",
                json!({"origin":origin,"account":account,"asset":name(ledger.asset.id()),"attestation_cut":ledger.attested_cut,
                    "required_record":"authenticated keeper or issuer correspondence identifying the account, capital environment and clearing account at this cut"}),
            );
        }
        let capital_evidence = capital_identity.as_ref().map(|identity|json!({
            "clearing_account":name(identity.clearing_account.id()),
            "capital_environment":name(identity.capital_environment.id()),
            "attestation_cut":identity.attestation_cut,
            "source_stamp":{"wall_ns":identity.source_stamp.wall_ns,"monotonic_ns":identity.source_stamp.monotonic_ns},
            "sources":identity.sources.iter().map(|source|json!({"source":name(source.source.id()),"digest":source.digest.bytes()})).collect::<Vec<_>>()
        }));
        input.pools.push(NativePool {id,origin:origin.clone(),account:account.clone(),asset:ledger.asset.clone(),cash:cash.clone(),settlement_cash:total_cash.clone(),encumbrance,
            reference_cash:total_cash.clone(),conservation_established:conserved,capital_identity,
            evidence:json!({"origin":origin,"account":account,"asset":name(ledger.asset.id()),"attestation_cut":ledger.attested_cut,
                "cash":qs(cash),"total_cash":ledger.attested_total_cash.as_ref().map(qs),
                "static_reference":{"basis":"keeper_total_cash","value":qs(total_cash)},
                "capital_environment":capital_evidence,
                "net_liquidation":ledger.attested_net_liquidation.as_ref().map(qs),"posting_ids":ledger.postings.keys().collect::<Vec<_>>(),
                "required_streams":ledger.required_streams,"completed_streams":ledger.completed_streams,"conserved":conserved,
                "conservation_cash":conservation.cash.iter().map(|c|json!({"asset":name(c.asset.id()),"attestation_cut":c.attestation_cut,"completion":c.completion,"evidence_cut":c.evidence_cut})).collect::<Vec<_>>(),
                "position_inventory_cut":conservation.position_inventory_cut,"position_evidence_cut":conservation.position_evidence_cut,
                "evidence_sources":conservation.sources.iter().map(|(s,cut)|json!({"source":name(s.source.id()),"digest":s.digest.bytes(),"cut":cut})).collect::<Vec<_>>()}) });
    }
    profile.mark("cash_pools_compiled");
    if let Some(closures) = identity::governing_obligations(view, corpus) {
        obligation(
            &mut input.obligations,
            "governing-support",
            "all governing payout bases and source closure",
            closures,
        );
    }
    profile.mark("source_closure");
    for pending in view.acquisition_obligations() {
        let acquisition = match pending.kind {
            view::ObligationKind::ParentAgreementMissing { agreement } => {
                json!({"agreement":name(agreement.id())})
            }
            view::ObligationKind::GoverningSourceUnfetched { source, url } => {
                json!({"source":name(source.id()),"url":url})
            }
            view::ObligationKind::GoverningBodyMissing {
                source,
                digest,
                url,
            } => json!({"source":name(source.id()),"digest":digest.bytes(),"url":url}),
            view::ObligationKind::HistoryStreamIncomplete {
                origin,
                account,
                asset,
                stream,
            } => {
                json!({"origin":origin,"account":account,"asset":name(asset.id()),"stream":stream})
            }
        };
        obligation(
            &mut input.obligations,
            "native-source-coverage",
            "acquire the identified source or complete native history",
            acquisition,
        );
    }
    for ((origin, id), rfq) in view.open_rfqs() {
        obligation(
            &mut input.obligations,
            format!("rfq:{origin}:{id}"),
            "executable RFQ response terms, counterparty acceptance, funding and expiry path",
            json!({"origin":origin,"rfq_id":id,"listing":name(rfq.listing.id()),"cut":rfq.cut,"quantity":rfq.qty.as_ref().map(qs),"price":rfq.price.as_ref().map(qs)}),
        );
    }
    let mut inventory = view.liquidity_inventory(at);
    profile.mark(&format!(
        "liquidity_inventory_resources_{}_routes_{}",
        inventory.resources.len(),
        inventory.routes.len()
    ));
    match view::liquidity::reserved_uses(view, &inventory) {
        Ok(reserved) => {
            input.reserved = reserved;
            input.reservation_coverage_complete = true;
            input
                .obligations
                .retain(|o| o.subject != "outstanding-orders");
        }
        Err(error) => {
            input.reservation_coverage_complete = false;
            obligation(
                &mut input.obligations,
                "outstanding-orders",
                "causally closed resource reservation coverage",
                json!({"reason":format!("{error:?}")}),
            );
        }
    }
    let mut continuation =
        continuation::NativeContinuation::at(view, corpus, at, &inventory, &input.pools);
    continuation.term_query = NativeTermQuery::from_query(query);
    let positions = view.positions();
    let signed_holding_records: Vec<Value> = positions.values().filter(|position| position.qty.is_negative())
        .map(|position| json!({"origin":position.origin,"account":position.account,
            "listing":name(position.listing.id()),"quantity":qs(&position.qty),"attestation_cut":position.cut,
            "asset":position.asset.as_ref().map(|asset|name(asset.id())),
            "coordinate":"original native signed holding; the source position-value law and independent collateral basis determine wealth"}))
        .collect();
    let mut claims: BTreeMap<String, NativeClaim> = BTreeMap::new();
    struct ResolvedControl {
        origin: String,
        agreement: Agreement,
        terms: ResolvedVenueTerms,
        pool_id: u64,
        side: Side,
        context: Vec<(String, String)>,
    }
    let mut resolved = Vec::new();
    let mut native_listings: BTreeMap<(String, NameKey), Agreement> = inventory
        .eligible_listings()
        .map(|(origin, listing)| {
            (
                (origin.to_owned(), scoped_key(listing.id())),
                listing.clone(),
            )
        })
        .collect();
    // Existing exposure survives a halted, closed or empty book. It must reach the support
    // compiler even when no new order can use that listing's depth.
    for position in positions.values().filter(|p| !p.qty.is_zero()) {
        native_listings.insert(
            (position.origin.clone(), scoped_key(position.listing.id())),
            position.listing.clone(),
        );
    }
    for ((origin, key), agreement) in &native_listings {
        let acquisition = json!({"origin":origin,"listing":name(agreement.id())});
        let Some(listing) = view.listing(agreement) else {
            obligation(
                &mut input.obligations,
                origin,
                "native listing declaration",
                acquisition,
            );
            continue;
        };
        let mut seen_claim = false;
        let mut claim_contract = None;
        for pool in &input.pools {
            if pool.origin != *origin {
                continue;
            }
            let contract = match view.resolve_contract_terms_query(
                origin,
                Some(&pool.account),
                agreement,
                &[],
                query,
            ) {
                Ok(contract) => contract,
                Err(reason) => {
                    obligation(&mut input.obligations, origin, reason, acquisition.clone());
                    continue;
                }
            };
            let asset = &contract.quote_asset;
            if *asset != pool.asset {
                continue;
            }
            let contract_identity = (
                asset.clone(),
                contract.full_payout.clone(),
                contract.contract_size.clone(),
                contract.specification.clone(),
            );
            if claim_contract
                .as_ref()
                .is_some_and(|previous| previous != &contract_identity)
            {
                obligation(
                    &mut input.obligations,
                    origin,
                    "native contract coordinates conflict across account contexts",
                    acquisition.clone(),
                );
                continue;
            }
            claim_contract = Some(contract_identity);
            let determination = continuation.fixed_cash(origin, agreement, asset);
            if !seen_claim {
                if matches!(
                    listing_param(&listing, b"mutually_exclusive"),
                    Some(ParamValue::Flag { value: true })
                ) {
                    obligation(
                        &mut input.obligations,
                        format!("native-relation:{}", json!([origin, name(agreement.id())])),
                        "source-compiled joint cash relation covering normal, review, void and refund bases",
                        json!({"origin":origin,"listing":name(agreement.id()),"declared_mutually_exclusive":true,
                    "event":match listing_param(&listing,b"event"){Some(ParamValue::Agreement{agreement})=>Some(name(agreement.id())),_=>None},
                    "records":listing.records.iter().map(mag_string).collect::<Vec<_>>() }),
                    );
                }
                let claim = format!(
                    "claim:{}",
                    json!([origin, name(agreement.id()), name(asset.id())])
                );
                let (observed_payout, payout_bounds, authority) = match determination {
                    Some((cash, authority)) => (
                        Some(cash.clone()),
                        Opt::Some {
                            value: exact::policy_interval::ScalarInterval {
                                lower: cash.clone(),
                                upper: cash,
                            },
                        },
                        authority,
                    ),
                    None => (
                        None,
                        if contract.specification.is_binary {
                            Opt::Some {
                                value: exact::policy_interval::ScalarInterval {
                                    lower: Q::zero(),
                                    upper: contract.full_payout.clone(),
                                },
                            }
                        } else {
                            Opt::None
                        },
                        json!({
                            "source":"native amount bounds; governing joint conditions remain in the original continuation"
                        }),
                    ),
                };
                claims.insert(
                    claim,
                    NativeClaim {
                        origin: origin.clone(),
                        listing: agreement.clone(),
                        payout_bounds,
                        observed_payout,
                        price_bounds: if contract.specification.is_binary {
                            Opt::Some {
                                value: exact::policy_interval::ScalarInterval {
                                    lower: Q::zero(),
                                    upper: contract.full_payout.clone(),
                                },
                            }
                        } else {
                            Opt::None
                        },
                        asset: asset.clone(),
                        full_payout: contract.full_payout.clone(),
                        authority: json!({
                            "settlement":authority,"contract_term":contract.term_id,
                            "parameter_sources":contract.parameter_sources.iter().map(|version|json!({
                                "source":name(version.source.id()),"digest":version.digest.bytes()
                            })).collect::<Vec<_>>()
                        }),
                    },
                );
                seen_claim = true;
            }
            for side in [Side::Buy, Side::Sell] {
                for context in intake::order_wire::outbound_order_contexts(origin, side) {
                    let terms = match view.resolve_venue_terms_query(
                        origin,
                        &pool.account,
                        &String::from_utf8_lossy(agreement.id().code()),
                        Some(&listing),
                        &context,
                        query,
                    ) {
                        Ok(terms) => terms,
                        Err(reason) => {
                            obligation(
                                &mut input.obligations,
                                format!("{origin}:{}", String::from_utf8_lossy(key.1.as_slice())),
                                reason,
                                acquisition.clone(),
                            );
                            continue;
                        }
                    };
                    if terms.full_payout != contract.full_payout
                        || terms.contract_size != contract.contract_size
                        || terms.is_binary != contract.specification.is_binary
                        || terms.short_unbounded != contract.specification.short_unbounded
                    {
                        obligation(
                            &mut input.obligations,
                            origin,
                            "native order and holding contract coordinates conflict",
                            acquisition.clone(),
                        );
                        continue;
                    }
                    if matches!(side, Side::Sell) && !terms.admits_sell {
                        continue;
                    }
                    resolved.push(ResolvedControl {
                        origin: origin.clone(),
                        agreement: agreement.clone(),
                        terms,
                        pool_id: pool.id,
                        side,
                        context,
                    });
                }
            }
        }
        if !seen_claim {
            obligation(
                &mut input.obligations,
                origin,
                "matching native cash pool and source-declared terms",
                acquisition.clone(),
            );
        }
    }
    profile.mark(&format!("native_terms_resolved_{}", resolved.len()));
    for missing in &inventory.obligations {
        obligation(
            &mut input.obligations,
            &missing.origin,
            "source-bound native liquidity inventory",
            json!({"origin":missing.origin,"listing":name(missing.listing.id()),"records":missing.records.iter().map(mag_string).collect::<Vec<_>>()}),
        );
    }
    for ResolvedControl {
        origin,
        agreement,
        terms,
        pool_id,
        side,
        context,
    } in resolved
    {
        let pool = &input.pools[usize::try_from(pool_id - 1).expect("pool index")];
        let bindings: Vec<_> = inventory
            .routes_for(&origin, &agreement)
            .filter(|r| r.key.side == side)
            .collect();
        let mut levels: Vec<NativeLevel> = bindings
            .iter()
            .filter_map(|binding| {
                inventory
                    .route_capacity(binding.id)
                    .map(|route| NativeLevel {
                        route_id: route.id,
                        price: binding.key.price.clone(),
                        capacity: route.capacity.clone(),
                    })
            })
            .collect();
        levels.sort_by(|a, b| match a.price.compare(&b.price) {
            exact::num::Cmp::Equal => std::cmp::Ordering::Equal,
            exact::num::Cmp::Less => {
                if matches!(side, Side::Buy) {
                    std::cmp::Ordering::Less
                } else {
                    std::cmp::Ordering::Greater
                }
            }
            exact::num::Cmp::Greater => {
                if matches!(side, Side::Buy) {
                    std::cmp::Ordering::Greater
                } else {
                    std::cmp::Ordering::Less
                }
            }
        });
        let Some(binding) = bindings.first() else {
            continue;
        };
        if levels.is_empty() {
            continue;
        }
        let source = &binding.authoritative;
        // The complete governing terms and route bindings are interned once in input
        // identity. Per-order references preserve identity without duplicating every
        // book's entire source chain for every native price level and account.
        let rules: Vec<_> = terms
            .term_ids_used
            .iter()
            .map(|id| json!({"origin":origin,"term_id":id}))
            .collect();
        let id = json!([
            origin,
            pool.account,
            name(agreement.id()),
            side_string(side),
            context
        ])
        .to_string();
        input.orders.push(NativeOrder {
            id,
            kind: "take".to_owned(),
            origin: origin.clone(),
            account: pool.account.clone(),
            listing: agreement.clone(),
            side,
            context,
            pool_id,
            terms: terms.clone(),
            term_query: NativeTermQuery::from_query(query),
            levels: levels.clone(),
            provenance: BookProvenance {
                origin: origin.clone(),
                stream_id: source.stream_id,
                epoch: source.epoch,
                cut: source.cut,
                sequence: source.sequence,
                listing: agreement.clone(),
                rule_sources: rules.clone(),
            },
        });
    }
    profile.mark(&format!(
        "native_orders_{}_claims_{}",
        input.orders.len(),
        claims.len()
    ));
    let liquidity_identity = identity::liquidity(&inventory);
    // The complete source bindings have one independently decodable representation. Move the
    // numeric inventory into the problem and release its construction graph before assembling
    // the other identity fields; keeping both graphs alive added no source distinction.
    input.resources = std::mem::take(&mut inventory.resources).into();
    input.routes = std::mem::take(&mut inventory.routes).into();
    drop(inventory);
    profile.mark("liquidity_identity_complete");
    let mut governing_terms = BTreeMap::new();
    for order in &input.orders {
        for source in rule_sources(view, &order.terms) {
            let id = source["id"]
                .as_str()
                .expect("term identity is a string")
                .to_owned();
            governing_terms
                .entry((order.origin.clone(), id))
                .or_insert(source);
        }
    }
    let books_identity = Value::Array((input.orders.iter().map(|o|json!({
        "id":o.id,"pool_id":o.pool_id,"context":o.context,"observation":o.provenance.to_json(),"terms":terms_identity(&o.terms),"term_query":o.term_query.identity(),
        "levels":identity::native_levels(&o.levels)
    }))).collect());
    profile.mark("native_orders_identity_complete");
    let claims_identity = Value::Array((claims.values().map(|claim|json!({
        "origin":claim.origin,"listing":name(claim.listing.id()),"asset":name(claim.asset.id()),
        "observed_payout":claim.observed_payout.as_ref().map(qs),
        "price_bounds":match &claim.price_bounds { Opt::None=>Value::Null,Opt::Some{value}=>json!([qs(&value.lower),qs(&value.upper)]) },
        "payout_bounds":match &claim.payout_bounds { Opt::None=>Value::Null,Opt::Some{value}=>json!([qs(&value.lower),qs(&value.upper)]) },
        "source":claim.authority
    }))).collect());
    input.identity = json!({"schema":2,"cut":input.cut,"evaluation_time":integer(at.ticks_ns()),
        "parameter_query":NativeTermQuery::from_query(query).identity(),
        "source_support":{"representation":"original native continuation with shared continuous state, control and event coordinates"},
        "governing_terms":governing_terms.into_values().collect::<Vec<_>>(),
        "pools":input.pools.iter().map(|p|p.evidence.clone()).collect::<Vec<_>>(),
        "reserved":input.reserved.iter().map(|r|json!({"route_id":r.route_id,"quantity":qs(&r.quantity)})).collect::<Vec<_>>(),
        "reservation_coverage_complete":input.reservation_coverage_complete,
        "signed_holding_records":signed_holding_records,
        "authorized_loss_room":input.authorized_loss_room.as_ref().map(qs)});
    input.identity["books"] = books_identity;
    input.identity["source_claims"] = claims_identity;
    // Inserting owned Values avoids serde_json's macro serializing an existing Value into a
    // second complete copy of the large, immutable source tables.
    profile.mark("native_operator_begin");
    continuation.operator = Some(operator::NativeOperator::compile(
        view,
        &continuation,
        &input.orders,
        &claims,
        &input.resources,
        &input.routes,
        &input.reserved,
    ));
    input.identity["continuation"] = continuation.identity();
    input.continuation = Some(Arc::new(continuation));
    input.identity["liquidity"] = liquidity_identity;
    input.identity["resources"] = identity::resource_capacities(&input.resources);
    input.identity["routes"] = identity::route_capacities(&input.routes);
    profile.mark("source_identity_complete");
    input
}

struct OrderColumns {
    levels: Vec<usize>,
    fee: usize,
    rebate: usize,
    reserve: usize,
}
#[derive(Clone, Default)]
struct Coefficients(BTreeMap<usize, Q>);
impl std::ops::Index<usize> for Coefficients {
    type Output = Q;
    fn index(&self, index: usize) -> &Q {
        static ZERO: Q = Q::Zero;
        match self.0.get(&index) {
            Some(value) => value,
            None => &ZERO,
        }
    }
}
impl std::ops::IndexMut<usize> for Coefficients {
    fn index_mut(&mut self, index: usize) -> &mut Q {
        self.0.entry(index).or_insert_with(Q::zero)
    }
}
struct Row {
    coefficients: Coefficients,
    bound: Q,
    label: String,
}
struct CompiledProblem {
    growth: SparseGrowthProblem,
    order_columns: Vec<OrderColumns>,
    declaration_columns: Vec<usize>,
    factor_columns: Vec<(usize, usize)>,
    factor_ids: Vec<String>,
    factor_baseline: Vec<Q>,
    orders_by_factor: Vec<Vec<usize>>,
    order_payoffs: Vec<(usize, usize)>,
    /// Row semantics accompany the single canonical sparse coefficient table.
    row_labels: Vec<String>,
    native_columns: usize,
    discharged_capacity_rows: String,
    discharged_capacity_count: usize,
}

impl CompiledProblem {
    fn coefficient(&self, row: usize, column: usize) -> &Q {
        static ZERO: Q = Q::Zero;
        let coefficients = &self.growth.portfolio_a.coefficients;
        match coefficients.binary_search_by_key(&(row, column), |entry| (entry.row, entry.column)) {
            Ok(index) => &coefficients[index].value,
            Err(_) => &ZERO,
        }
    }
}

fn row(_width: usize, bound: Q, label: String) -> Row {
    Row {
        coefficients: Coefficients::default(),
        bound,
        label,
    }
}

fn compile_problem(input: &EconomicInput) -> Result<CompiledProblem, String> {
    let Some(first_pool) = input.pools.first() else {
        return Err("native cash pools require keeper attestations".to_owned());
    };
    if input.pools.iter().any(|p| p.asset != first_pool.asset) {
        return Err(
            "joint numeraire requires source-bound FX conversion for every native currency"
                .to_owned(),
        );
    }
    for factor in &input.factors {
        let existing_cash = factor
            .existing_cash_by_outcome
            .as_ref()
            .map_err(Clone::clone)?;
        if factor.outcomes.len() != existing_cash.len()
            || factor.outcomes.is_empty()
            || factor.holdings.len() != factor.claims.len()
            || factor
                .outcomes
                .iter()
                .any(|world| world.len() != factor.claims.len())
        {
            return Err(format!(
                "native factor {} has incomplete payout or holding coordinates",
                factor.id
            ));
        }
    }
    let mut order_payoffs = Vec::new();
    for order in &input.orders {
        let matches: Vec<_> = input
            .factors
            .iter()
            .enumerate()
            .flat_map(|(factor_index, factor)| {
                factor
                    .claims
                    .iter()
                    .enumerate()
                    .filter_map(move |(claim_index, claim)| {
                        (claim == &order.listing
                            && input
                                .pools
                                .iter()
                                .any(|pool| pool.id == order.pool_id && pool.asset == factor.asset))
                        .then_some((factor_index, claim_index))
                    })
            })
            .collect();
        let [(factor, claim)] = matches.as_slice() else {
            return Err(
                "numerical study requires one explicit payout coordinate for each native order"
                    .to_owned(),
            );
        };
        order_payoffs.push((*factor, *claim));
    }
    let bankroll = sum(input.pools.iter().map(|p| p.reference_cash.clone()));
    let bankroll = proposer::qmath::q_pos_from_q(&bankroll).map_err(|e| e.to_string())?;
    let mut next = 0;
    let mut order_columns = Vec::new();
    for order in &input.orders {
        let levels = (next..next + order.levels.len()).collect();
        next += order.levels.len();
        order_columns.push(OrderColumns {
            levels,
            fee: next,
            rebate: next + 1,
            reserve: next + 2,
        });
        next += 3;
    }
    let declaration_columns: Vec<usize> = (next..next + input.declarations.len()).collect();
    next += input.declarations.len();
    let mut factor_ids: Vec<String> = input.factors.iter().map(|f| f.id.clone()).collect();
    for action in &input.declarations {
        if action.id.is_empty()
            || action.kind.is_empty()
            || action.evidence.is_empty()
            || action.cash_by_outcome.is_empty()
        {
            return Err(
                "declared action requires identity, kind, complete support and source evidence"
                    .to_owned(),
            );
        }
        if action.cash_paths.len() != action.cash_by_outcome.len() {
            return Err("declared action cash paths do not cover its hard support".to_owned());
        }
        for (outcome, paths) in action.cash_paths.iter().enumerate() {
            let mut seen = BTreeSet::new();
            let mut net = Q::zero();
            for path in paths {
                if !seen.insert(path.pool_id) {
                    return Err("declared action duplicates a native cash pool".to_owned());
                }
                if !input.pools.iter().any(|p| p.id == path.pool_id) {
                    return Err("declared action uses an unknown cash pool".to_owned());
                }
                let keys: Vec<_> = path
                    .path
                    .postings
                    .iter()
                    .map(|p| exact::conservation::PostingKey {
                        occurrence_id: p.posting.occurrence_id,
                        term_id: p.posting.term_id,
                    })
                    .collect();
                checked(exact::conservation::check_posting_uniqueness(&keys))?;
                let amounts = path
                    .path
                    .postings
                    .iter()
                    .map(|p| {
                        checked(exact::conservation::check_posting_term(
                            &p.posting,
                            &p.occurrence,
                            &p.term,
                        ))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let reserve = sum(action
                    .pool_debits
                    .iter()
                    .filter(|p| p.pool_id == path.pool_id)
                    .map(|p| p.amount.clone()));
                checked(exact::conservation::check_cash_path(
                    &reserve,
                    &amounts,
                    &path.path.maintenance,
                ))?;
                net = net.add(&sum(amounts));
            }
            if net != action.cash_by_outcome[outcome] {
                return Err(
                    "declared action net cash differs from occurrence-bound native postings"
                        .to_owned(),
                );
            }
        }
        if !factor_ids.contains(&action.factor_id) {
            factor_ids.push(action.factor_id.clone());
        }
    }
    let mut factor_columns = Vec::new();
    for _ in &factor_ids {
        factor_columns.push((next, next + 1));
        next += 2;
    }
    let native_columns = next;
    let mut rows = Vec::new();
    let mut pool_rows = BTreeMap::new();
    let mut resource_rows = BTreeMap::new();
    let mut route_rows = BTreeMap::new();
    let route_indices: BTreeMap<u64, usize> = input
        .routes
        .iter()
        .enumerate()
        .map(|(i, r)| (r.id, i))
        .collect();
    let mut reserved_route: BTreeMap<u64, Q> = BTreeMap::new();
    let mut reserved_resource: BTreeMap<u64, Q> = BTreeMap::new();
    for usage in &input.reserved {
        let route = &input.routes[*route_indices
            .get(&usage.route_id)
            .ok_or("reserved route is missing")?];
        let amount = reserved_route.entry(route.id).or_insert_with(Q::zero);
        *amount = amount.add(&usage.quantity);
        let amount = reserved_resource
            .entry(route.resource_id)
            .or_insert_with(Q::zero);
        *amount = amount.add(&route.units.mul(&usage.quantity));
    }
    for pool in &input.pools {
        pool_rows.insert(pool.id, rows.len());
        rows.push(row(
            next,
            pool.cash.sub(&pool.encumbrance).max(&Q::zero()),
            format!("pool:{}", pool.id),
        ));
    }
    let mut touched_routes = BTreeSet::new();
    let mut touched_resources = BTreeSet::new();
    for order in &input.orders {
        for level in &order.levels {
            let route = &input.routes[*route_indices
                .get(&level.route_id)
                .ok_or("native route is missing")?];
            touched_routes.insert(route.id);
            if !route.units.is_zero() {
                touched_resources.insert(route.resource_id);
            }
        }
    }
    for action in &input.declarations {
        for usage in &action.resource_uses {
            let route = &input.routes[*route_indices
                .get(&usage.route_id)
                .ok_or("declared resource route is missing")?];
            if !usage.quantity.is_zero() {
                touched_routes.insert(route.id);
                if !route.units.is_zero() {
                    touched_resources.insert(route.resource_id);
                }
            }
        }
    }
    // Untouched capacity rows contain no native coefficient. Keep their complete remaining
    // bounds and audit all of them before omitting them from the optimizer; constructing a
    // separate empty coefficient map and label allocation per such row adds no constraint.
    let mut constant_bounds = Vec::new();
    let mut discharged_capacity_rows = String::new();
    for resource in input.resources.iter() {
        let bound = resource
            .capacity
            .sub(match reserved_resource.get(&resource.id) {
                Some(quantity) => quantity,
                None => &Q::Zero,
            });
        if touched_resources.contains(&resource.id) {
            resource_rows.insert(resource.id, rows.len());
            rows.push(row(next, bound, format!("resource:{}", resource.id)));
        } else {
            use std::fmt::Write;
            writeln!(
                &mut discharged_capacity_rows,
                "resource:{},{}",
                resource.id,
                qs(&bound)
            )
            .expect("writing to a string cannot fail");
            constant_bounds.push(bound);
        }
    }
    for route in input.routes.iter() {
        let bound = route.capacity.sub(match reserved_route.get(&route.id) {
            Some(quantity) => quantity,
            None => &Q::Zero,
        });
        if touched_routes.contains(&route.id) {
            route_rows.insert(route.id, rows.len());
            rows.push(row(next, bound, format!("route:{}", route.id)));
        } else {
            use std::fmt::Write;
            writeln!(
                &mut discharged_capacity_rows,
                "route:{},{}",
                route.id,
                qs(&bound)
            )
            .expect("writing to a string cannot fail");
            constant_bounds.push(bound);
        }
    }
    let discharged_capacity_count = constant_bounds.len();
    checked(check_sparse_primal(
        &SparseMatrix {
            rows: 0,
            columns: constant_bounds.len(),
            coefficients: Vec::new(),
        },
        &[],
        &constant_bounds,
    ))?;
    drop(constant_bounds);
    let mut orders_by_factor = vec![Vec::new(); factor_ids.len()];
    for (index, (order, columns)) in input.orders.iter().zip(&order_columns).enumerate() {
        orders_by_factor[order_payoffs[index].0].push(index);
        rows[*pool_rows
            .get(&order.pool_id)
            .ok_or("native order cash pool is missing")?]
        .coefficients[columns.reserve] = Q::one();
        for (level, &column) in order.levels.iter().zip(&columns.levels) {
            let route = &input.routes[*route_indices
                .get(&level.route_id)
                .ok_or("native route is missing")?];
            if !route.units.is_zero() {
                let resource_row = *resource_rows
                    .get(&route.resource_id)
                    .ok_or("native shared resource is missing")?;
                rows[resource_row].coefficients[column] = route.units.clone();
            }
            rows[route_rows[&route.id]].coefficients[column] = Q::one();
        }
    }
    for (i, action) in input.declarations.iter().enumerate() {
        let column = declaration_columns[i];
        for entry in &action.pool_debits {
            let row = *pool_rows
                .get(&entry.pool_id)
                .ok_or("declared cash pool is missing")?;
            rows[row].coefficients[column] = rows[row].coefficients[column].add(&entry.amount);
        }
        for usage in &action.resource_uses {
            let route = &input.routes[*route_indices
                .get(&usage.route_id)
                .ok_or("declared resource route is missing")?];
            let quantity = route.units.mul(&usage.quantity);
            if !quantity.is_zero() {
                let row = *resource_rows
                    .get(&route.resource_id)
                    .ok_or("declared shared resource is missing")?;
                rows[row].coefficients[column] = rows[row].coefficients[column].add(&quantity);
            }
            if !usage.quantity.is_zero() {
                let row = route_rows[&route.id];
                rows[row].coefficients[column] =
                    rows[row].coefficients[column].add(&usage.quantity);
            }
        }
    }
    drop(pool_rows);
    drop(resource_rows);
    drop(route_rows);
    drop(route_indices);
    drop(reserved_route);
    drop(reserved_resource);
    drop(touched_routes);
    drop(touched_resources);
    for (order, columns) in input.orders.iter().zip(&order_columns) {
        let mut reserve = row(next, Q::zero(), format!("order-reserve:{}", order.id));
        reserve.coefficients[columns.reserve] = Q::one().neg();
        reserve.coefficients[columns.fee] = Q::one();
        for (level, &column) in order.levels.iter().zip(&columns.levels) {
            reserve.coefficients[column] = if matches!(order.side, Side::Buy) {
                level.price.clone()
            } else {
                order.terms.full_payout.sub(&level.price)
            };
        }
        rows.push(reserve);
        let mut rebate_rate = row(next, Q::zero(), format!("rebate-source:{}", order.id));
        rebate_rate.coefficients[columns.rebate] = Q::one();
        if let Some(r) = &order.terms.taker_rebate {
            rebate_rate.coefficients[columns.fee] = r.rate.neg();
            // A nonzero native order contains at least one least-fill unit. The rounding
            // envelope scales with that indicator relaxation, so idle cannot earn a rebate.
            let envelope = r
                .quantum
                .to_q()
                .over(exact::num::Sign::Pos, &order.terms.least_fill);
            for &column in &columns.levels {
                rebate_rate.coefficients[column] = envelope.neg();
            }
            let fee_quantum = match &order.terms.taker_fee {
                FeeSchedule::PerContract { quantum, .. }
                | FeeSchedule::Notional { quantum, .. }
                | FeeSchedule::Quadratic { quantum, .. }
                | FeeSchedule::QuadraticCumulative { quantum, .. }
                | FeeSchedule::MinTicketPerContract { quantum, .. }
                | FeeSchedule::MinTicketNotional { quantum, .. }
                | FeeSchedule::TieredNotional { quantum, .. }
                | FeeSchedule::CarryFinancing { quantum, .. } => Some(quantum),
                FeeSchedule::Zero
                | FeeSchedule::QuadraticAccumulator { .. }
                | FeeSchedule::FlatTicket { .. } => None,
            };
            if fee_quantum.is_some_and(|q| {
                matches!(
                    q.to_q()
                        .over(exact::num::Sign::Pos, &r.quantum)
                        .floored()
                        .part,
                    exact::num::Part::Whole
                )
            }) {
                // On a gross-fee grid refined by the rebate grid, rounding a fraction at most
                // one cannot exceed that gross fee. This is a constraint on all native orders,
                // retained in the relaxation, not a fabricated per-contract fee ceiling.
                let mut cap = row(next, Q::zero(), format!("rebate-gross-cap:{}", order.id));
                cap.coefficients[columns.rebate] = Q::one();
                cap.coefficients[columns.fee] = Q::one().neg();
                rows.push(cap);
            }
        }
        rows.push(rebate_rate);
    }
    for (i, action) in input.declarations.iter().enumerate() {
        let mut r = row(next, Q::one(), format!("occurrence:{}", action.id));
        r.coefficients[declaration_columns[i]] = Q::one();
        rows.push(r);
    }
    let factor_baseline: Vec<Q> = factor_ids
        .iter()
        .enumerate()
        .map(|(index, _)| {
            match input.factors.get(index) {
                Some(f) => f
                    .existing_cash_by_outcome
                    .as_ref()
                    .map_err(Clone::clone)?
                    .iter()
                    .cloned()
                    .reduce(|a, b| a.min(&b))
                    .ok_or_else(|| "native payout factor has no structural outcome".to_owned()),
                // A newly declared action factor carries no pre-existing native position.
                None => Ok(Q::zero()),
            }
        })
        .collect::<Result<Vec<_>, String>>()?;
    for (factor_index, id) in factor_ids.iter().enumerate() {
        let native = input.factors.get(factor_index);
        let declarations: Vec<(usize, &DeclaredAction)> = input
            .declarations
            .iter()
            .enumerate()
            .filter(|(_, a)| a.factor_id == *id)
            .collect();
        let outcomes = if let Some(f) = native {
            f.outcomes.len()
        } else {
            declarations[0].1.cash_by_outcome.len()
        };
        if declarations
            .iter()
            .any(|(_, a)| a.cash_by_outcome.len() != outcomes)
        {
            return Err("declared actions disagree on joint support rows".to_owned());
        }
        for world in 0..outcomes {
            let mut r = row(next, Q::zero(), format!("support:{id}:{world}"));
            let (positive, negative) = factor_columns[factor_index];
            r.coefficients[positive] = Q::one();
            r.coefficients[negative] = Q::one().neg();
            if let Some(f) = native {
                r.bound = f.existing_cash_by_outcome.as_ref().map_err(Clone::clone)?[world].clone();
                r.bound = r.bound.sub(&factor_baseline[factor_index]);
                for &order_index in &orders_by_factor[factor_index] {
                    let order = &input.orders[order_index];
                    let columns = &order_columns[order_index];
                    let payoff = &f.outcomes[world][order_payoffs[order_index].1];
                    let coefficient = if matches!(order.side, Side::Buy) {
                        payoff.neg()
                    } else {
                        payoff.clone()
                    };
                    for &column in &columns.levels {
                        r.coefficients[column] = coefficient.clone();
                    }
                }
            }
            for &(i, action) in &declarations {
                r.coefficients[declaration_columns[i]] = action.cash_by_outcome[world].neg();
            }
            rows.push(r);
        }
    }
    let columns = next + rows.len();
    let coefficient_count = rows.len()
        + rows
            .iter()
            .map(|r| r.coefficients.0.values().filter(|q| !q.is_zero()).count())
            .sum::<usize>();
    let mut coefficients = Vec::with_capacity(coefficient_count);
    let mut portfolio_b = Vec::with_capacity(rows.len());
    let mut row_labels = Vec::with_capacity(rows.len());
    for (i, r) in rows.into_iter().enumerate() {
        for (column, value) in r.coefficients.0 {
            if !value.is_zero() {
                coefficients.push(SparseCoefficient {
                    row: i,
                    column,
                    value,
                });
            }
        }
        coefficients.push(SparseCoefficient {
            row: i,
            column: next + i,
            value: Q::one(),
        });
        portfolio_b.push(r.bound);
        row_labels.push(r.label);
    }
    let portfolio_a = SparseMatrix {
        rows: row_labels.len(),
        columns,
        coefficients,
    };
    let mut cash_flow = vec![Q::zero(); columns];
    for (order, columns) in input.orders.iter().zip(&order_columns) {
        for (level, &column) in order.levels.iter().zip(&columns.levels) {
            cash_flow[column] = if matches!(order.side, Side::Buy) {
                level.price.neg()
            } else {
                level.price.clone()
            };
        }
        cash_flow[columns.fee] = Q::one().neg();
        cash_flow[columns.rebate] = Q::one();
    }
    for &(positive, negative) in &factor_columns {
        cash_flow[positive] = Q::one();
        cash_flow[negative] = Q::one().neg();
    }
    let base_cash = sum(input.pools.iter().map(|p| p.settlement_cash.clone()))
        .add(&sum(factor_baseline.iter().cloned()));
    let growth = SparseGrowthProblem {
        portfolio_a,
        portfolio_b,
        credal: ProjectedCredalDomain {
            a: vec![vec![Q::one()]],
            b: vec![Q::one()],
            projection: vec![vec![Q::one()]],
        },
        bankroll,
        base_cash: vec![base_cash],
        fixed_cost: vec![Q::zero()],
        cash_flow: vec![cash_flow],
        unit_cost: vec![vec![Q::zero(); columns]],
        continuation: vec![Q::zero()],
    };
    Ok(CompiledProblem {
        growth,
        order_columns,
        declaration_columns,
        factor_columns,
        factor_ids,
        factor_baseline,
        orders_by_factor,
        order_payoffs,
        row_labels,
        native_columns,
        discharged_capacity_rows,
        discharged_capacity_count,
    })
}

fn evaluate_order(order: &NativeOrder, quantity: &Q) -> Result<Option<SelectedOrder>, String> {
    if quantity.is_zero() {
        return Ok(None);
    }
    let mut remaining = quantity.clone();
    let mut fills = Vec::new();
    let mut route_uses = Vec::new();
    let mut limit = Q::zero();
    for level in &order.levels {
        let take = remaining.min(&level.capacity);
        if take.is_zero() {
            continue;
        }
        fills.push(FillTerm {
            qty: take.clone(),
            yes_price: level.price.clone(),
            outlay_price: if matches!(order.side, Side::Buy) {
                level.price.clone()
            } else {
                order.terms.full_payout.sub(&level.price)
            },
        });
        route_uses.push(RouteUse {
            route_id: level.route_id,
            quantity: take.clone(),
        });
        remaining = remaining.sub(&take);
        limit = level.price.clone();
    }
    if !remaining.is_zero() {
        return Err("native sweep exceeds current source depth".to_owned());
    }
    // A displayed or improved fill price can lie between legal limit ticks. The order must
    // still be expressible on its declared grid and reach every quoted fill in this sweep.
    limit = match order.side {
        Side::Buy => exact::amount::Rounding::Up.apply(&order.terms.price_tick, &limit),
        Side::Sell => exact::amount::Rounding::Down.apply(&order.terms.price_tick, &limit),
    };
    let fees = if matches!(order.terms.taker_fee, FeeSchedule::Zero) {
        vec![Q::zero(); fills.len()]
    } else {
        match &order.terms.order_fold {
            OrderFeeFoldSpec::CumulativeCap {
                rounding,
                quantum,
                empirical_buy_per_price_level,
            } => opt(
                eval_cumulative_cap_order_fees(
                    &order.terms.taker_rate,
                    *rounding,
                    quantum,
                    matches!(order.side, Side::Buy) && *empirical_buy_per_price_level,
                    &fills,
                    &order.terms.full_payout,
                ),
                "source order fee fold failed",
            )?,
            OrderFeeFoldSpec::FeeAccumulator => {
                let (rounding, quantum) = order
                    .terms
                    .taker_trade_rounding
                    .as_ref()
                    .ok_or("trade rounding source missing")?;
                opt(
                    eval_accumulator_order_fees(
                        &order.terms.taker_rate,
                        *rounding,
                        quantum,
                        &order.terms.balance_grid,
                        &fills,
                        &order.terms.full_payout,
                    ),
                    "source order accumulator failed",
                )?
            }
            OrderFeeFoldSpec::PerFill => {
                if let FeeSchedule::FlatTicket { fee } = &order.terms.taker_fee {
                    vec![fee.clone()]
                } else {
                    fills
                        .iter()
                        .map(|f| {
                            opt(
                                fill_fee(
                                    &order.terms.taker_fee,
                                    &f.qty,
                                    &f.yes_price,
                                    &order.terms.full_payout,
                                ),
                                "source fill fee failed",
                            )
                        })
                        .collect::<Result<Vec<_>, _>>()?
                }
            }
        }
    };
    let gross_fee = sum(fees);
    let rebate = if let Some(rebate) = &order.terms.taker_rebate {
        opt(
            eval_rebate(&gross_fee, &rebate.rate, rebate.rounding, &rebate.quantum),
            "source rebate failed",
        )?
    } else {
        Q::zero()
    };
    let spec = OrderSpec {
        side: order.side,
        quantity: quantity.clone(),
        limit: limit.clone(),
        least_fill: order.terms.least_fill.clone(),
        price_tick: order.terms.price_tick.clone(),
    };
    let worst_debit = opt(
        binary_order_debit(
            &spec,
            &order.terms.full_payout,
            std::slice::from_ref(&order.terms.taker_fee),
            &order.terms.balance_grid,
        ),
        "native order debit rejected",
    )?;
    let quoted_outlay = sum(fills.iter().map(|f| f.qty.mul(&f.outlay_price)));
    let fee_and_slippage_bound = worst_debit.sub(&quoted_outlay).max(&gross_fee);
    Ok(Some(SelectedOrder {
        id: order.id.clone(),
        origin: order.origin.clone(),
        account: order.account.clone(),
        listing: order.listing.clone(),
        side: order.side,
        context: order.context.clone(),
        term_query: order.term_query.clone(),
        quantity: quantity.clone(),
        limit_price: limit,
        gross_fee,
        rebate,
        fee_and_slippage_bound,
        worst_debit,
        route_uses,
        provenance: order.provenance.clone(),
    }))
}

fn executable_candidate(
    input: &EconomicInput,
    problem: &CompiledProblem,
    quantities: &[Q],
    declared: &[bool],
) -> Result<(Vec<Q>, Vec<SelectedOrder>), String> {
    let mut candidate = vec![Q::zero(); problem.growth.cash_flow[0].len()];
    let mut selected = Vec::new();
    for ((order, columns), quantity) in input
        .orders
        .iter()
        .zip(&problem.order_columns)
        .zip(quantities)
    {
        let Some(actual) = evaluate_order(order, quantity)? else {
            continue;
        };
        for (level, &column) in order.levels.iter().zip(&columns.levels) {
            candidate[column] =
                exact::liquidity::route_quantity(&actual.route_uses, level.route_id);
        }
        candidate[columns.fee] = actual.fee_and_slippage_bound.clone();
        // Arrears are displayed at their exact source-declared value for the quoted sweep.
        // Until the actual fee base is known, the executable lower witness funds gross and
        // takes no credit for a rebate that has not yet become a keeper posting.
        candidate[columns.rebate] = Q::zero();
        candidate[columns.reserve] = actual.worst_debit.clone();
        selected.push(actual);
    }
    for (i, &selected) in declared.iter().enumerate() {
        if selected {
            candidate[problem.declaration_columns[i]] = Q::one();
        }
    }
    for (factor_index, id) in problem.factor_ids.iter().enumerate() {
        let native = input.factors.get(factor_index);
        let declarations: Vec<(usize, &DeclaredAction)> = input
            .declarations
            .iter()
            .enumerate()
            .filter(|(_, a)| a.factor_id == *id)
            .collect();
        let outcomes = match native {
            Some(f) => f.outcomes.len(),
            None => declarations
                .first()
                .ok_or("declared payout factor has no action")?
                .1
                .cash_by_outcome
                .len(),
        };
        let mut worst = None;
        for world in 0..outcomes {
            let mut payoff = Q::zero();
            if let Some(f) = native {
                payoff = f.existing_cash_by_outcome.as_ref().map_err(Clone::clone)?[world].clone();
                for &i in &problem.orders_by_factor[factor_index] {
                    let order = &input.orders[i];
                    {
                        let delta =
                            quantities[i].mul(&f.outcomes[world][problem.order_payoffs[i].1]);
                        payoff = if matches!(order.side, Side::Buy) {
                            payoff.add(&delta)
                        } else {
                            payoff.sub(&delta)
                        };
                    }
                }
            }
            for &(i, action) in &declarations {
                if declared[i] {
                    payoff = payoff.add(&action.cash_by_outcome[world]);
                }
            }
            if worst.as_ref().is_none_or(|v| q_lt(&payoff, v)) {
                worst = Some(payoff);
            }
        }
        let worst = worst
            .ok_or("empty hard payoff support")?
            .sub(&problem.factor_baseline[factor_index]);
        let (positive, negative) = problem.factor_columns[factor_index];
        if worst.is_negative() {
            candidate[negative] = worst.neg();
        } else {
            candidate[positive] = worst;
        }
    }
    let native_use = opt(
        sparse_matrix_vector(&problem.growth.portfolio_a, &candidate),
        "native candidate and sparse constraint dimensions disagree",
    )?;
    for (i, (bound, used)) in problem
        .growth
        .portfolio_b
        .iter()
        .zip(native_use)
        .enumerate()
    {
        candidate[problem.native_columns + i] = bound.sub(&used);
    }
    Ok((candidate, selected))
}

/// One decision path for native takes and source-declared acts, with independent growth,
/// funding, shared-capacity and (when supplied) persistent-policy checks.
fn verify_used_liquidity(
    input: &EconomicInput,
    proposed: &[RouteUse],
) -> Result<Vec<(u64, Q)>, String> {
    Ok(checked(view::liquidity::check_inventory_uses(
        &input.resources,
        &input.routes,
        &input.reserved,
        proposed,
    ))?
    .resource_used)
}

struct NativePlanSelection {
    action: usize,
    orders: Vec<SelectedOrder>,
    declarations: Vec<String>,
    funding: Vec<(u64, Q)>,
    resource_used: Vec<(u64, Q)>,
}

/// Re-evaluate a complete current-state plan from the actual native inputs. This establishes
/// execution quantities, price/fee/debit bounds and shared capacities. It does not establish
/// that caller-supplied policy cash paths, clocks or probability laws came from the sources.
/// That separate semantic correspondence belongs to the source compiler, not this lookup.
fn current_policy_plan(
    input: &EconomicInput,
    policy: &DeclaredPolicy,
    action: usize,
) -> Result<NativePlanSelection, String> {
    if !input.reservation_coverage_complete {
        return Err(
            "current policy plans require complete outstanding-order reservations".to_owned(),
        );
    }
    let model_action = policy
        .model
        .actions
        .get(action)
        .ok_or("sampled policy action is absent")?;
    if model_action.from_state != policy.initial_state {
        return Err("sampled action is not in the current information state".to_owned());
    }
    let plan = policy
        .plans
        .iter()
        .find(|plan| plan.binding.action == action)
        .ok_or("sampled policy action has no native joint plan")?;
    if plan.acts.len() != plan.binding.legs.len() {
        return Err("native joint plan does not account for every certified act".to_owned());
    }
    let mut acts = BTreeSet::new();
    let mut native_ids = BTreeSet::new();
    let mut orders = Vec::new();
    let mut declarations = Vec::new();
    for act in &plan.acts {
        if !acts.insert(act.act_id) || !native_ids.insert(&act.native_id) {
            return Err("native joint plan duplicates an act".to_owned());
        }
        let leg = plan
            .binding
            .legs
            .iter()
            .find(|leg| leg.act_id == act.act_id)
            .ok_or("native act is absent from the policy posting binding")?;
        let source_orders: Vec<_> = input
            .orders
            .iter()
            .filter(|order| order.id == act.native_id)
            .collect();
        let source_declarations: Vec<_> = input
            .declarations
            .iter()
            .filter(|decl| decl.id == act.native_id)
            .collect();
        match (source_orders.as_slice(), source_declarations.as_slice()) {
            ([source], []) => {
                if let Some(continuation) = &input.continuation {
                    continuation.binds_order(input.cut, source)?;
                }
                if !act.quantity.is_positive()
                    || on_grid(&act.quantity, &source.terms.least_fill) != act.quantity
                {
                    return Err(
                        "native policy order quantity is not on its source-declared grid"
                            .to_owned(),
                    );
                }
                let order = evaluate_order(source, &act.quantity)?
                    .ok_or("native policy order has no executable quantity")?;
                let debits = vec![CertPoolEntry {
                    pool_id: source.pool_id,
                    amount: order.worst_debit.clone(),
                }];
                if leg.route_uses != order.route_uses || leg.pool_debits != debits {
                    return Err(
                        "policy plan funding or routes differ from the current native order"
                            .to_owned(),
                    );
                }
                orders.push(order);
            }
            ([], [source]) => {
                if act.quantity != Q::one()
                    || leg.route_uses != source.resource_uses
                    || leg.pool_debits != source.pool_debits
                {
                    return Err(
                        "policy plan differs from its complete indivisible native occurrence"
                            .to_owned(),
                    );
                }
                declarations.push(source.id.clone());
            }
            _ => {
                return Err(
                    "native policy act does not identify exactly one current source act".to_owned(),
                );
            }
        }
    }
    let pools: Vec<_> = input
        .pools
        .iter()
        .map(|pool| CertPoolBalance {
            pool_id: pool.id,
            cash: pool.cash.clone(),
            existing_encumbrance: pool.encumbrance.clone(),
        })
        .collect();
    checked(check_policy_plan_funding(&plan.binding, &pools))?;
    let liquidity = checked(check_policy_plan_liquidity(
        &plan.binding,
        &input.resources,
        &input.routes,
        &input.reserved,
    ))?;
    let funding = input
        .pools
        .iter()
        .map(|pool| {
            (
                pool.id,
                sum(plan
                    .binding
                    .legs
                    .iter()
                    .flat_map(|leg| leg.pool_debits.iter())
                    .filter(|debit| debit.pool_id == pool.id)
                    .map(|debit| debit.amount.clone())),
            )
        })
        .collect();
    Ok(NativePlanSelection {
        action,
        orders,
        declarations,
        funding,
        resource_used: input
            .resources
            .iter()
            .zip(liquidity.resource_used)
            .map(|(resource, used)| (resource.id, used))
            .collect(),
    })
}

fn check_current_policy_state(input: &EconomicInput, policy: &DeclaredPolicy) -> Result<Q, String> {
    // Unit IDs are assigned by canonical source asset identity, independently of the
    // optimizer/model's chosen numeric IDs. This is indexing, not a numeraire valuation.
    let assets: BTreeSet<_> = input
        .pools
        .iter()
        .map(|pool| scoped_key(pool.asset.id()))
        .collect();
    let units: BTreeMap<_, _> = assets
        .into_iter()
        .enumerate()
        .map(|(index, asset)| {
            Ok((
                asset,
                u64::try_from(index + 1).map_err(|_| "native currency identity exceeds u64")?,
            ))
        })
        .collect::<Result<_, String>>()?;
    let pools: Vec<_> = input
        .pools
        .iter()
        .map(|pool| CertPoolBalance {
            pool_id: pool.id,
            cash: pool.settlement_cash.clone(),
            existing_encumbrance: pool.encumbrance.clone(),
        })
        .collect();
    let unit_ids: Vec<_> = input
        .pools
        .iter()
        .map(|pool| units[&scoped_key(pool.asset.id())])
        .collect();
    checked(exact::policy_initial::check_policy_initial_state(
        &policy.model,
        policy.initial_state,
        &pools,
        &unit_ids,
    ))
}

fn check_declared_policy(
    input: &EconomicInput,
    policy: &DeclaredPolicy,
) -> Result<(CertifiedPolicySolution, Option<NativePlanSelection>), String> {
    let bindings: Vec<_> = policy
        .plans
        .iter()
        .map(|plan| plan.binding.clone())
        .collect();
    checked(check_policy_bindings(&policy.model, &bindings))?;
    check_current_policy_state(input, policy)?;
    let solution = solve_certified_policy(&policy.model, policy.log_terms, &policy.maximum_gap)
        .map_err(|error| error.to_string())?;
    // Validate each currently available complete alternative separately. Two randomized
    // alternatives may each consume the same capacity; they must never be unioned here.
    for (action, row) in policy.model.actions.iter().enumerate() {
        if row.from_state == policy.initial_state {
            current_policy_plan(input, policy, action)?;
        }
    }
    let selected = match &policy.entropy {
        None => None,
        Some(receipt) => {
            let context = PolicyEntropyContext::new(
                input.cut,
                &policy_model_json(policy),
                &solution.witness.action_probability,
                policy.initial_state,
            )?;
            let selected = receipt.verify(
                &policy.model,
                &solution.witness.action_probability,
                &context,
            )?;
            Some(current_policy_plan(input, policy, selected.action)?)
        }
    };
    Ok((solution, selected))
}

/// Choose one complete plan for a source-compiled policy. This prepares a reviewable decision;
/// it performs no submission and grants no order authority. Persistence must precede dispatch.
pub fn sample_policy(input: &mut EconomicInput, tape_dir: &std::path::Path) -> Result<(), String> {
    if input.continuation.is_none() {
        return Err("policy entropy requires the production source compilation".to_owned());
    }
    if input.policy.is_none() {
        if input.source_entropy.is_some() {
            return Err("the native policy already has its durable choice".to_owned());
        }
        let policy = source_policy::compiled(input)?;
        input.source_entropy = Some(policy.sample(tape_dir)?);
        return Ok(());
    }
    let policy = input
        .policy
        .as_ref()
        .ok_or("source compilation has no continuing policy")?;
    if policy.entropy.is_some() {
        return Err(
            "the policy already has a recorded choice; it must not be sampled again".to_owned(),
        );
    }
    let (solution, _) = check_declared_policy(input, policy)?;
    let context = PolicyEntropyContext::new(
        input.cut,
        &policy_model_json(policy),
        &solution.witness.action_probability,
        policy.initial_state,
    )?;
    let (receipt, _) = crate::policy_entropy::sample(
        &policy.model,
        &solution.witness.action_probability,
        context,
        tape_dir,
    )?;
    input
        .policy
        .as_mut()
        .ok_or("source policy disappeared before recording entropy")?
        .entropy = Some(receipt);
    Ok(())
}

/// Replay supplies only the retained entropy, never a replacement model, plan or witness.
/// `check_declared_policy` reconstructs the expected identity and verifies the complete prefix.
pub(crate) fn restore_policy_entropy(
    input: &mut EconomicInput,
    receipt: PolicyEntropyReceipt,
) -> Result<(), String> {
    if input.continuation.is_none() {
        return Err("policy replay requires the production source compilation".to_owned());
    }
    if input.policy.is_none() {
        if input.source_entropy.is_some() {
            return Err("source compilation unexpectedly supplied replay entropy".to_owned());
        }
        let policy = source_policy::compiled(input)?;
        policy.selected(input, &receipt)?;
        input.source_entropy = Some(receipt);
        return Ok(());
    }
    let policy = input
        .policy
        .as_mut()
        .ok_or("recorded entropy has no source-compiled policy")?;
    if policy.entropy.is_some() {
        return Err("source compilation unexpectedly supplied replay entropy".to_owned());
    }
    policy.entropy = Some(receipt);
    Ok(())
}

pub fn decide_input(input: &EconomicInput) -> EconomicDecision {
    if input.continuation.is_some() {
        let mut decision = initial_decision(input);
        if input.policy.is_some() {
            decision.failure =
                Some("a numerical study cannot replace the private source continuation".to_owned());
            return decision;
        }
        match source_policy::compiled(input) {
            Ok(policy) => {
                if let Some(receipt) = &input.source_entropy {
                    match policy.selected(input, receipt) {
                        Ok(selection) => {
                            decision.policy_selection = Some(selection.action);
                            decision.selected = selection.orders;
                            decision.selected_declarations = selection.declarations;
                            decision.funding = selection.funding;
                            decision.resource_used = selection.resource_used;
                            decision.policy_entropy = Some(receipt.clone());
                        }
                        Err(reason) => decision.failure = Some(reason),
                    }
                }
                decision.source_policy = Some(policy);
            }
            Err(reason) => {
                decision.input_identity["native_policy_construction"] = json!({"error":reason});
                decision.failure = Some(reason);
            }
        }
        return decision;
    }
    decide_static_input(input)
}

fn decide_static_input(input: &EconomicInput) -> EconomicDecision {
    let assets: BTreeMap<_, _> = input
        .pools
        .iter()
        .map(|p| (scoped_key(p.asset.id()), p.asset.clone()))
        .collect();
    if assets.len() <= 1 {
        return decide_currency_input(input);
    }
    let mut decision = initial_decision(input);
    decision.admission_reasons.push("whole-bankroll growth requires source-bound conversion and capital-release paths across native currencies".to_owned());
    obligation(
        &mut decision.obligations,
        "whole-bankroll-numeraire",
        "source-declared executable conversion, funding, fees and release for every native asset",
        json!({"assets":assets.values().map(|a|name(a.id())).collect::<Vec<_>>(),"brackets":"separate native-currency static problems; no sum of their log-growth bounds"}),
    );
    let mut proposed = Vec::new();
    for asset in assets.values() {
        let pools: Vec<_> = input
            .pools
            .iter()
            .filter(|p| p.asset == *asset)
            .cloned()
            .collect();
        let pool_ids: BTreeSet<_> = pools.iter().map(|p| p.id).collect();
        let factor_map: BTreeMap<_, _> = input
            .factors
            .iter()
            .enumerate()
            .filter(|(_, f)| f.asset == *asset)
            .enumerate()
            .map(|(new, (old, _))| (old, new))
            .collect();
        let mut orders = Vec::new();
        for order in input
            .orders
            .iter()
            .filter(|o| pool_ids.contains(&o.pool_id))
        {
            orders.push(order.clone());
        }
        let mut declarations = Vec::new();
        for action in &input.declarations {
            let used_pools: BTreeSet<_> = action
                .pool_debits
                .iter()
                .map(|p| p.pool_id)
                .chain(action.cash_paths.iter().flatten().map(|p| p.pool_id))
                .collect();
            if !used_pools.is_empty() && used_pools.iter().all(|p| pool_ids.contains(p)) {
                declarations.push(action.clone());
            }
        }
        let mut reserved = input.reserved.clone();
        reserved.extend(proposed.iter().cloned());
        let native = EconomicInput {
            cut: input.cut,
            identity: json!({"native_currency":name(asset.id()),"pool_ids":pool_ids,
                "orders":orders.iter().map(|o|&o.id).collect::<Vec<_>>(),
                "factor_ids":factor_map.keys().map(|i|&input.factors[*i].id).collect::<Vec<_>>(),
                "allocation_condition":{"earlier_native_currency_uses":proposed.iter().map(|u:&RouteUse|json!({"route_id":u.route_id,"quantity":qs(&u.quantity)})).collect::<Vec<_>>(),
                    "meaning":"bounds conditional on retaining these earlier currency allocations; no cross-currency objective is asserted"}}),
            pools,
            orders,
            factors: factor_map
                .keys()
                .map(|i| input.factors[*i].clone())
                .collect(),
            resources: input.resources.clone(),
            routes: input.routes.clone(),
            reserved,
            obligations: Vec::new(),
            declarations,
            policy: None,
            source_entropy: None,
            continuation: input.continuation.clone(),
            authorized_loss_room: if input.authorized_loss_asset.as_ref() == Some(asset) {
                input.authorized_loss_room.clone()
            } else {
                None
            },
            authorized_loss_asset: input.authorized_loss_asset.clone(),
            reservation_coverage_complete: input.reservation_coverage_complete,
        };
        let result = decide_currency_input(&native);
        for order in &result.selected {
            proposed.extend(order.route_uses.iter().cloned());
        }
        for id in &result.selected_declarations {
            if let Some(action) = input.declarations.iter().find(|a| a.id == *id) {
                proposed.extend(action.resource_uses.iter().cloned());
            }
        }
        decision.selected.extend(result.selected.iter().cloned());
        decision
            .selected_declarations
            .extend(result.selected_declarations.iter().cloned());
        decision.funding.extend(result.funding.iter().cloned());
        decision
            .pool_shadow_prices
            .extend(result.pool_shadow_prices.iter().cloned());
        decision.currency_results.push(result);
    }
    match verify_used_liquidity(input, &proposed) {
        Ok(used) => decision.resource_used = used,
        Err(reason) => decision.failure = Some(reason),
    }
    let currency_identities = decision
        .currency_results
        .iter_mut()
        .enumerate()
        .map(|(index, result)| {
            let complete = std::mem::replace(&mut result.input_identity, Value::Null);
            // One full source/model identity lives in the parent table. Child results retain
            // the display coordinates and an exact table reference, rather than duplicating
            // every sparse coefficient and discharged capacity before serialization.
            result.input_identity = json!({
                "native_currency":complete.get("native_currency"),
                "native_domain":complete.get("native_domain"),
                "input_identity_ref":format!("/input_identity/native_currency_problems/{index}")
            });
            if let Some(problem) = complete.get("growth_problem") {
                result.input_identity["growth_problem"] = json!({
                    "matrix_rows":problem["matrix_rows"],
                    "matrix_columns":problem["matrix_columns"],
                    "nonzeros":problem["nonzeros"]});
            }
            complete
        })
        .collect();
    decision.input_identity["native_currency_problems"] = Value::Array(currency_identities);
    if let Some(policy) = &input.policy {
        match check_declared_policy(input, policy) {
            Ok((solution, selected)) => {
                decision.policy = Some(solution);
                decision.policy_evidence = policy.evidence.clone();
                decision.selected.clear();
                decision.selected_declarations.clear();
                if let Some(selected) = selected {
                    decision.policy_selection = Some(selected.action);
                    decision.selected = selected.orders;
                    decision.selected_declarations = selected.declarations;
                    decision.funding = selected.funding;
                    decision.resource_used = selected.resource_used;
                } else {
                    decision.funding = input
                        .pools
                        .iter()
                        .map(|pool| (pool.id, Q::zero()))
                        .collect();
                    match verify_used_liquidity(input, &[]) {
                        Ok(used) => decision.resource_used = used,
                        Err(reason) => decision.failure = Some(reason),
                    }
                    decision.admission_reasons.push("shadow policy retains its distribution without a recorded native-plan choice".to_owned());
                }
                decision.admission_reasons.push("native plan and numerical policy correspondence do not establish source-complete execution, cash-release and persistent-law semantics".to_owned());
            }
            Err(reason) => decision.failure = Some(reason),
        }
    }
    decision
}

/// Consume a fresh compilation without retaining a second copy of its source graph while the
/// global solve runs. The immutable-input API remains available for callers doing model studies.
pub fn decide_input_owned(mut input: EconomicInput) -> EconomicDecision {
    let profile = EconomicProfile::new();
    profile.mark("decision_owned_begin");
    let source = std::mem::replace(&mut input.identity, json!({}));
    let mut obligations = std::mem::take(&mut input.obligations);
    let mut decision = decide_input(&input);
    obligations.append(&mut decision.obligations);
    decision.obligations = obligations;
    let derived = std::mem::replace(&mut decision.input_identity, Value::Null);
    decision.input_identity = match (source, derived) {
        (Value::Object(mut source), Value::Object(derived)) => {
            source.extend(derived);
            Value::Object(source)
        }
        (source, derived) => json!({"source":source,"derived":derived}),
    };
    profile.mark(&format!(
        "decision_owned_complete_currencies_{}_portfolios_{}_selected_{}_failures_{}",
        decision.currency_results.len(),
        usize::from(decision.portfolio.is_some())
            + decision
                .currency_results
                .iter()
                .filter(|result| result.portfolio.is_some())
                .count(),
        decision.selected.len(),
        usize::from(decision.failure.is_some())
            + decision
                .currency_results
                .iter()
                .filter(|result| result.failure.is_some())
                .count()
    ));
    decision
}

fn initial_decision(input: &EconomicInput) -> EconomicDecision {
    let holding_basis_conditional = input.factors.iter().any(|factor| {
        factor.existing_cash_by_outcome.is_err()
            || factor.authority.iter().any(|source| {
                source.get("unresolved_holding_basis").is_some_and(|basis| {
                    basis.as_array().is_some_and(|records| !records.is_empty())
                })
            })
    });
    let mut decision = EconomicDecision {
        cut: input.cut,
        input_identity: input.identity.clone(),
        selected: Vec::new(),
        selected_declarations: Vec::new(),
        portfolio: None,
        policy: None,
        policy_selection: None,
        policy_entropy: input
            .policy
            .as_ref()
            .and_then(|policy| policy.entropy.clone()),
        pool_shadow_prices: Vec::new(),
        resource_used: Vec::new(),
        funding: Vec::new(),
        admitted: false,
        partial_fill_floor: None,
        policy_evidence: Vec::new(),
        admission_reasons: Vec::new(),
        obligations: input.obligations.clone(),
        failure: None,
        currency_results: Vec::new(),
        admission: None,
        commitment: None,
        source_policy: None,
        source_continuation: input.continuation.is_some(),
    };
    if input
        .pools
        .iter()
        .any(|pool| pool.capital_identity.is_none())
    {
        decision.admission_reasons.push("recorded account attestations lack source-bound capital-environment correspondence; they are not an established live bankroll".to_owned());
    }
    if holding_basis_conditional {
        decision.admission_reasons.push("remaining position cash requires its source-defined payoff and current native quantity correspondence".to_owned());
    }
    decision.input_identity["declared_actions"] = json!(input.declarations.iter().map(|a|json!({
        "id":a.id,"kind":a.kind,"factor_id":a.factor_id,
        "pool_debits":a.pool_debits.iter().map(|p|json!({"pool_id":p.pool_id,"amount":qs(&p.amount)})).collect::<Vec<_>>(),
        "resource_uses":a.resource_uses.iter().map(|r|json!({"route_id":r.route_id,"quantity":qs(&r.quantity)})).collect::<Vec<_>>(),
        "cash_by_outcome":a.cash_by_outcome.iter().map(qs).collect::<Vec<_>>(),
        "cash_paths":a.cash_paths.iter().map(|paths|paths.iter().map(|p|json!({"pool_id":p.pool_id,"path":cash_path_json(&p.path)})).collect::<Vec<_>>()).collect::<Vec<_>>(),
        "evidence":a.evidence
    })).collect::<Vec<_>>());
    decision.input_identity["policy_model"] = match &input.policy {
        Some(policy) => policy_model_json(policy),
        None => Value::Null,
    };
    decision.input_identity["native_domain"] = json!({"pools":input.pools.len(),"orders":input.orders.len(),"factors":input.factors.len(),"resources":input.resources.len(),"routes":input.routes.len(),
        "declared_actions":input.declarations.len(),"probability_family":"full simplex on declared native support", "normalization":"current keeper total cash in this native currency; no net-liquidation proxy",
        "capital_domain":"recorded account attestations; no production/simulation identity or live-bankroll aggregate is inferred",
        "holding_basis_conditional":holding_basis_conditional,
        "holding_interpretation":"each original account position is valued by its source cash expression; settlement cash and collateral release remain separate"});
    if let Some(pool) = input.pools.first() {
        if input.pools.iter().all(|p| p.asset == pool.asset) {
            decision.input_identity["native_currency"] = name(pool.asset.id());
        }
    }
    decision
}

fn decide_currency_input(input: &EconomicInput) -> EconomicDecision {
    let profile = EconomicProfile::new();
    profile.mark("currency_decision_begin");
    let mut decision = initial_decision(input);
    // A genuinely empty wallet is a valid funding state. log(W'/W) has no value at W=0;
    // inventing a one-unit bankroll would manufacture a rate and treating zero as a corrupt
    // positive rational would lose the source-defined currency and its conversion candidates.
    if !input.pools.is_empty()
        && input.pools.iter().all(|pool| {
            pool.reference_cash.is_zero()
                && pool.settlement_cash.is_zero()
                && pool.cash.is_zero()
                && pool.encumbrance.is_zero()
        })
    {
        match verify_used_liquidity(input, &[]) {
            Ok(used) => decision.resource_used = used,
            Err(reason) => decision.failure = Some(reason),
        }
        let pools: Vec<_> = input
            .pools
            .iter()
            .map(|pool| CertPoolBalance {
                pool_id: pool.id,
                cash: pool.cash.clone(),
                existing_encumbrance: pool.encumbrance.clone(),
            })
            .collect();
        if let Err(reason) = checked(check_pool_funding(&pools, &[], &[])) {
            decision.failure = Some(reason);
        }
        decision.funding = input
            .pools
            .iter()
            .map(|pool| (pool.id, Q::zero()))
            .collect();
        decision.partial_fill_floor = Some(Q::zero());
        decision.input_identity["capital_state"] = json!({
            "native_cash":"0",
            "cash_funding":"no native cash is available for a debit",
            "compound_log_growth":null,
            "reason":"the observed reference cash is zero",
            "existing_positions":input.factors.iter().any(|factor| factor.holdings.iter().any(|q| !q.is_zero())),
            "native_order_candidates":input.orders.len(),
            "source_declared_candidates":input.declarations.len()
        });
        decision.admission_reasons.push(
            "zero native reference cash has no defined compound-log normalization; conversion and cash-release acts require the joint funded source policy".to_owned(),
        );
        return decision;
    }
    let result = (|| -> Result<(), String> {
        verify_used_liquidity(input, &[])?;
        let policy_proposal = input
            .policy
            .as_ref()
            .map(|policy| check_declared_policy(input, policy))
            .transpose()?;
        let policy_selection = policy_proposal
            .as_ref()
            .and_then(|(_, selected)| selected.as_ref());
        let problem = compile_problem(input)?;
        profile.mark(&format!(
            "sparse_problem_rows_{}_columns_{}_nnz_{}",
            problem.growth.portfolio_a.rows,
            problem.growth.portfolio_a.columns,
            problem.growth.portfolio_a.coefficients.len()
        ));
        // Persist the complete numerical problem as well as native source identity. A changed
        // interpretation, holding, reserve, fee parameter or support row invalidates reuse even
        // if a buggy producer repeats a native sequence number.
        decision.input_identity["growth_problem"] = json!({
            "matrix_rows":problem.growth.portfolio_a.rows,"matrix_columns":problem.growth.portfolio_a.columns,
            "nonzeros":problem.growth.portfolio_a.coefficients.len(),
            "discharged_capacity_rows":{"encoding":"kind_colon_id_comma_remaining_rational_lines_v1","count":problem.discharged_capacity_count,"entries":problem.discharged_capacity_rows,
                "verifier":"exact::sparse::check_sparse_primal, zero equality rows and all remaining capacities as nonnegative primal coordinates"},
            "a":identity::matrix(&problem.growth.portfolio_a),
            "b":identity::vector(&problem.growth.portfolio_b),
            "bankroll":qs(&problem.growth.bankroll.to_q()),"base_cash":identity::vector(&problem.growth.base_cash),
            "cash_flow":identity::rows(&problem.growth.cash_flow),
            "fixed_cost":identity::vector(&problem.growth.fixed_cost),
            "unit_cost":identity::rows(&problem.growth.unit_cost),
            "continuation":identity::vector(&problem.growth.continuation),
            "credal":{"a":identity::rows(&problem.growth.credal.a),"b":identity::vector(&problem.growth.credal.b),"projection":identity::rows(&problem.growth.credal.projection)},
            "rows":problem.row_labels});
        let proposal = solve_static_portfolio(&problem.growth, problem.native_columns)
            .map_err(|e| e.to_string())?;
        profile.mark(&format!(
            "sparse_simplex_checked_pivots_{}",
            proposal.pivots
        ));
        let mut quantities = Vec::new();
        for (order, columns) in input.orders.iter().zip(&problem.order_columns) {
            let total = sum(columns.levels.iter().map(|&c| proposal.primal[c].clone()));
            quantities.push(if input.policy.is_some() {
                match policy_selection
                    .and_then(|plan| plan.orders.iter().find(|selected| selected.id == order.id))
                {
                    Some(selected) => selected.quantity.clone(),
                    // A checked complete plan omits acts it does not execute. An unsampled
                    // shadow distribution likewise submits no order.
                    None => Q::zero(),
                }
            } else if input.reservation_coverage_complete {
                on_grid(&total, &order.terms.least_fill)
            } else {
                Q::zero()
            });
        }
        // A native listing cannot simultaneously cross its own two sides. Netting proposed
        // exposure precedes sweeping and fee evaluation, so wash trades never earn a floor.
        let mut directions: BTreeMap<(String, NameKey), (Vec<usize>, Vec<usize>)> = BTreeMap::new();
        for (index, order) in input.orders.iter().enumerate() {
            let entry = directions
                .entry((order.origin.clone(), scoped_key(order.listing.id())))
                .or_default();
            if matches!(order.side, Side::Buy) {
                entry.0.push(index);
            } else {
                entry.1.push(index);
            }
        }
        for (_, (buys, sells)) in directions {
            let (mut buy, mut sell) = (0, 0);
            while buy < buys.len() && sell < sells.len() {
                let (left, right) = (buys[buy], sells[sell]);
                let crossed = quantities[left].min(&quantities[right]);
                if policy_selection.is_some() && !crossed.is_zero() {
                    return Err("sampled native policy plan contains opposing immediate orders on one listing".to_owned());
                }
                quantities[left] = quantities[left].sub(&crossed);
                quantities[right] = quantities[right].sub(&crossed);
                if quantities[left].is_zero() {
                    buy += 1;
                }
                if quantities[right].is_zero() {
                    sell += 1;
                }
            }
        }
        for (quantity, order) in quantities.iter_mut().zip(&input.orders) {
            *quantity = on_grid(quantity, &order.terms.least_fill);
        }
        let mut declared: Vec<bool> = problem
            .declaration_columns
            .iter()
            .enumerate()
            .map(|(index, &c)| {
                if input.policy.is_some() {
                    policy_selection.is_some_and(|plan| {
                        plan.declarations.contains(&input.declarations[index].id)
                    })
                } else {
                    input.reservation_coverage_complete && !q_lt(&proposal.primal[c], &Q::one())
                }
            })
            .collect();
        // Exact fee rounding and canonical sweeps can tighten the relaxation. Remove a native
        // grid unit from an offending row until the candidate is feasible; there is no scope,
        // leg, world or iteration cutoff. The unchanged checked upper reports all lost capacity.
        let (candidate, selected) = loop {
            let (candidate, selected) =
                executable_candidate(input, &problem, &quantities, &declared)?;
            let violated = problem
                .row_labels
                .iter()
                .enumerate()
                .find(|(i, _)| candidate[problem.native_columns + *i].is_negative());
            if let Some((row, label)) = violated {
                if policy_selection.is_some() {
                    return Err(format!(
                        "sampled native policy plan violates its current source constraint: {label}"
                    ));
                }
                let mut reduced = false;
                for (i, columns) in problem.order_columns.iter().enumerate().rev() {
                    if !quantities[i].is_zero()
                        && (problem.coefficient(row, columns.reserve).is_positive()
                            || problem.coefficient(row, columns.fee).is_positive()
                            || columns
                                .levels
                                .iter()
                                .any(|&c| !problem.coefficient(row, c).is_zero()))
                    {
                        quantities[i] = quantities[i]
                            .sub(&input.orders[i].terms.least_fill.to_q())
                            .max(&Q::zero());
                        reduced = true;
                        break;
                    }
                }
                if !reduced {
                    for (i, &column) in problem.declaration_columns.iter().enumerate().rev() {
                        if declared[i] && problem.coefficient(row, column).is_positive() {
                            declared[i] = false;
                            reduced = true;
                            break;
                        }
                    }
                }
                if !reduced {
                    return Err(format!("native funding/support infeasible: {label}"));
                }
                continue;
            }
            checked(check_sparse_primal(
                &problem.growth.portfolio_a,
                &problem.growth.portfolio_b,
                &candidate,
            ))?;
            break (candidate, selected);
        };
        let certificate = certify_static_portfolio(&problem.growth, &candidate, &proposal, 12)
            .map_err(|e| e.to_string())?;
        let mut proposed: Vec<RouteUse> =
            selected.iter().flat_map(|o| o.route_uses.clone()).collect();
        let mut entries: Vec<CertPoolEntry> = selected
            .iter()
            .map(|o| CertPoolEntry {
                pool_id: input
                    .orders
                    .iter()
                    .find(|n| n.id == o.id)
                    .expect("selected order is native")
                    .pool_id,
                amount: o.worst_debit.clone(),
            })
            .collect();
        for (i, action) in input.declarations.iter().enumerate() {
            if declared[i] {
                proposed.extend(action.resource_uses.clone());
                entries.extend(action.pool_debits.clone());
                decision.selected_declarations.push(action.id.clone());
            }
        }
        let resource_used = verify_used_liquidity(input, &proposed)?;
        let pools: Vec<CertPoolBalance> = input
            .pools
            .iter()
            .map(|p| CertPoolBalance {
                pool_id: p.id,
                cash: p.cash.clone(),
                existing_encumbrance: p.encumbrance.clone(),
            })
            .collect();
        checked(check_pool_funding(&pools, &entries, &[]))?;
        decision.funding = input
            .pools
            .iter()
            .map(|p| {
                (
                    p.id,
                    sum(entries
                        .iter()
                        .filter(|e| e.pool_id == p.id)
                        .map(|e| e.amount.clone())),
                )
            })
            .collect();
        decision.resource_used = resource_used;
        decision.pool_shadow_prices = input
            .pools
            .iter()
            .enumerate()
            .map(|(i, p)| (p.id, certificate.witness.portfolio_dual[i].neg()))
            .collect();
        let pools_conserved = entries.iter().all(|e| {
            input
                .pools
                .iter()
                .any(|p| p.id == e.pool_id && p.conservation_established)
        });
        let mut partial_floor = Q::zero();
        for (factor_index, factor) in input.factors.iter().enumerate() {
            let local: Vec<(usize, &NativeOrder)> = problem.orders_by_factor[factor_index]
                .iter()
                .filter(|&&i| !quantities[i].is_zero())
                .map(|&i| (i, &input.orders[i]))
                .collect();
            if local.is_empty() {
                continue;
            }
            let world_payoffs: Vec<Vec<Q>> = factor
                .outcomes
                .iter()
                .map(|world| {
                    local
                        .iter()
                        .map(|(index, _)| world[problem.order_payoffs[*index].1].clone())
                        .collect()
                })
                .collect();
            let weights: Vec<Q> = local
                .iter()
                .map(|(i, o)| {
                    if matches!(o.side, Side::Buy) {
                        quantities[*i].clone()
                    } else {
                        quantities[*i].neg()
                    }
                })
                .collect();
            let costs: Vec<Q> = local
                .iter()
                .map(|(i, o)| {
                    let columns = &problem.order_columns[*i];
                    sum(o.levels.iter().zip(&columns.levels).map(|(l, &c)| {
                        if matches!(o.side, Side::Buy) {
                            l.price.mul(&candidate[c])
                        } else {
                            l.price.mul(&candidate[c]).neg()
                        }
                    }))
                })
                .collect();
            let fees: Vec<Q> = local
                .iter()
                .map(|(i, _)| candidate[problem.order_columns[*i].fee].clone())
                .collect();
            partial_floor = partial_floor.add(&checked(check_partial_fill_exposure(
                &world_payoffs,
                &weights,
                &costs,
                &fees,
                &Opt::None,
            ))?);
        }
        decision.partial_fill_floor = Some(partial_floor.clone());
        let loss_allowed = input
            .authorized_loss_room
            .as_ref()
            .is_some_and(|room| !q_lt(room, &partial_floor.neg().max(&Q::zero())));
        if !pools_conserved {
            decision
                .admission_reasons
                .push("selected native cash pools lack source-bound conservation".to_owned());
        }
        if !loss_allowed {
            decision.admission_reasons.push(
                "partial-fill loss is not covered by the current loss authorization".to_owned(),
            );
        }
        if input.policy.is_none() {
            decision.admission_reasons.push("source-supported joint transitions and capital-release paths are not established at this cut".to_owned());
        }
        decision.selected = selected;
        decision.portfolio = Some(certificate);
        if let Some((solution, selection)) = policy_proposal {
            if let Some(selection) = selection {
                if selection.funding != decision.funding
                    || selection.resource_used != decision.resource_used
                {
                    return Err(
                        "sampled policy plan changed during native executable-plan certification"
                            .to_owned(),
                    );
                }
                decision.policy_selection = Some(selection.action);
            } else {
                decision.admission_reasons.push(
                    "shadow policy retains its distribution without a recorded native-plan choice"
                        .to_owned(),
                );
            }
            decision.policy = Some(solution);
            decision.policy_evidence = input
                .policy
                .as_ref()
                .expect("compiled policy proposal")
                .evidence
                .clone();
            decision.admission_reasons.push("native plan and numerical policy correspondence do not establish source-complete execution, cash-release and persistent-law semantics".to_owned());
        }
        Ok(())
    })();
    if let Err(reason) = result {
        decision.failure = Some(reason);
        decision.admitted = false;
    }
    profile.mark("currency_decision_complete");
    decision
}

impl EconomicDecision {
    pub(crate) fn decision_digest(&self) -> Result<[u8; 32], String> {
        struct DigestWriter(tape::sha256::Sha256);
        impl std::io::Write for DigestWriter {
            fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
                self.0.update(bytes);
                Ok(bytes.len())
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let mut writer = DigestWriter(tape::sha256::Sha256::new());
        self.write_json(&mut writer)?;
        Ok(writer.0.finalize())
    }

    pub(crate) fn attach_commitment(
        &mut self,
        commitment: crate::policy_entropy::CommittedPolicyPlan,
    ) {
        self.commitment = Some(Arc::new(commitment));
    }

    pub(crate) fn check_committed_plan(&self, native_bodies: &[Vec<u8>]) -> Result<(), String> {
        let commitment = self
            .commitment
            .as_ref()
            .ok_or("native submission requires its durable policy-plan commitment".to_owned())?;
        commitment.verify(self.cut, &self.decision_digest()?, native_bodies)
    }

    pub(crate) fn check_production_admission(&self) -> Result<(), String> {
        let expected = self.admission.as_ref().ok_or(
            "native submission requires the private source-policy admission receipt".to_owned(),
        )?;
        if self.decision_digest()? != *expected {
            return Err("the admitted source certificate, native plan, source cut or entropy receipt was changed".to_owned());
        }
        Ok(())
    }

    /// Stable replay payload: no wall clock, elapsed microseconds or random ID enters identity.
    pub fn to_json(&self) -> Value {
        let mut result = self.outcome_json();
        result["input_identity"] = self.input_identity.clone();
        result
    }

    /// Materialize the outcome for small callers. Production persistence and export use the
    /// streaming writer so the complete acquisition graph is never copied into a second tree.
    pub fn outcome_json(&self) -> Value {
        let mut output = self.outcome_fields();
        output["native_currency_results"] = Value::Array(
            self.currency_results
                .iter()
                .map(Self::outcome_json)
                .collect(),
        );
        output["obligations"] = Value::Array(
            self.obligations
                .iter()
                .map(|obligation| {
                    let mut value = serde_json::Map::new();
                    value.insert("subject".to_owned(), json!(obligation.subject));
                    value.insert("required".to_owned(), json!(obligation.required));
                    value.insert("acquisition".to_owned(), obligation.acquisition.clone());
                    Value::Object(value)
                })
                .collect(),
        );
        output
    }

    fn outcome_fields(&self) -> Value {
        let (objective, credal_scope, execution_condition) = if self.source_continuation {
            (
                "continuing compound log wealth per original elapsed time, with source cash/position maps and full native event paths",
                "original predictive records and source conditional restrictions; a forecast alone establishes no calibrated law",
                "source event and joint map invariants; a lower certificate alone confers neither optimality nor native submission authority",
            )
        } else if self.policy.is_some() {
            (
                "declared finite continuing-policy numerical study with exact rate and bias certificates",
                "the supplied study's complete projected joint law domain",
                "conditional on the supplied finite model; production requires the private native source program",
            )
        } else {
            (
                "static completed-portfolio log wealth on full declared payout support; native continuous relaxation upper",
                "full probability simplex on the declared native support; no calibrated restrictions or time-normalized rate is inferred",
                "complete quoted fills; any-fill solvency checked separately; unconditional growth requires a continuing source certificate",
            )
        };
        json!({"schema":1,"cut":self.cut,
            "input_identity_ref":self.input_identity.get("input_identity_ref"),
            "native_currency":self.input_identity.get("native_currency"),
            "native_domain":self.input_identity.get("native_domain"),
            "problem_dimensions":self.input_identity.get("growth_problem").map(|p|json!({"rows":p["matrix_rows"],"columns":p["matrix_columns"],"nonzeros":p["nonzeros"]})),
            "native_currency_results":null,
            "objective":objective,"credal_scope":credal_scope,"execution_condition":execution_condition,
            "admitted":self.admitted,"admission_reasons":self.admission_reasons,"failure":self.failure,
            "policy_selection":self.policy_selection,
            "policy_entropy":self.policy_entropy,
            "source_policy":self.source_policy.as_ref().map(|policy|policy.identity()),
            "partial_fill_floor":self.partial_fill_floor.as_ref().map(qs),
            "growth":self.portfolio.as_ref().map(|p|json!({"lower":qs(&p.checked.lower),"upper":qs(&p.checked.upper),"gap":qs(&p.checked.gap),
                "candidate":identity::vector(&p.witness.candidate),"wealth":identity::vector(&p.checked.candidate_wealth),
                "reference":identity::vector(&p.witness.reference),"probability_dual":identity::vector(&p.witness.probability_dual),
                "adverse_lifts":identity::rows(&p.witness.adverse_lifts),
                "mixture":identity::vector(&p.witness.mixture),"adverse_law":identity::vector(&p.checked.adverse_law),
                "portfolio_dual":identity::vector(&p.witness.portfolio_dual),"maximum_gap":qs(&p.witness.maximum_gap),"log_terms":p.witness.log_terms})),
            "policy":self.policy.as_ref().map(|p|json!({"lower_rate":qs(&p.checked.lower_rate),"upper_rate":qs(&p.checked.upper_rate),
                "action_probability":identity::vector(&p.witness.action_probability),
                "law_lifts":identity::rows(&p.witness.law_lifts),
                "lower_domain_duals":p.witness.lower_domain_duals.iter().map(|rows|identity::rows(rows)).collect::<Vec<_>>(),
                "occupancy":identity::rows(&p.witness.occupancy),
                "lower_bias":identity::rows(&p.witness.lower_bias),"upper_bias":identity::vector(&p.witness.upper_bias),
                "upper_law":p.witness.upper_law,"maximum_gap":qs(&p.witness.maximum_gap),
                "witness_lower_rate":qs(&p.witness.lower_rate),"witness_upper_rate":qs(&p.witness.upper_rate),
                "stationary_gain_lower":identity::vector(&p.checked.stationary_gain_lower),
                "stationary_gain_upper":identity::vector(&p.checked.stationary_gain_upper),
                "release_time_provenance":self.policy_evidence})),
            "selected_orders":self.selected.iter().map(|o|json!({"id":o.id,"origin":o.origin,"account":o.account,"listing":name(o.listing.id()),
                "side":if matches!(o.side,Side::Buy){"buy"}else{"sell"},"context":o.context,"term_query":o.term_query.identity(),"quantity":qs(&o.quantity),"limit_price":qs(&o.limit_price),
                "quoted_gross_fee":qs(&o.gross_fee),"quoted_rebate":qs(&o.rebate),"fee_and_slippage_bound":qs(&o.fee_and_slippage_bound),"worst_debit":qs(&o.worst_debit),"source":o.provenance.to_json(),
                "route_uses":o.route_uses.iter().map(|u|json!({"route_id":u.route_id,"quantity":qs(&u.quantity)})).collect::<Vec<_>>() })).collect::<Vec<_>>(),
            "selected_declarations":self.selected_declarations,
            "shared_resource_use":self.resource_used.iter().map(|(id,q)|json!({"resource_id":id,"quantity":qs(q)})).collect::<Vec<_>>(),
            "pool_shadow_prices":self.pool_shadow_prices.iter().map(|(id,q)|json!({"pool_id":id,"price":qs(q),"unit":"log wealth per native cash unit"})).collect::<Vec<_>>(),
            "funding_path":self.funding.iter().map(|(id,q)|json!({"pool_id":id,"upfront_gross_reserve":qs(q),"release":"requires source declaration or conserved posting closure"})).collect::<Vec<_>>(),
            "obligations":null})
    }

    /// Stream the same ordered-map JSON as `to_json`, retaining the full deliverable without
    /// cloning its large immutable source identity or constructing a second complete byte buffer.
    pub fn write_json<W: std::io::Write>(&self, writer: &mut W) -> Result<(), String> {
        self.write_fields(writer, true, &BTreeMap::new())
    }

    /// Stream the canonical outcome with additional persistence metadata. An added field may
    /// not replace a decision field. Both complete evidence and every witness remain present.
    pub fn write_outcome_json_with_fields<W: std::io::Write>(
        &self,
        writer: &mut W,
        extra: &BTreeMap<&str, Value>,
    ) -> Result<(), String> {
        self.write_fields(writer, false, extra)
    }

    fn write_fields<W: std::io::Write>(
        &self,
        writer: &mut W,
        include_input: bool,
        extra: &BTreeMap<&str, Value>,
    ) -> Result<(), String> {
        let output = self.outcome_fields();
        let object = output
            .as_object()
            .ok_or("economic outcome is not an object")?;
        let mut fields: BTreeMap<&str, &Value> = object
            .iter()
            .map(|(key, value)| (key.as_str(), value))
            .collect();
        if include_input {
            fields.insert("input_identity", &self.input_identity);
        }
        for (&key, value) in extra {
            if fields.insert(key, value).is_some() {
                return Err(format!(
                    "persistence metadata replaces decision field {key}"
                ));
            }
        }
        writer.write_all(b"{").map_err(|e| e.to_string())?;
        for (index, (key, value)) in fields.into_iter().enumerate() {
            if index != 0 {
                writer.write_all(b",").map_err(|e| e.to_string())?;
            }
            serde_json::to_writer(&mut *writer, key).map_err(|e| e.to_string())?;
            writer.write_all(b":").map_err(|e| e.to_string())?;
            match key {
                "native_currency_results" => {
                    writer.write_all(b"[").map_err(|e| e.to_string())?;
                    for (index, result) in self.currency_results.iter().enumerate() {
                        if index != 0 {
                            writer.write_all(b",").map_err(|e| e.to_string())?;
                        }
                        result.write_fields(writer, false, &BTreeMap::new())?;
                    }
                    writer.write_all(b"]").map_err(|e| e.to_string())?;
                }
                "obligations" => {
                    writer.write_all(b"[").map_err(|e| e.to_string())?;
                    for (index, obligation) in self.obligations.iter().enumerate() {
                        if index != 0 {
                            writer.write_all(b",").map_err(|e| e.to_string())?;
                        }
                        writer
                            .write_all(b"{\"acquisition\":")
                            .map_err(|e| e.to_string())?;
                        serde_json::to_writer(&mut *writer, &obligation.acquisition)
                            .map_err(|e| e.to_string())?;
                        writer
                            .write_all(b",\"required\":")
                            .map_err(|e| e.to_string())?;
                        serde_json::to_writer(&mut *writer, &obligation.required)
                            .map_err(|e| e.to_string())?;
                        writer
                            .write_all(b",\"subject\":")
                            .map_err(|e| e.to_string())?;
                        serde_json::to_writer(&mut *writer, &obligation.subject)
                            .map_err(|e| e.to_string())?;
                        writer.write_all(b"}").map_err(|e| e.to_string())?;
                    }
                    writer.write_all(b"]").map_err(|e| e.to_string())?;
                }
                _ => serde_json::to_writer(&mut *writer, value).map_err(|e| e.to_string())?,
            }
        }
        writer.write_all(b"}").map_err(|e| e.to_string())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn original_fixture(path: &str) -> Value {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../rows/evidence/fixtures")
            .join(path);
        serde_json::from_slice(&std::fs::read(path).expect("retained original response"))
            .expect("original fixture JSON")
    }

    fn original_order_input() -> EconomicInput {
        let mut fold = intake::Fold::new();
        let sources = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
        let mut frames: Vec<_> = intake::provenance::load_source_bundle(&sources)
            .expect("original source declarations and documents")
            .frames
            .into_iter()
            .map(|frame| (frame.origin, frame.channel, frame.payload))
            .collect();
        for (channel, path) in [
            (
                "rest/balances",
                "polymarket-us/account/rest_account_balances.json",
            ),
            (
                "rest/events",
                "polymarket-us/catalog/rest_events_price_range.json",
            ),
            ("rest/book", "polymarket-us/catalog/rest_market_book.json"),
        ] {
            frames.push((
                "polymarket-us".to_owned(),
                channel.to_owned(),
                serde_json::to_vec(&original_fixture(path)["payload"]).expect("original payload"),
            ));
        }
        for (index, (origin, channel, payload)) in frames.into_iter().enumerate() {
            let sequence = u64::try_from(index + 1).expect("fixture sequence");
            let result = fold.take(&tape::record::Envelope {
                seq: tape::record::Seq(sequence),
                // The retained book capture is 2026-12-09T16:58:10.202684Z. This is its
                // reconstruction cut, after the earlier retained balance and catalogue.
                stamp: tape::clock::Stamp {
                    wall_ns: 1_796_835_491_000_000_000 + sequence,
                    monotonic_ns: sequence,
                },
                record: tape::record::Record::Frame {
                    stream_id: sequence,
                    origin,
                    channel,
                    account: "recorded-account".to_owned(),
                    direction: tape::record::Direction::In,
                    kind: 200,
                    payload,
                },
            });
            assert!(result.decode_error.is_none(), "{:?}", result.decode_error);
        }
        let corpus = Corpus::from_view(fold.view());
        compile_view(
            fold.view(),
            &corpus,
            &fold.view().current_utc().expect("captured cut"),
        )
    }

    fn fold_response(
        fold: &mut intake::Fold,
        sequence: u64,
        origin: &str,
        channel: &str,
        payload: &Value,
    ) {
        let result = fold.take(&tape::record::Envelope {
            seq: tape::record::Seq(sequence),
            stamp: tape::clock::Stamp {
                // Last original balance receipt among these retained source controls:
                // 2026-12-07T17:10:00.341863Z; earlier responses are known at this cut.
                wall_ns: 1_796_663_400_341_863_000 + sequence,
                monotonic_ns: sequence,
            },
            record: tape::record::Record::Frame {
                stream_id: 1,
                origin: origin.to_owned(),
                channel: channel.to_owned(),
                account: String::new(),
                direction: tape::record::Direction::In,
                kind: 200,
                payload: serde_json::to_vec(payload).expect("wire payload"),
            },
        });
        assert!(result.decode_error.is_none(), "{:?}", result.decode_error);
    }

    fn determined_cash(
        view: &View,
        origin: &str,
        listing: &Agreement,
        asset: &Asset,
    ) -> Option<(Q, Value)> {
        let corpus = Corpus::from_view(view);
        let source = reading::continuation::Continuation::at(
            view,
            &corpus,
            &view.current_utc()?,
            [(origin.to_owned(), listing.clone())],
        );
        continuation::NativeContinuation {
            cut: view.cut_u64(),
            term_query: NativeTermQuery::Effective(view.current_utc()?),
            source,
            forecasts: view.forecasts().to_vec(),
            funding_pools: Vec::new(),
            pools: BTreeMap::new(),
            positions: Vec::new(),
            absent_positions: Vec::new(),
            controls: continuation::NativeControls::default(),
            operator: None,
            policy: std::sync::OnceLock::new(),
        }
        .fixed_cash(origin, listing, asset)
    }

    #[test]
    fn original_native_continuation_binds_all_routes_and_rejects_a_different_account_or_cut() {
        let input = original_order_input();
        let source = input
            .continuation
            .as_ref()
            .expect("canonical source continuation");
        assert_eq!(source.controls.len(), input.routes.len());
        assert!(!source.controls.is_empty());
        assert!(!source.source.laws.is_empty());
        for order in &input.orders {
            source
                .binds_order(input.cut, order)
                .expect("original native route/account binding");
            assert!(source.binds_order(input.cut + 1, order).is_err());
            let mut changed = order.clone();
            changed.account.push_str("-different-keeper-account");
            assert!(source.binds_order(input.cut, &changed).is_err());
            changed = order.clone();
            changed.provenance.epoch += 1;
            assert!(source.binds_order(input.cut, &changed).is_err());
        }
    }

    #[test]
    fn original_fractional_settlement_narrows_cash_support_and_conflict_reopens_it() {
        let fixture = original_fixture("polymarket-us/rest_settlement_fractional.json");
        let mut fold = intake::Fold::new();
        fold_response(
            &mut fold,
            17,
            "polymarket-us",
            "rest/settlement",
            &fixture["payload"],
        );
        let fix = fold
            .view()
            .payout_fixes()
            .values()
            .next()
            .expect("native determination");
        let listing = fix.listing.clone();
        let asset = Asset::of(exact::name::Scoped::of(b"asset", b"USD"));
        let (cash, identity) = determined_cash(fold.view(), "polymarket-us", &listing, &asset)
            .expect("final authoritative cash has singleton support");
        assert_eq!(qs(&cash), "57/100");
        assert_eq!(identity["records"], json!(["17"]));
        assert_eq!(identity["cash_per_contract"], "57/100");
        let foreign = Asset::of(exact::name::Scoped::of(b"asset", b"EUR"));
        assert!(determined_cash(fold.view(), "polymarket-us", &listing, &foreign).is_none());

        // An adversarial change to the same original authority is not a second free payout.
        let mut changed = fixture["payload"].clone();
        changed["settlement"] = serde_json::from_str("0.58").expect("exact JSON decimal");
        fold_response(&mut fold, 18, "polymarket-us", "rest/settlement", &changed);
        assert!(fold.view().payout_fix(&listing).expect("fix").disputed);
        assert!(determined_cash(fold.view(), "polymarket-us", &listing, &asset).is_none());
        assert_eq!(
            fold.view().payout_fix(&listing).expect("fix").records.len(),
            2
        );
    }

    #[test]
    fn original_graded_preliminary_determination_does_not_collapse_support() {
        let fixture = original_fixture("kalshi/lifecycle_determined_scalar_fractional.json");
        let mut fold = intake::Fold::new();
        fold_response(&mut fold, 3, "kalshi", "ws/v2", &fixture["payload"]);
        let fix = fold
            .view()
            .payout_fixes()
            .values()
            .next()
            .expect("native determination");
        assert!(fix.preliminary);
        assert_eq!(qs(&fix.value), "1/2");
        let asset = Asset::of(exact::name::Scoped::of(b"asset", b"USD"));
        assert!(determined_cash(fold.view(), "kalshi", &fix.listing, &asset).is_none());
    }

    #[test]
    fn original_coinbase_zero_wallets_survive_the_production_decision() {
        let fixture = original_fixture("coinbase/account/rest_accounts.json");
        let mut fold = intake::Fold::new();
        fold_response(
            &mut fold,
            4,
            "coinbase",
            "rest/accounts",
            &fixture["payload"],
        );
        let input = compile_view(
            fold.view(),
            &Corpus::default(),
            &fold.view().current_utc().expect("recorded cut clock"),
        );
        assert_eq!(input.pools.len(), 3);
        assert_eq!(
            input
                .pools
                .iter()
                .filter(|pool| pool.cash.is_zero())
                .count(),
            2
        );
        let source = input
            .continuation
            .as_ref()
            .expect("original native continuation");
        assert_eq!(source.funding_pools.len(), 3);
        assert_eq!(
            source
                .funding_pools
                .iter()
                .filter(|pool| pool.cash.is_zero())
                .count(),
            2
        );
        let original_pools = input.identity["pools"].clone();
        let decision = decide_input_owned(input);
        assert!(decision.currency_results.is_empty());
        assert_eq!(decision.input_identity["pools"], original_pools);
        assert!(decision.selected.is_empty());
        assert!(!decision.admitted);
    }

    #[test]
    fn current_joint_plans_recompute_actual_native_routes_and_fee_funding() {
        use exact::policy_binding::PolicyPlanLeg;
        use exact::policy_certificate::{PolicyAction, PolicyCoordinates, PolicyState};
        let mut input = original_order_input();
        let order = input
            .orders
            .iter()
            .find(|order| matches!(order.side, Side::Buy))
            .expect("the actual retained book has a native buy route")
            .clone();
        let quantity = order.terms.least_fill.to_q();
        let selected = evaluate_order(&order, &quantity)
            .expect("actual fee path")
            .expect("one source-declared lot");
        assert!(!selected.route_uses.is_empty());
        let bound = PolicyPlanLeg {
            act_id: 1,
            route_uses: selected.route_uses.clone(),
            pool_debits: vec![CertPoolEntry {
                pool_id: order.pool_id,
                amount: selected.worst_debit.clone(),
            }],
            outcome_postings: Vec::new(),
        };
        // This deliberately has no transition laws/outcomes. It tests native plan binding;
        // it must not acquire policy authority from numerical model or evidence labels.
        let mut policy = DeclaredPolicy {
            model: PolicyModel {
                coordinates: PolicyCoordinates::NativeBalances,
                states: vec![PolicyState {
                    information_class: 1,
                    pools: Vec::new(),
                }],
                actions: vec![
                    PolicyAction {
                        from_state: 0,
                        decision_id: 1,
                        outcomes: Vec::new(),
                    },
                    PolicyAction {
                        from_state: 0,
                        decision_id: 2,
                        outcomes: Vec::new(),
                    },
                ],
                laws: Vec::new(),
            },
            evidence: vec![json!({"source":"a label is not a source-derived transition law"})],
            maximum_gap: Q::zero(),
            log_terms: 8,
            initial_state: 0,
            entropy: None,
            plans: (0..2)
                .map(|action| NativeJointPlan {
                    binding: PolicyPlanBinding {
                        action,
                        legs: vec![bound.clone()],
                    },
                    acts: vec![NativePlanAct {
                        act_id: 1,
                        native_id: order.id.clone(),
                        quantity: quantity.clone(),
                    }],
                })
                .collect(),
        };
        let first = current_policy_plan(&input, &policy, 0).expect("first complete native plan");
        let second =
            current_policy_plan(&input, &policy, 1).expect("alternative complete native plan");
        assert_eq!(first.orders.len(), 1);
        assert_eq!(second.orders.len(), 1);
        assert!(first.orders[0].quantity == quantity);
        assert!(first.orders[0].gross_fee == selected.gross_fee);
        assert!(first.orders[0].worst_debit == selected.worst_debit);
        assert!(check_declared_policy(&input, &policy).is_err());

        policy.plans[0].binding.legs[0].pool_debits[0].amount = Q::zero();
        assert!(
            current_policy_plan(&input, &policy, 0).is_err(),
            "a copied source label cannot waive native fees or principal"
        );
        policy.plans[0].binding.legs[0] = bound;
        policy.plans[0].binding.legs[0].route_uses[0].quantity = Q::zero();
        assert!(
            current_policy_plan(&input, &policy, 0).is_err(),
            "an order cannot omit its consumed depth"
        );
        input.reservation_coverage_complete = false;
        assert!(
            current_policy_plan(&input, &policy, 1).is_err(),
            "native order reservations remain a required current source"
        );
    }

    fn off_tick_order(side: Side) -> NativeOrder {
        let listing = Agreement::of(exact::name::Scoped::of(b"native", b"claim"));
        let cent = PosQ::unit_fraction(exact::num::PosMag::from_u64(100).expect("100"));
        NativeOrder {
            id: "native-order".to_owned(),
            term_query: NativeTermQuery::Effective(view::terms::utc_from_wall_ns(0)),
            kind: "take".to_owned(),
            origin: "native".to_owned(),
            account: "account".to_owned(),
            listing: listing.clone(),
            side,
            context: vec![("order_entry".to_owned(), "api".to_owned())],
            pool_id: 1,
            terms: ResolvedVenueTerms {
                origin: "native".to_owned(),
                is_binary: true,
                short_unbounded: false,
                admits_sell: true,
                full_payout: Q::one(),
                contract_size: Q::one(),
                least_fill: PosQ::one(),
                price_tick: cent.clone(),
                balance_grid: cent,
                taker_fee: FeeSchedule::Zero,
                maker_fee: Some(FeeSchedule::Zero),
                order_fold: OrderFeeFoldSpec::PerFill,
                taker_rebate: None,
                flat_ticket_fee: Q::zero(),
                taker_rate: Q::zero(),
                maker_rate: Some(Q::zero()),
                taker_trade_rounding: None,
                maker_trade_rounding: None,
                term_ids_used: vec!["declared-cent-limit-grid".to_owned()],
                parameter_sources: Vec::new(),
            },
            levels: vec![NativeLevel {
                route_id: 1,
                price: exact::decimal::read(b"0.199", exact::decimal::Exponents::None)
                    .expect("exact off-tick fill price"),
                capacity: Q::one(),
            }],
            provenance: BookProvenance {
                origin: "native".to_owned(),
                stream_id: 1,
                epoch: 1,
                cut: 1,
                sequence: Some(1),
                listing,
                rule_sources: vec![json!({"term_id":"declared-cent-limit-grid"})],
            },
        }
    }

    #[test]
    fn native_buy_limit_reaches_off_tick_fill_on_legal_grid() {
        let mut order = off_tick_order(Side::Buy);
        let selected = evaluate_order(&order, &Q::one())
            .expect("native debit")
            .expect("one native order");
        assert_eq!(qs(&selected.limit_price), "1/5");
        assert_eq!(qs(&selected.worst_debit), "1/5");
        assert_eq!(qs(&order.levels[0].price), "199/1000");
        assert!(selected.route_uses[0].quantity == Q::one());
        order.levels[0].price = Q::from_u64(2);
        assert!(evaluate_order(&order, &Q::one()).is_err());
    }

    #[test]
    fn native_sell_limit_reaches_off_tick_fill_on_legal_grid() {
        let mut order = off_tick_order(Side::Sell);
        let selected = evaluate_order(&order, &Q::one())
            .expect("native debit")
            .expect("one native order");
        assert_eq!(qs(&selected.limit_price), "19/100");
        assert_eq!(qs(&selected.worst_debit), "81/100");
        assert_eq!(qs(&order.levels[0].price), "199/1000");
        assert!(selected.route_uses[0].quantity == Q::one());
        order.levels[0].price = Q::one().neg();
        assert!(evaluate_order(&order, &Q::one()).is_err());
    }

    #[test]
    fn negative_holding_basis_is_retained_before_cross_account_netting() {
        let listing = Agreement::of(exact::name::Scoped::of(b"native", b"claim"));
        let asset = Asset::of(exact::name::Scoped::of(b"unit", b"cash"));
        let mut view = View::new();
        let stamp = view::Stamp {
            wall_ns: 1_796_880_000_000_000_000,
            monotonic_ns: 1,
        };
        for (cut, account, quantity) in [
            (1, "negative", Q::from_u64(2).neg()),
            (2, "positive", Q::from_u64(2)),
        ] {
            view.apply(
                cut,
                stamp,
                &view::Event::PositionAttested {
                    origin: "native".to_owned(),
                    account: account.to_owned(),
                    asset: Some(asset.clone()),
                    listing: listing.clone(),
                    qty: quantity,
                    cost_basis: None,
                    realized_pnl: None,
                    unrealized_pnl: None,
                },
            );
        }
        let input = compile_view(
            &view,
            &Corpus::default(),
            &view.current_utc().expect("time"),
        );
        let bases = input.identity["signed_holding_records"]
            .as_array()
            .expect("basis identities");
        assert_eq!(bases.len(), 1);
        assert_eq!(bases[0]["account"], "negative");
        assert_eq!(bases[0]["quantity"], "-2");
        let source = input.continuation.as_ref().expect("owned source positions");
        let retained = source
            .positions
            .iter()
            .map(|coordinate| {
                let account = &source.source.accounts[coordinate.account];
                let position = &account.positions[coordinate.position];
                (account.account.as_str(), qs(&position.qty))
            })
            .collect::<Vec<_>>();
        assert!(retained.contains(&("negative", "-2".to_owned())));
        assert!(retained.contains(&("positive", "2".to_owned())));
        let operator = source.operator.as_ref().expect("original source operator");
        assert_eq!(operator.position_states.len(), 2);
        assert!(!operator.source_faults.is_empty());

        let mut netted = constant_capacity_input(Q::zero());
        netted.factors.push(PayoffFactor {
            id: "same-claim".to_owned(),
            asset,
            claims: vec![listing],
            outcomes: vec![vec![Q::zero()], vec![Q::one()]],
            holdings: vec![Q::zero()],
            existing_cash_by_outcome: Err(
                "the two signed account positions lack their native payoff bases".to_owned(),
            ),
            authority: vec![json!({"unresolved_holding_basis":bases})],
        });
        assert_eq!(
            initial_decision(&netted).input_identity["native_domain"]["holding_basis_conditional"],
            true
        );
    }

    fn constant_capacity_input(reserved: Q) -> EconomicInput {
        let asset = Asset::of(exact::name::Scoped::of(b"unit", b"cash"));
        EconomicInput {
            cut: 1,
            identity: json!({"source":"constant-constraint algebra control"}),
            pools: vec![NativePool {
                id: 1,
                origin: "source".to_owned(),
                account: "account".to_owned(),
                asset,
                cash: Q::one(),
                settlement_cash: Q::one(),
                encumbrance: Q::zero(),
                reference_cash: Q::one(),
                conservation_established: false,
                capital_identity: None,
                evidence: Value::Null,
            }],
            orders: Vec::new(),
            factors: Vec::new(),
            resources: vec![ResourceCapacity {
                id: 1,
                source: 1,
                observation: 1,
                capacity: Q::from_u64(2),
            }]
            .into(),
            routes: vec![RouteCapacity {
                id: 1,
                resource_id: 1,
                source: 1,
                observation: 1,
                units: Q::one(),
                capacity: Q::from_u64(2),
            }]
            .into(),
            reserved: vec![RouteUse {
                route_id: 1,
                quantity: reserved,
            }],
            obligations: Vec::new(),
            declarations: Vec::new(),
            policy: None,
            source_entropy: None,
            continuation: None,
            authorized_loss_room: None,
            authorized_loss_asset: None,
            reservation_coverage_complete: true,
        }
    }

    #[test]
    fn constant_capacity_projection_checks_every_omitted_constraint() {
        let problem =
            compile_problem(&constant_capacity_input(Q::one())).expect("one unit remains");
        assert_eq!(problem.discharged_capacity_count, 2);
        assert_eq!(
            problem.growth.portfolio_a.rows, 1,
            "only the cash-pool row remains"
        );
        let solution = solve_static_portfolio(&problem.growth, problem.native_columns)
            .expect("exact idle optimum");
        assert!(solution.objective.is_zero());
        assert!(
            compile_problem(&constant_capacity_input(Q::from_u64(3))).is_err(),
            "an unused but over-reserved resource must still be refuted"
        );
    }

    #[test]
    fn empty_native_wallet_keeps_candidates_and_has_no_fabricated_log_rate() {
        let mut input = constant_capacity_input(Q::one());
        input.pools[0].cash = Q::zero();
        input.pools[0].settlement_cash = Q::zero();
        input.pools[0].reference_cash = Q::zero();
        let order = off_tick_order(Side::Buy);
        input.orders.push(order);
        let decision = decide_input(&input);
        assert!(decision.failure.is_none());
        assert!(decision.selected.is_empty());
        assert!(decision.portfolio.is_none());
        assert_eq!(decision.input_identity["native_domain"]["orders"], 1);
        assert_eq!(
            decision.input_identity["capital_state"]["native_order_candidates"],
            1
        );
        assert!(decision.input_identity["capital_state"]["compound_log_growth"].is_null());
        assert_eq!(decision.funding.len(), 1);
        assert!(decision.funding[0].1.is_zero());

        input.reserved[0].quantity = Q::from_u64(3);
        assert!(
            decide_input(&input).failure.is_some(),
            "empty wallets still share actual resources"
        );
    }

    #[test]
    fn canonical_sparse_rows_reconstruct_native_execution_slacks() {
        let mut input = constant_capacity_input(Q::zero());
        let order = off_tick_order(Side::Buy);
        input.factors.push(PayoffFactor {
            id: "claim-support".to_owned(),
            asset: input.pools[0].asset.clone(),
            claims: vec![order.listing.clone()],
            outcomes: vec![vec![Q::zero()], vec![Q::one()]],
            holdings: vec![Q::zero()],
            existing_cash_by_outcome: Ok(vec![Q::zero(), Q::zero()]),
            authority: vec![json!({"control":"complete unit claim support"})],
        });
        input.orders.push(order);
        let problem = compile_problem(&input).expect("native sparse input");
        let (candidate, selected) =
            executable_candidate(&input, &problem, &[Q::one()], &[]).expect("native sweep");
        assert_eq!(selected.len(), 1);
        assert_eq!(problem.growth.portfolio_a.rows, 7);
        assert_eq!(problem.discharged_capacity_count, 0);
        // Independent known amounts: a one-unit .199 fill needs a legal .20 BUY limit;
        // gross funding leaves .80 cash and consumes one unit from each capacity of two.
        let cash_remaining = exact::decimal::read(b"0.8", exact::decimal::Exponents::None)
            .expect("exact cash remainder");
        assert!(candidate[problem.native_columns] == cash_remaining);
        assert!(candidate[problem.native_columns + 1] == Q::one());
        assert!(candidate[problem.native_columns + 2] == Q::one());
        checked(check_sparse_primal(
            &problem.growth.portfolio_a,
            &problem.growth.portfolio_b,
            &candidate,
        ))
        .expect("all native rows establish the executed candidate");
        let mut forged = candidate;
        forged[problem.native_columns + 1] = Q::from_u64(2);
        assert!(
            checked(check_sparse_primal(
                &problem.growth.portfolio_a,
                &problem.growth.portfolio_b,
                &forged,
            ))
            .is_err()
        );
    }

    #[test]
    fn owned_decision_moves_evidence_and_shares_complete_inventory() {
        let mut input = constant_capacity_input(Q::one());
        obligation(
            &mut input.obligations,
            "native-source",
            "retained exact source bytes",
            json!({"sequence":17,"bytes":[0,255,10],"currency":"declared-only"}),
        );
        let copy = input.clone();
        assert!(Arc::ptr_eq(&input.resources, &copy.resources));
        assert!(Arc::ptr_eq(&input.routes, &copy.routes));
        let immutable = decide_input(&input).to_json();
        let consumed = decide_input_owned(input).to_json();
        assert_eq!(immutable, consumed);
        assert_eq!(consumed["obligations"][0]["acquisition"]["sequence"], 17);
        assert_eq!(consumed["input_identity"]["native_domain"]["resources"], 1);
        assert_eq!(consumed["input_identity"]["native_domain"]["routes"], 1);
    }

    #[test]
    fn streamed_complete_payload_matches_independently_parsed_value() {
        let decision = decide_input_owned(constant_capacity_input(Q::one()));
        let mut bytes = Vec::new();
        decision.write_json(&mut bytes).expect("streamed payload");
        let parsed: Value = serde_json::from_slice(&bytes).expect("independent JSON reader");
        assert_eq!(parsed, decision.to_json());
        assert!(parsed["input_identity"]["growth_problem"]["a"]["entries"].is_string());
        assert_eq!(parsed["growth"]["candidate"]["length"], json!(1));
    }

    #[test]
    fn streamed_currency_references_and_metadata_preserve_complete_fields() {
        let mut input = constant_capacity_input(Q::one());
        let mut second = input.pools[0].clone();
        second.id = 2;
        second.asset = Asset::of(exact::name::Scoped::of(b"other", b"native cash"));
        input.pools.push(second);
        obligation(
            &mut input.obligations,
            "source\nwith\"punctuation",
            "the complete native clause",
            json!({"bytes":[0,255,10],"raw":"unchanged\nsource\"bytes"}),
        );
        let decision = decide_input_owned(input);
        assert_eq!(decision.currency_results.len(), 2);
        let mut complete_bytes = Vec::new();
        decision
            .write_json(&mut complete_bytes)
            .expect("complete source export");
        let complete: Value = serde_json::from_slice(&complete_bytes).expect("JSON reader");
        for result in complete["native_currency_results"]
            .as_array()
            .expect("two native currencies")
        {
            let reference = result["input_identity_ref"]
                .as_str()
                .expect("source/model identity reference");
            let identity = complete
                .pointer(reference)
                .expect("retained complete identity");
            assert_eq!(identity["native_currency"], result["native_currency"]);
            assert_eq!(identity["native_domain"], result["native_domain"]);
            assert_eq!(
                identity["growth_problem"]["matrix_rows"],
                result["problem_dimensions"]["rows"]
            );
            assert_eq!(identity["growth_problem"]["a"]["entries"], "0,0,1\n");
            assert_eq!(
                identity["growth_problem"]["discharged_capacity_rows"]["entries"],
                "resource:1,1\nroute:1,1\n"
            );
        }
        assert_eq!(
            complete["obligations"][0]["acquisition"]["bytes"],
            json!([0, 255, 10])
        );
        let mut extra = BTreeMap::from([("input_sha256", json!([1, 2, 3]))]);
        let mut outcome_bytes = Vec::new();
        decision
            .write_outcome_json_with_fields(&mut outcome_bytes, &extra)
            .expect("streamed canonical persistence fields");
        let mut expected = decision.outcome_json();
        expected["input_sha256"] = json!([1, 2, 3]);
        assert_eq!(
            outcome_bytes,
            serde_json::to_vec(&expected).expect("independent ordered-map encoding")
        );
        extra.insert("admitted", json!(true));
        let mut rejected = Vec::new();
        assert!(
            decision
                .write_outcome_json_with_fields(&mut rejected, &extra)
                .is_err()
        );
        assert!(
            rejected.is_empty(),
            "metadata collisions reject before output"
        );
    }
}
