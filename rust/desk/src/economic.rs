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
    check_partial_fill_exposure, check_pool_funding, CertPoolBalance, CertPoolEntry, Verdict,
};
use exact::conservation::{claim_after, claim_value, ClaimPosition};
#[cfg(test)]
use exact::conservation::funded_binary_claim;
use exact::fees::{
    accumulator_step, cumulative_step, eval_rebate, raw_quadratic_fee,
    FeeSchedule, FillTerm,
};
use exact::funding::OrderSpec;
#[cfg(test)]
use exact::funding::binary_order_debit;
use exact::growth_certificate::ProjectedCredalDomain;
use exact::instant::UtcInstant;
use exact::liquidity::{ResourceCapacity, RouteCapacity, RouteUse};
use exact::name::{Agreement, Asset};
use exact::num::{Int, PosQ, Q};
use exact::opt::Opt;
use exact::policy_certificate::PolicyModel;
use exact::schema::{ParamValue, Side};
use exact::sparse::{
    check_sparse_primal, sparse_matrix_vector, SparseCoefficient, SparseGrowthProblem, SparseMatrix,
};
use intake::admission::LimitMode;
use proposer::growth::{sequence, solve_certified_policy, CertifiedPolicySolution};
use proposer::portfolio::CertifiedPortfolio;
use proposer::qmath::{q_lt, q_to_ratio_string, verdict_to_result};
use proposer::sparse_portfolio::{certify_static_portfolio, solve_static_portfolio};
use reading::corpus::{Corpus, Rulebook};
use serde_json::{json, Value};
use view::{scoped_key, Listing, OrderFeeFoldSpec, ResolvedVenueTerms, View};

#[path = "economic_interval.rs"]
pub mod interval;
#[path = "economic_information.rs"]
pub mod information;
#[path = "economic_identity.rs"]
mod identity;
#[path = "economic_fixing.rs"]
mod fixing;
#[path = "economic_positions.rs"]
mod positions;
#[path = "economic_policy.rs"]
pub(crate) mod policy;
#[path = "economic_release.rs"]
pub mod release;
#[path = "economic_reserve.rs"]
pub mod reserve;
#[path = "economic_shadow.rs"]
pub mod shadow;
#[path = "economic_surface.rs"]
pub mod surface;
#[path = "economic_valuation.rs"]
pub mod valuation;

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
    json!({"registry": name.registry(), "code": name.code()})
}

fn qs(q: &Q) -> String {
    q_to_ratio_string(q)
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
        "full_payout":terms.full_payout.as_ref().map(qs),"contract_size":qs(&terms.contract_size),"least_fill":qs(&terms.least_fill.to_q()),"price_tick":qs(&terms.price_tick.to_q()),"balance_grid":qs(&terms.balance_grid.to_q()),
        "taker_fee":fee_identity(&terms.taker_fee),"maker_fee":terms.maker_fee.as_ref().map(fee_identity),"maker_error":terms.maker_error,"taker_rate":qs(&terms.taker_rate),"maker_rate":terms.maker_rate.as_ref().map(qs),
        "taker_trade_rounding":terms.taker_trade_rounding.as_ref().map(|(r,q)|json!([rounding_name(*r),qs(&q.to_q())])),
        "maker_trade_rounding":terms.maker_trade_rounding.as_ref().map(|(r,q)|json!([rounding_name(*r),qs(&q.to_q())])),
        "order_fold":match &terms.order_fold{OrderFeeFoldSpec::PerFill=>json!({"kind":"per_fill"}),OrderFeeFoldSpec::FeeAccumulator=>json!({"kind":"fee_accumulator"}),OrderFeeFoldSpec::CumulativeCap{rounding,quantum,empirical_buy_per_price_level}=>json!({"kind":"cumulative_cap","rounding":rounding_name(*rounding),"quantum":qs(&quantum.to_q()),"empirical_buy_per_price_level":empirical_buy_per_price_level})},
        "rebate":terms.taker_rebate.as_ref().map(|r|json!({"rate":qs(&r.rate),"quantum":qs(&r.quantum.to_q()),"rounding":rounding_name(r.rounding),"timing":format!("{:?}",r.timing)})),"term_ids":terms.term_ids_used})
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
            "outcomes":a.outcomes.iter().map(|o|json!({"next_state":o.next_state,"elapsed":qs(&o.elapsed),"pool_paths":o.pool_paths.iter().map(cash_path_json).collect::<Vec<_>>() })).collect::<Vec<_>>() })).collect::<Vec<_>>(),
        "laws":policy.model.laws.iter().map(|l|json!({"law_id":l.law_id,"probabilities":l.probabilities.iter().map(|r|r.iter().map(qs).collect::<Vec<_>>()).collect::<Vec<_>>() })).collect::<Vec<_>>(),
        "action_ids":policy.action_ids,"initial_state":policy.initial_state,"log_terms":policy.log_terms,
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
        Required::OrderFeePrefix {
            posting_id,
            order_id,
        } => {
            json!({"kind":"order_fee_prefix","posting_id":posting_id,"order_id":order_id})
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
    // The acquisition is a receipt, not a solver coordinate. Retaining a JSON DOM here
    // makes each byte of each referenced contract name a separately tagged Value. Only
    // the constructor below can put bytes on the streaming path.
    acquisition_json: Arc<[u8]>,
}

impl EvidenceObligation {
    /// Materialize a single receipt on demand for inspection, not the full universe.
    pub fn acquisition(&self) -> Value {
        serde_json::from_slice(&self.acquisition_json).expect("internally serialized receipt")
    }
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

#[derive(Clone)]
pub enum NativeBinding {
    Claim { factor: usize, claim: usize },
    Delivery(Arc<shadow::Delivery>),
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
    pub pool_id: u64,
    pub terms: ResolvedVenueTerms,
    pub levels: Vec<NativeLevel>,
    pub provenance: BookProvenance,
    pub binding: NativeBinding,
}

impl NativeOrder {
    fn provenance_for(&self, ids: &[String]) -> BookProvenance {
        BookProvenance {
            rule_sources: rule_references(&self.origin, ids),
            ..self.provenance.clone()
        }
    }

    pub fn claim_index(&self) -> Result<(usize, usize), String> {
        match &self.binding {
            NativeBinding::Claim { factor, claim } => Ok((*factor, *claim)),
            NativeBinding::Delivery(_) => Err("physical exchange needs a funded disposition path".into()),
        }
    }
}

#[derive(Clone)]
pub struct PayoffFactor {
    pub id: String,
    pub asset: Asset,
    pub claims: Vec<Agreement>,
    pub outcomes: Vec<Vec<Q>>,
    pub holdings: Vec<ClaimPosition>,
    pub authority: Vec<Value>,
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
#[derive(Clone)]
pub struct DeclaredPolicy {
    pub model: PolicyModel,
    pub evidence: Vec<Value>,
    pub maximum_gap: Q,
    pub log_terms: u64,
    /// Native act identity for every action row, including repeated decisions in indistinguishable states.
    pub action_ids: Vec<String>,
    pub initial_state: usize,
}

/// The horizon is declared, not inferred from an absent successor. A
/// censored release plan is neither a stationary law nor a terminal graph.
#[derive(Clone)]
pub enum PolicyTask {
    Recurrent(DeclaredPolicy),
    Through { policy: DeclaredPolicy, horizon: sequence::Horizon },
}

#[derive(Clone)]
pub enum PolicyValue {
    Recurrent(Box<CertifiedPolicySolution>),
    Through(Box<sequence::Plan>),
}

impl PolicyTask {
    /// A declared model projection only: observations still have to supply
    /// the execution law and custody must independently admit the instruction.
    /// Do not promote an unresolved clock even if all fitted laws assign it zero.
    pub fn from_release(v: &release::Valuation, seconds: Q) -> Result<Self, String> {
        if !seconds.is_positive() || !v.open_executions.is_empty()
            || v.censored.len() != v.policy.model.actions.len()
            || !v.excluded_allocations.is_empty()
        {
            return Err("incomplete fixed-horizon response population".into());
        }
        let mut terminal = BTreeSet::new();
        for (row, action) in v.censored.iter().zip(&v.policy.model.actions) {
            if row.len() != action.outcomes.len() || row.iter().any(|x| *x) {
                return Err("unreleased response path".into());
            }
            for path in &action.outcomes {
                if path.elapsed != seconds {
                    return Err("release clock differs from the comparison horizon".into());
                }
                terminal.insert(path.next_state);
            }
        }
        Ok(Self::Through {
            policy: v.policy.clone(),
            horizon: sequence::Horizon { seconds, terminal },
        })
    }

    fn declaration(&self) -> &DeclaredPolicy {
        match self {
            Self::Recurrent(p) | Self::Through { policy: p, .. } => p,
        }
    }

    fn identity(&self) -> Value {
        let mut model = policy_model_json(self.declaration());
        if let Self::Through { horizon, .. } = self {
            model["spendable_horizon"] = json!({"seconds":qs(&horizon.seconds),"terminal_states":horizon.terminal});
        }
        model
    }

    fn solve(&self) -> Result<PolicyValue, String> {
        let p = self.declaration();
        if p.evidence.is_empty() || p.initial_state >= p.model.states.len()
            || p.action_ids.len() != p.model.actions.len() {
            return Err("policy native action correspondence is incomplete".into());
        }
        let mut identities = BTreeMap::new();
        for (a,id) in p.model.actions.iter().zip(&p.action_ids) {
            let state = p.model.states.get(a.from_state).ok_or("foreign policy state")?;
            if id.is_empty() || identities.insert((state.information_class, a.decision_id), id).is_some_and(|old|old!=id) {
                return Err("policy instruction identity depends on hidden state".into());
            }
        }
        match self {
            Self::Recurrent(_) => solve_certified_policy(&p.model, p.log_terms, &p.maximum_gap)
                .map(|v| PolicyValue::Recurrent(Box::new(v))),
            Self::Through { horizon, .. } => sequence::solve(&p.model, p.initial_state, p.log_terms, &p.maximum_gap, horizon)
                .map(|v| PolicyValue::Through(Box::new(v))),
        }.map_err(|e| e.to_string())
    }
}

impl PolicyValue {
    fn lower(&self) -> &Q {
        match self {
            Self::Recurrent(p) => &p.checked.lower_rate,
            Self::Through(p) => &p.lower_rate,
        }
    }
    fn probabilities(&self) -> &[Q] {
        match self {
            Self::Recurrent(p) => &p.witness.action_probability,
            Self::Through(p) => &p.action_probability,
        }
    }
    fn receipt(&self, evidence: &[Value]) -> Value {
        match self {
            Self::Recurrent(p) => json!({"lower_rate":qs(&p.checked.lower_rate),"upper_rate":qs(&p.checked.upper_rate),
                "action_probability":identity::vector(&p.witness.action_probability),
                "occupancy":identity::rows(&p.witness.occupancy),
                "lower_bias":identity::rows(&p.witness.lower_bias),"upper_bias":identity::vector(&p.witness.upper_bias),
                "upper_law":p.witness.upper_law,"maximum_gap":qs(&p.witness.maximum_gap),
                "witness_lower_rate":qs(&p.witness.lower_rate),"witness_upper_rate":qs(&p.witness.upper_rate),
                "stationary_gain_lower":identity::vector(&p.checked.stationary_gain_lower),
                "stationary_gain_upper":identity::vector(&p.checked.stationary_gain_upper),
                "release_time_provenance":evidence}),
            Self::Through(p) => json!({"lower_rate":qs(&p.lower_rate),"upper_rate":qs(&p.upper_rate),
                "action_probability":identity::vector(&p.action_probability),"law_separator":identity::vector(&p.separator),
                "horizon_seconds":qs(&p.horizon),"release_time_provenance":evidence}),
        }
    }
}

#[derive(Clone)]
pub struct EconomicInput {
    pub cut: u64,
    route_scope: Option<Arc<BTreeMap<NameKey, Agreement>>>,
    /// Only an independent evidence subscriber supplies this snapshot.
    /// Never an input to exact admission or its identity.
    pub public_valuation: Option<Arc<valuation::Valuation>>,
    pub identity: Value,
    pub pools: Vec<NativePool>,
    pub orders: Vec<NativeOrder>,
    pub factors: Vec<PayoffFactor>,
    /// One immutable full inventory is shared by every native-currency problem.
    pub resources: Arc<[ResourceCapacity]>,
    pub routes: Arc<[RouteCapacity]>,
    pub reserved: Vec<RouteUse>,
    pub obligations: Vec<EvidenceObligation>,
    pub declarations: Vec<DeclaredAction>,
    pub policy: Option<PolicyTask>,
    pub authorized_loss_room: Option<Q>,
    pub authorized_loss_asset: Option<Asset>,
    pub reservation_coverage_complete: bool,
}

#[derive(Clone, PartialEq, Eq)]
pub struct SelectedOrder {
    pub id: String,
    pub origin: String,
    pub account: String,
    pub listing: Agreement,
    pub side: Side,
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

/// Static terminal cash in the native unit when the reference lies
/// outside the domain of log growth. Both sides have exact LP witnesses.
#[derive(Clone)]
pub struct TerminalCash {
    pub reference: Q,
    pub holding: Q,
    pub lower: Q,
    pub upper: Q,
    candidate: Vec<Q>,
    dual: Vec<Q>,
}

#[derive(Clone)]
pub struct EconomicDecision {
    pub cut: u64,
    /// Same snapshot as the input, outside the authenticated payload.
    pub public_valuation: Option<Arc<valuation::Valuation>>,
    pub input_identity: Value,
    pub selected: Vec<SelectedOrder>,
    pub selected_declarations: Vec<String>,
    pub portfolio: Option<CertifiedPortfolio>,
    pub terminal_cash: Option<TerminalCash>,
    pub policy: Option<PolicyValue>,
    /// Only present for a separately committed execution experiment. Not
    /// copied into the canonical exact decision or its custody permission.
    pub intervention: Option<Arc<release::Intervention>>,
    pub(crate) activation:Option<Arc<policy::Activation>>,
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
        acquisition_json: serde_json::to_vec(&acquisition)
            .expect("economic acquisition is a JSON value")
            .into(),
    });
}

fn listing_param<'a>(listing: &'a Listing, key: &[u8]) -> Option<&'a ParamValue> {
    listing
        .params
        .iter()
        .find(|p| p.quantity.id().code() == key)
        .map(|p| &p.value)
}

fn rule_references(origin: &str, ids: &[String]) -> Vec<Value> {
    ids.iter().map(|id| json!({"origin":origin,"term_id":id})).collect()
}

fn rule_sources(view: &View, origin: &str, ids: &[String]) -> Vec<Value> {
    ids.iter().filter_map(|id| view.venue_terms().get(&(origin.to_owned(), id.clone())))
        .map(|term| json!({"id":term.id,"origin":term.origin,
            "from":term.effective_from.as_ref().map(|t|integer(t.ticks_ns())),
            "until":term.effective_until.as_ref().map(|t|integer(t.ticks_ns())),
            "citations":term.provenance.iter().map(|p|json!({"source":p.document_label(),"registry":p.version.source.id().registry(),
                "sha256":p.version.digest.bytes(),"from":p.from,"through":p.through})).collect::<Vec<_>>()
        })).collect()
}

pub(crate) fn quote_asset(listing: &Listing) -> Option<Asset> {
    if let Some(ParamValue::Asset { asset }) = listing_param(listing, b"quote_currency") {
        return Some(asset.clone());
    }
    None
}

/// Compile every current native route/account pair. A native exclusivity flag is retained as
/// evidence, but only a complete-basis cash relation can narrow joint hard support.
/// Absence of a law means the full probability simplex, not an estimated probability.
pub fn compile_view(view: &View, corpus: &Corpus, at: &UtcInstant) -> EconomicInput {
    compile_routes(view, corpus, at, None)
}

/// Resolve membership before assigning dense pool IDs. A second account in
/// the same currency must neither enlarge the denominator nor veto a funded
/// route unless custody establishes that it belongs to the funding basis.
/// Outstanding depth and the shared loss word remain desk-wide.
fn funded_accounts(view: &View, obligations: &mut Vec<EvidenceObligation>) -> BTreeSet<view::state::AccountKey> {
    let mut units = BTreeMap::new();
    for ledger in view.accounts().values() {
        units.entry(scoped_key(ledger.asset.id())).or_insert(&ledger.asset);
    }
    let mut accounts = BTreeSet::new();
    for (key, asset) in units {
        match intake::admission::funding_basis(view, asset) {
            Ok(basis) => {
                for ledger in basis {
                    accounts.insert((ledger.origin.clone(), ledger.account.clone(), key.clone()));
                }
            }
            Err(reason) => obligation(
                obligations,
                "funding-basis",
                "source-covered cash and liable inventory",
                json!({"asset":key, "cut":view.cut_u64(), "reason":reason}),
            ),
        }
    }
    accounts
}

/// A registered program can only price the claims it named. The closure
/// still includes every pool, holding, reserve and inverse route. Other
/// programs compete at the same cut, not as independent spenders.
pub(crate) fn compile_routes(view:&View, corpus:&Corpus, at:&UtcInstant, scope:Option<&BTreeMap<NameKey,Agreement>>) -> EconomicInput {
    let profile = EconomicProfile::new();
    profile.mark("compile_view_begin");
    let mut input = EconomicInput {
        cut: view.cut_u64(),
        route_scope: scope.cloned().map(Arc::new),
        public_valuation: None,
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
    let funded = scope.map(|_| funded_accounts(view, &mut input.obligations));
    for (key @ (origin, account, _), ledger) in view.accounts() {
        if funded.as_ref().is_some_and(|basis| !basis.contains(key)) {
            obligation(
                &mut input.obligations,
                format!("{origin}:{account}"),
                "membership in the current funding basis",
                json!({"asset":name(ledger.asset.id()),"keeper":intake::admission::keeper_receipt(view,ledger)}),
            );
            continue;
        }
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
        let capital=intake::clearing::domain(view,ledger);
        let (capital,failure)=match capital {
            Ok(d) if d.environment=="production"=>(Some(d),None),
            Ok(d)=>(Some(d),Some("non-production clearing domain".to_string())),
            Err(why)=>(None,Some(why)),
        };
        if let Some(reason)=failure {
            obligation(&mut input.obligations,format!("capital-environment:{origin}:{account}"),
                "source-attested production account and clearing identity",
                json!({"origin":origin,"account":account,"asset":name(ledger.asset.id()),"attestation_cut":ledger.attested_cut,
                    "failure":reason,"environment":capital.as_ref().map(|s|&s.environment)}));
        }
        input.pools.push(NativePool {id,origin:origin.clone(),account:account.clone(),asset:ledger.asset.clone(),cash:cash.clone(),settlement_cash:total_cash.clone(),encumbrance,
            reference_cash:total_cash.clone(),conservation_established:conserved,
            evidence:json!({"origin":origin,"account":account,"asset":name(ledger.asset.id()),"attestation_cut":ledger.attested_cut,
                "cash":qs(cash),"total_cash":ledger.attested_total_cash.as_ref().map(qs),
                "available":ledger.attested_available.as_ref().map(qs),"available_cut":ledger.available_cut,
                "hold":ledger.attested_hold.as_ref().map(qs),"hold_cut":ledger.hold_cut,
                "static_reference":{"basis":"keeper_total_cash","value":qs(total_cash)},
                "capital_environment":capital.as_ref().map(|s|&s.environment),"capital_domain":capital.as_ref().map(|s|&s.domain),
                "capital_environment_host":capital.as_ref().and_then(|s|s.host.as_ref()),
                "capital_environment_source":capital.as_ref().map(|s|&s.governing),
                "net_liquidation":ledger.attested_net_liquidation.as_ref().map(qs),"net_liquidation_cut":ledger.net_liquidation_cut,"posting_ids":ledger.postings.keys().collect::<Vec<_>>(),
                "required_streams":ledger.required_streams,"completed_streams":ledger.completed_streams,"conserved":conserved,
                "conservation_cash":conservation.cash.iter().map(|c|json!({"asset":name(c.asset.id()),"attestation_cut":c.attestation_cut,"completion":c.completion,"evidence_cut":c.evidence_cut})).collect::<Vec<_>>(),
                "position_inventory_cut":conservation.position_inventory_cut,"position_evidence_cut":conservation.position_evidence_cut,
                "keeper":intake::admission::keeper_receipt(view,ledger),
                "evidence_sources":conservation.sources.iter().map(|(s,cut)|json!({"source":name(s.source.id()),"digest":s.digest.bytes(),"cut":cut})).collect::<Vec<_>>()}) });
    }
    let positions = if funded.is_some() {
        positions::compile(view, &input.pools)
    } else {
        positions::compile_accounts(view, |_, _| true)
    };
    let mut dependencies = scope.cloned();
    if let Some(claims) = &mut dependencies {
        for position in &positions {
            claims.insert(scoped_key(position.listing.id()), position.listing.clone());
        }
        for usage in view.liquidity_reservations().values().flat_map(|r|&r.uses) {
            for listing in [&usage.native.listing,&usage.resource.canonical_listing] {
                claims.insert(scoped_key(listing.id()),listing.clone());
            }
        }
        let mut authorities = Vec::new();
        for pool in &input.pools {
            for id in claims.values() {
                if let Ok(Some(binding))=view.shared_book_mirror_binding(&pool.origin,id,at) {
                    authorities.push(binding.canonical_listing);
                }
            }
        }
        for id in authorities {claims.insert(scoped_key(id.id()),id);}
    }
    let books:Box<dyn Iterator<Item=Rulebook<'_>>+'_>=match &dependencies {
        None=>Box::new(Rulebook::listings(view)),
        Some(ids)=>Box::new(ids.values().filter_map(|a|Rulebook::listing(view,a))),
    };
    for book in books {
        let closure = book.close(corpus);
        if !closure.owed.is_empty() || !closure.disputed.is_empty() || !closure.unread.is_empty() {
            // Source closure is needed here; constructing the legacy ordinary-case cash-cell
            // Cartesian output would add neither support evidence nor a production constraint.
            obligation(
                &mut input.obligations,
                format!(
                    "governing-support:{}",
                    json!(name(book.listing.agreement.id()))
                ),
                "all governing payout bases and source closure",
                json!({"listing":name(book.listing.agreement.id()),"owed":closure.owed.iter().map(|s|name(s.id())).collect::<Vec<_>>(),
                    "disputed":closure.disputed.iter().map(|s|name(s.id())).collect::<Vec<_>>(),
                    "unread":closure.unread.iter().map(|s|json!({"source":name(s.version().source.id()),"digest":s.version().digest.bytes()})).collect::<Vec<_>>()}),
            );
        }
    }
    profile.mark("source_closure");
    // The full catalog audit belongs to compile_view. Here closure is
    // checked on the exact portfolio above; all keepers were checked too.
    if scope.is_none() {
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
    }
    let mut inventory = match &dependencies {
        None=>view.liquidity_inventory(at),
        Some(ids) => {
            // A reserve on an excluded account can still consume a shared
            // resource. Keep its physical book in the reservation proof.
            let origins = view.accounts().keys().map(|(origin, _, _)| origin).collect::<BTreeSet<_>>();
            view::liquidity::LiquidityInventory::for_orders(
                view, at, origins.into_iter().flat_map(|origin| ids.values().map(move |id| (origin.clone(),id.clone())))
            )
        }
    };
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
    let mut holdings_by_listing: BTreeMap<(String, NameKey), ClaimPosition> = BTreeMap::new();
    let mut holding_sources: BTreeMap<(String, NameKey), Vec<Value>> = BTreeMap::new();
    let mut unresolved_holding_bases: BTreeMap<(String, NameKey), Vec<Value>> = BTreeMap::new();
    for position in &positions {
        let claim = if let Ok((claim, source)) = &position.claim {
            holding_sources.entry((position.origin.clone(), scoped_key(position.listing.id())))
                .or_default().push(json!({"origin":position.origin,"account":position.account,
                    "listing":name(position.listing.id()),"asset":position.asset.as_ref().map(|asset|name(asset.id())),
                    "quantity":qs(&claim.quantity),"cash_entitlement":qs(&claim.cash_entitlement),"source":source}));
            claim.clone()
        } else {
            let Err(reason) = &position.claim else {
                unreachable!()
            };
            let evidence = json!({"origin":position.origin,"account":position.account,
                "listing":name(position.listing.id()),"quantity":qs(&position.quantity),"attestation_cut":position.cut,
                "asset":position.asset.as_ref().map(|asset|name(asset.id())),
                "reason":reason,
                "required_record":"governing position payout and collateral cash basis, with its keeper cash coordinate and any prepaid complement offset",
                "conditional_model":"signed native quantity times the declared claim payout, with no inferred collateral or complement offset"});
            obligation(
                &mut input.obligations,
                format!(
                    "holding-basis:{}:{}:{}",
                    position.origin,
                    position.account,
                    json!(name(position.listing.id()))
                ),
                "source-bound signed-position payoff and collateral cash basis",
                evidence.clone(),
            );
            unresolved_holding_bases
                .entry((position.origin.clone(), scoped_key(position.listing.id())))
                .or_default()
                .push(evidence);
            ClaimPosition {
                quantity: position.quantity.clone(),
                cash_entitlement: Q::zero(),
            }
        };
        let entry = holdings_by_listing
            .entry((position.origin.clone(), scoped_key(position.listing.id())))
            .or_insert_with(|| ClaimPosition {
                quantity: Q::zero(),
                cash_entitlement: Q::zero(),
            });
        *entry = claim_after(entry, &claim);
    }
    let mut groups = BTreeMap::new();
    let mut resolved: Vec<(String, Agreement, ResolvedVenueTerms, u64)> = Vec::new();
    let mut deliveries = BTreeMap::new();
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
    for position in positions.iter().filter(|p| {
        !p.quantity.is_zero()
            || match &p.claim {
                Ok((claim, _)) => !claim.cash_entitlement.is_zero(),
                Err(_) => true,
            }
    }) {
        native_listings.insert(
            (position.origin.clone(), scoped_key(position.listing.id())),
            position.listing.clone(),
        );
    }
    // Governing closure was checked across the full catalog above. Only the union of
    // live routes and held claims needs resolved native terms for this portfolio.
    for ((origin, key), agreement) in &native_listings {
        let acquisition = json!({"origin":origin,"listing":name(agreement.id())});
        let Some(ref listing) = view.listing(agreement) else {
            obligation(
                &mut input.obligations,
                origin,
                "native listing declaration",
                acquisition,
            );
            continue;
        };
        let mut seen_claim = false;
        for pool in &input.pools {
            if pool.origin != *origin {
                continue;
            }
            let terms =
                match crate::decide::venue_terms_at(view, origin, &pool.account, listing, at) {
                    Ok(t) => t,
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
            let Some(asset) = quote_asset(listing) else {
                obligation(
                    &mut input.obligations,
                    origin,
                    "native settlement currency",
                    acquisition.clone(),
                );
                continue;
            };
            if asset != pool.asset {
                continue;
            }
            if !terms.cash_claim() {
                let binding = shadow::delivery(view, listing).and_then(|declaration| {
                    let d = declaration.ok_or("missing native payoff, margin and tail support")?;
                    if d.origin != *origin || d.exchange.quote != pool.asset
                        || d.exchange.units != terms.contract_size || d.lot != terms.least_fill
                        || d.tick != terms.price_tick || terms.short_unbounded
                        || !terms.term_ids_used.contains(&d.term_id)
                    {
                        return Err("current private and public delivery terms disagree".into());
                    }
                    Ok(d)
                });
                match binding {
                    Ok(d) if scope.is_some() => {
                        deliveries.insert((origin.clone(), key.clone()), Arc::new(d));
                        resolved.push((origin.clone(), agreement.clone(), terms, pool.id));
                        seen_claim = true;
                    }
                    Ok(d) => obligation(&mut input.obligations, origin,
                        "price the funded physical exchange with an issued execution law",
                        json!({"delivery":d.public(key),"listing":acquisition})),
                    Err(reason) => obligation(&mut input.obligations, origin, &reason, acquisition.clone()),
                }
                continue;
            }
            if !seen_claim {
                let Ok(_) = terms.award_funding() else {
                    obligation(&mut input.obligations, origin, "missing cash acquisition terms", acquisition.clone());
                    continue;
                };
                if matches!(
                    listing_param(listing, b"mutually_exclusive"),
                    Some(ParamValue::Flag { value: true })
                ) {
                    obligation(
                        &mut input.obligations,
                        format!("native-relation:{}", json!([origin, name(agreement.id())])),
                        "source-compiled joint cash relation covering normal, review, void and refund bases",
                        json!({"origin":origin,"listing":name(agreement.id()),"declared_mutually_exclusive":true,
                            "event":match listing_param(listing,b"event"){Some(ParamValue::Agreement{agreement})=>Some(name(agreement.id())),_=>None},
                            "records":listing.records.iter().map(mag_string).collect::<Vec<_>>() }),
                    );
                }
                let group = format!(
                    "claim:{}",
                    json!([origin, name(agreement.id()), name(asset.id())])
                );
                groups.insert(group, (
                    origin.clone(), agreement.clone(), terms.full_payout.clone(), asset.clone(),
                ));
                seen_claim = true;
            }
            resolved.push((origin.clone(), agreement.clone(), terms, pool.id));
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
    drop(native_listings);
    drop(positions);
    let mut claim_factor: BTreeMap<(String, NameKey), (usize, usize)> = BTreeMap::new();
    profile.mark(&format!("native_terms_resolved_{}", resolved.len()));
    for (id, (origin, listing, cap, asset)) in groups {
        let key = (origin.clone(), scoped_key(listing.id()));
        let held = match holdings_by_listing.get(&key) {
            Some(position) => position.clone(),
            // The inventory checker separately requires whole-account
            // coverage before it can certify a zero balance.
            None => ClaimPosition { quantity: Q::zero(), cash_entitlement: Q::zero() },
        };
        // Each public name has its own support. A paid long has no
        // liability on the upper ray. Its attainable cash cells are
        // supplied by the shared fixing at valuation.
        let mut outcomes = vec![vec![Q::zero()]];
        if let Some(upper) = &cap {
            outcomes.push(vec![upper.clone()]);
        } else if held.quantity.is_negative() {
            obligation(&mut input.obligations, &id,
                "uncapped held liability requires a joint margin certificate",
                json!({"listing":name(listing.id()),"origin":origin}));
        }
        let authority = json!({
            "origin":origin, "listing":name(listing.id()), "asset":name(asset.id()),
            "support":"independent solvency faces for fully funded claims",
            "upper":cap.as_ref().map(qs),
            "holding_sources":holding_sources.get(&key),
            "unresolved_holding_basis":unresolved_holding_bases.get(&key)
        });
        claim_factor.insert(key, (input.factors.len(), 0));
        input.factors.push(PayoffFactor {
            id, asset, claims: vec![listing], outcomes,
            holdings: vec![held], authority: vec![authority],
        });
    }
    for missing in &inventory.obligations {
        obligation(
            &mut input.obligations,
            &missing.origin,
            "source-bound native liquidity inventory",
            json!({"origin":missing.origin,"listing":name(missing.listing.id()),"records":missing.records.iter().map(mag_string).collect::<Vec<_>>()}),
        );
    }
    for (origin, agreement, terms, pool_id) in resolved {
        let pool = &input.pools[usize::try_from(pool_id - 1).expect("pool index")];
        // The authority exists even when a side has no executable take.
        // A resting instruction binds this same canonical observation,
        // reserves its entire quantity and consumes no displayed route.
        if !inventory.has_native_book(&origin, &agreement) {
            continue;
        }
        let Some(book) = view.execution_book(&origin, &agreement, at) else {
            obligation(&mut input.obligations, &origin, "current executable observation",
                json!({"listing": name(agreement.id())}));
            continue;
        };
        let source = view::liquidity::BookObservation::of(book.authority);
        let key = (origin.clone(), scoped_key(agreement.id()));
        let binding = if let Some(d) = deliveries.get(&key) {
            NativeBinding::Delivery(d.clone())
        } else {
            let (factor, claim) = claim_factor[&key];
            NativeBinding::Claim { factor, claim }
        };
        for side in [Side::Buy, Side::Sell] {
            if side == Side::Sell && (!terms.admits_sell || (terms.cash_claim() && !terms.is_binary)) {
                continue;
            }
            let mut levels: Vec<NativeLevel> = inventory
                .routes_for(&origin, &agreement)
                .filter(|r| r.key.side == side)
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
            let id = json!([
                origin,
                pool.account,
                name(agreement.id()),
                if matches!(side, Side::Buy) {
                    "buy"
                } else {
                    "sell"
                }
            ])
            .to_string();
            // The complete governing terms and route bindings are interned once in input
            // identity. Per-order references preserve identity without duplicating every
            // book's entire source chain for every native price level and account.
            let rules = rule_references(&origin, &terms.term_ids_used);
            obligation(
                &mut input.obligations,
                &id,
                "source-declared or measured capital-release path and persistent joint transition law",
                json!({"native_listing":name(agreement.id()),"source":book_observation_json(&source),
                    "join":["origin","account","client_order_id","keeper order_id","fill_id","posting_id","native asset"],
                    "measure":["intent and dispatch stamps","acknowledgement","partial/full fills","cancel outcome","complete posting closure","keeper available cash"],
                    "support":["no fill","partial fill","complete fill","cancel race","wire uncertainty","governing review and void bases"],
                    "law_requirement":"prospective calibration on the information available at the decision cut; one persistent joint law across successor states"}),
            );
            input.orders.push(NativeOrder {
                id,
                kind: "limit".to_owned(),
                origin: origin.clone(),
                account: pool.account.clone(),
                listing: agreement.clone(),
                side,
                pool_id,
                terms: terms.clone(),
                levels,
                provenance: BookProvenance {
                    origin: origin.clone(),
                    stream_id: source.stream_id,
                    epoch: source.epoch,
                    cut: source.cut,
                    sequence: source.sequence,
                    listing: agreement.clone(),
                    rule_sources: rules,
                },
                binding: binding.clone(),
            });
        }
    }
    for ((origin, account, listing), position) in view.positions() {
        if !claim_factor.contains_key(&(origin.clone(), listing.clone())) && !position.qty.is_zero()
        {
            obligation(
                &mut input.obligations,
                format!("{origin}:{account}"),
                "retained position complete payoff support",
                json!({"listing":name(position.listing.id()),"quantity":qs(&position.qty),"cut":position.cut}),
            );
        }
    }
    profile.mark(&format!(
        "native_orders_{}_factors_{}",
        input.orders.len(),
        input.factors.len()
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
        for source in rule_sources(view, &order.origin, &order.terms.term_ids_used) {
            let id = source["id"]
                .as_str()
                .expect("term identity is a string")
                .to_owned();
            governing_terms
                .entry((order.origin.clone(), id))
                .or_insert(source);
        }
    }
    input.identity = json!({"schema":1,"cut":input.cut,"evaluation_time":integer(at.ticks_ns()),
        "credal_scope":{"family":"full probability simplex over the complete declared native payout support","calibrated_restrictions":[],"interpretation":"robust static wealth, with no inferred fill probability, elapsed time or continuing opportunity"},
        "governing_terms":governing_terms.into_values().collect::<Vec<_>>(),
        "pools":input.pools.iter().map(|p|p.evidence.clone()).collect::<Vec<_>>(),
        "books":input.orders.iter().map(|o|json!({"id":o.id,"pool_id":o.pool_id,"observation":o.provenance.to_json(),"terms":terms_identity(&o.terms),
            "levels":identity::native_levels(&o.levels) })).collect::<Vec<_>>(),
        "reserved":input.reserved.iter().map(|r|json!({"route_id":r.route_id,"quantity":qs(&r.quantity)})).collect::<Vec<_>>(),
        "reservation_coverage_complete":input.reservation_coverage_complete,
        "unresolved_holding_bases":unresolved_holding_bases.into_values().flatten().collect::<Vec<_>>(),
        "authorized_loss_room":input.authorized_loss_room.as_ref().map(qs),
        "support":input.factors.iter().map(|f|json!({"id":f.id,"asset":name(f.asset.id()),"authority":f.authority,"holdings":f.holdings.iter().map(|position|json!({"quantity":qs(&position.quantity),"cash_entitlement":qs(&position.cash_entitlement)})).collect::<Vec<_>>(),"outcomes":f.outcomes.iter().map(|r|r.iter().map(qs).collect::<Vec<_>>()).collect::<Vec<_>>() })).collect::<Vec<_>>()});
    // Inserting owned Values avoids serde_json's macro serializing an existing Value into a
    // second complete copy of the large, immutable source tables.
    input.identity["liquidity"] = liquidity_identity;
    if !deliveries.is_empty() {
        input.identity["deliveries"] = json!(deliveries.iter()
            .map(|((_,key),d)| d.public(key)).collect::<Vec<_>>());
    }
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
enum Objective {
    Growth(Box<SparseGrowthProblem>),
    Cash {
        matrix: SparseMatrix,
        bounds: Vec<Q>,
        reference: Q,
        holding: Q,
        cost: Vec<Q>,
    },
}

struct CompiledProblem {
    objective: Objective,
    order_columns: Vec<OrderColumns>,
    declaration_columns: Vec<usize>,
    factor_columns: Vec<(usize, usize)>,
    factor_ids: Vec<String>,
    factor_baseline: Vec<Q>,
    orders_by_factor: Vec<Vec<usize>>,
    /// Row semantics accompany the single canonical sparse coefficient table.
    row_labels: Vec<String>,
    native_columns: usize,
    discharged_capacity_rows: String,
    discharged_capacity_count: usize,
}

impl CompiledProblem {
    fn constraints(&self) -> (&SparseMatrix, &[Q]) {
        match &self.objective {
            Objective::Growth(g) => (&g.portfolio_a, &g.portfolio_b),
            Objective::Cash { matrix, bounds, .. } => (matrix, bounds),
        }
    }

    fn growth(&self) -> Result<&SparseGrowthProblem, String> {
        match &self.objective {
            Objective::Growth(g) => Ok(g),
            Objective::Cash { .. } => Err("relative growth requires positive opening cash".into()),
        }
    }

    fn coefficient(&self, row: usize, column: usize) -> &Q {
        static ZERO: Q = Q::Zero;
        let coefficients = &self.constraints().0.coefficients;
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
        if factor.outcomes.is_empty()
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
    for order in &input.orders {
        let (factor_index, claim) = order.claim_index()?;
        let factor = input
            .factors
            .get(factor_index)
            .ok_or("native order references an unknown payout factor")?;
        if factor.claims.get(claim) != Some(&order.listing) {
            return Err("native order and payout claim identity disagree".to_owned());
        }
        if !input
            .pools
            .iter()
            .any(|p| p.id == order.pool_id && p.asset == factor.asset)
        {
            return Err("native order and cash-pool denomination disagree".to_owned());
        }
    }
    let bankroll = sum(input.pools.iter().map(|p| p.reference_cash.clone()));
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
        orders_by_factor[order.claim_index()?.0].push(index);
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
            reserve.coefficients[column] = opt(
                order.terms.award_funding()?.outlay(order.side, &level.price),
                "unsupported native principal",
            )?;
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
                    .outcomes
                    .iter()
                    .map(|world| sum(f.holdings.iter().zip(world).map(|(h, p)| claim_value(h, p))))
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
                r.bound = sum(f
                    .holdings
                    .iter()
                    .zip(&f.outcomes[world])
                    .map(|(h, p)| claim_value(h, p)));
                r.bound = r.bound.sub(&factor_baseline[factor_index]);
                for &order_index in &orders_by_factor[factor_index] {
                    let order = &input.orders[order_index];
                    let columns = &order_columns[order_index];
                    let payoff = &f.outcomes[world][order.claim_index()?.1];
                    let change = checked(order.terms.award_funding()?.position(order.side, &Q::one()))?;
                    let coefficient = claim_value(&change, payoff).neg();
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
        let law = order.terms.award_funding()?;
        for (level, &column) in order.levels.iter().zip(&columns.levels) {
            cash_flow[column] = opt(law.outlay(order.side, &level.price), "unfunded level")?.neg();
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
    // A wallet with no positive reference still owns every holding,
    // obligation and executable order. Only normalization changes.
    let objective = match bankroll {
        Q::Of { sign: exact::num::Sign::Pos, size } => {
            Objective::Growth(Box::new(SparseGrowthProblem {
                portfolio_a,
                portfolio_b,
                credal: ProjectedCredalDomain {
                    a: vec![vec![Q::one()]],
                    b: vec![Q::one()],
                    projection: vec![vec![Q::one()]],
                },
                bankroll: size,
                base_cash: vec![base_cash],
                fixed_cost: vec![Q::zero()],
                cash_flow: vec![cash_flow],
                unit_cost: vec![vec![Q::zero(); columns]],
                continuation: vec![Q::zero()],
            }))
        }
        Q::Zero | Q::Of { sign: exact::num::Sign::Neg, .. } => Objective::Cash {
            matrix: portfolio_a,
            bounds: portfolio_b,
            reference: bankroll,
            holding: base_cash,
            cost: cash_flow.iter().map(Q::neg).collect(),
        },
    };
    Ok(CompiledProblem {
        objective,
        order_columns,
        declaration_columns,
        factor_columns,
        factor_ids,
        factor_baseline,
        orders_by_factor,
        row_labels,
        native_columns,
        discharged_capacity_rows,
        discharged_capacity_count,
    })
}

/// Invert a monotone predicate over an arbitrary-precision integral grid.
/// Both adjacent observations are retained, including exact boundary ties.
fn lattice_boundary<T>(
    mut lo: Q,
    mut hi: Q,
    mut price: impl FnMut(&Q) -> Result<(bool, T), String>,
) -> Result<(Option<T>, Option<T>), String> {
    let mut strict = None;
    let mut rejected = None;
    let half = proposer::q_ratio_u64(1, 2).map_err(|e| e.to_string())?;
    while !hi.sub(&lo).is_negative() {
        let mid = exact::amount::Rounding::Down.apply(&PosQ::one(), &lo.add(&hi).mul(&half));
        let (passes, point) = price(&mid)?;
        if passes {
            lo = mid.add(&Q::one());
            strict = Some(point);
        } else {
            hi = mid.sub(&Q::one());
            rejected = Some(point);
        }
    }
    Ok((strict, rejected))
}

fn order_spec(terms: &ResolvedVenueTerms, side: Side, quantity: &Q, limit: &Q) -> OrderSpec {
    OrderSpec {
        quantity: quantity.clone(),
        limit: limit.clone(),
        side,
        least_fill: terms.least_fill.clone(),
        price_tick: terms.price_tick.clone(),
    }
}

fn schedules(terms: &ResolvedVenueTerms, mode: LimitMode) -> Result<Vec<FeeSchedule>, String> {
    terms.conditions.limit_mode(mode.post_only, mode.immediate())?;
    terms.fee_schedules(mode.immediate(), mode.post_only).map_err(str::to_owned)
}

/// Project the resolved law onto precisely the roles this wire can reach.
/// The input can include rival modes. A paid observation, funding passage
/// or submission pins only the rules used by its own intervention.
fn funding_terms(terms: &ResolvedVenueTerms, mode: LimitMode) -> Result<Vec<String>, String> {
    terms.reachable_term_ids(mode.immediate(), mode.post_only).map_err(str::to_owned)
}

/// The current and inverse native questions must price exactly the same
/// partition of a posted order, including all possible liquidity roles.
fn order_debit(
    terms: &ResolvedVenueTerms, side: Side, quantity: &Q, limit: &Q, mode: LimitMode,
) -> Result<Q, String> {
    if !terms.cash_claim() || !quantity.is_positive()
        || (side == Side::Sell && !terms.admits_sell)
        || exact::amount::Rounding::Down.apply(&terms.price_tick, limit) != *limit
    {
        return Err("unsupported contract, side or off-grid native limit".into());
    }
    terms.conditions.check_limit(&terms.least_fill, limit, quantity)?;
    claim_partition(terms, side, quantity, limit, mode)
}

/// A recovered prefix can be smaller than the order minimum. The
/// submission is checked once and each prefix still obeys the fill grid.
fn claim_partition(
    terms: &ResolvedVenueTerms, side: Side, quantity: &Q, limit: &Q, mode: LimitMode,
) -> Result<Q, String> {
    let spec = order_spec(terms, side, quantity, limit);
    opt(terms.award_funding()?.debit(&spec, &schedules(terms, mode)?, &terms.balance_grid),
        "native order partition is not funded")
}

/// Cost minorant for grids that vary the number of filled lots.
/// Order minima apply to submission, not to the first filled lot.
fn scalable(
    terms: &ResolvedVenueTerms, side: Side, quantity: &Q, limit: &Q, mode: LimitMode, cap: &Q,
) -> Result<Q, String> {
    let count = opt(exact::funding::least_fills(quantity, &terms.least_fill), "off-grid size")?;
    if count == Q::one() {
        return Ok(cap.clone());
    }
    let one = claim_partition(terms, side, &terms.least_fill.to_q(), limit, mode)?;
    let unit = opt(terms.award_funding()?.outlay(side, limit), "unsupported principal")?;
    Ok(exact::funding::scalable_debit(&count, &one, &unit.mul(quantity), cap, &terms.balance_grid))
}

struct PriceLattice {
    first: Q,
    last: Q,
}

impl PriceLattice {
    fn boundary<T>(
        &self, side: Side, mut price: impl FnMut(&Q) -> Result<(bool, T), String>,
    ) -> Result<(Option<T>, Option<T>), String> {
        lattice_boundary(self.first.clone(), self.last.clone(), |rank| match side {
            Side::Buy => price(rank),
            Side::Sell => price(&self.first.add(&self.last).sub(rank)),
        })
    }
}

/// At fixed native quantity the size rules cut out an interval of
/// ticks. The registered limit is a witness in it. For an uncapped
/// premium, one tick beyond the budget already fails on principal.
fn price_lattice(
    terms: &ResolvedVenueTerms, quantity: &Q, limit: &Q, budget: &Q,
) -> Result<PriceLattice, String> {
    let tick = &terms.price_tick;
    let (mut first, mut last) = if terms.is_binary {
        let max = exact::amount::Rounding::Down.apply(tick, terms.binary_unit()?);
        (Q::zero(), max.over(exact::num::Sign::Pos, tick))
    } else {
        let premium = opt(terms.award_funding()?.outlay(Side::Buy, &tick.to_q()), "invalid premium tick")?;
        let affordable = proposer::qmath::q_div(&budget.max(&Q::zero()), &quantity.mul(&premium))
            .map_err(|e| e.to_string())?;
        let ticks = exact::amount::Rounding::Down.apply(&PosQ::one(), &affordable);
        (Q::one(), ticks.add(&Q::one()))
    };
    let anchor = opt(exact::funding::least_fills(limit, tick), "registered price off grid")?;
    if !terms.is_binary {
        last = last.max(&anchor);
    }
    let allowed = |n: &Q| {
        let price = tick.to_q().mul(n);
        match terms.conditions.check_limit(&terms.least_fill, &price, quantity) {
            Ok(()) => Ok(true),
            Err("outside_order_size" | "nonpositive_order_unit") => Ok(false),
            Err(e) => Err(e.to_owned()),
        }
    };
    if first.sub(&anchor).is_positive() || anchor.sub(&last).is_positive() || !allowed(&anchor)? {
        return Err("no admissible registered price witness".into());
    }
    if !allowed(&first)? {
        first = lattice_boundary(first, anchor.clone(), |n| Ok((!allowed(n)?, n.clone())))?
            .1.ok_or("missing lower price witness")?;
    }
    if !allowed(&last)? {
        last = lattice_boundary(anchor, last, |n| Ok((allowed(n)?, n.clone())))?
            .0.ok_or("missing upper price witness")?;
    }
    Ok(PriceLattice { first, last })
}

fn delivery_partition(
    terms: &ResolvedVenueTerms, exchange: &view::AssetExchange,
    spec: &OrderSpec, mode: LimitMode,
) -> Result<exact::funding::SpotPartition, String> {
    terms.conditions.check_limit(&spec.least_fill, &spec.limit, &spec.quantity)?;
    delivery_prefix(terms, exchange, spec, mode)
}

fn delivery_prefix(
    terms: &ResolvedVenueTerms, exchange: &view::AssetExchange,
    spec: &OrderSpec, mode: LimitMode,
) -> Result<exact::funding::SpotPartition, String> {
    if terms.cash_claim() || terms.short_unbounded || terms.contract_size != exchange.units
        || (spec.side == Side::Sell && !terms.admits_sell)
        || !matches!(terms.order_fold, OrderFeeFoldSpec::PerFill)
    {
        return Err("incompatible physical order or charge fold".into());
    }
    let charges = schedules(terms, mode)?;
    if exchange.fee_asset != exchange.quote
        && charges.iter().any(|s| !matches!(s, FeeSchedule::Zero)) {
        return Err("delivery needs an independent reserve in its charge asset".into());
    }
    opt(exact::funding::spot_partition(
        spec, &exchange.units, &charges, &terms.balance_grid, &Opt::None, false,
    ), "no physical reserve under the declared partition and sale price bounds")
}

/// A fully delivered asset contributes only its future net spendable proceeds.
/// Sales give up a holding, so compare against the value of keeping that lot.
fn physical_threshold(
    terms: &ResolvedVenueTerms,
    exchange: &view::AssetExchange,
    side: Side,
    quantity: &Q,
    limit: &Q,
    opportunity: &Q,
    mode: LimitMode,
) -> Result<Value, String> {
    let spec = order_spec(terms, side, quantity, limit);
    let partition = delivery_partition(terms, exchange, &spec, mode)?;
    let principal = opt(
        exact::funding::spot_exchange(side, quantity, &exchange.units, limit),
        "invalid delivery principal",
    )?;
    let quote_cost = partition.reserve.quote.add(opportunity).sub(&partition.recovered_quote);
    let boundary = match side {
        Side::Buy => json!({
            "net_disposition_total_strictly_above":qs(&quote_cost),
            "net_per_delivered_unit_strictly_above":qs(
                &proposer::qmath::q_div(&quote_cost,&principal.base).map_err(|e| e.to_string())?
            ),
            "requires":"executable disposition, including costs and keeper-confirmed proceeds by the horizon",
        }),
        Side::Sell => json!({
            "forgone_holding_total_strictly_below":qs(&quote_cost.neg()),
            "requires":"owned lot with acquisition basis and a spendable upper bound on its value if held",
        }),
    };
    Ok(json!({
        "base":scoped_key(exchange.base.id()),"quote":scoped_key(exchange.quote.id()),
        "delivered_change":qs(&principal.base),"gross_quote_change":qs(&principal.quote),
        "base_reserve":qs(&partition.reserve.base),"quote_reserve":qs(&partition.reserve.quote),
        "recovered_quote":qs(&partition.recovered_quote),"boundary":boundary,
    }))
}

/// Apply the published order fee fold to a native execution sequence. Empirical
/// accumulation metadata remains available for diagnostics; it does not rewrite that law.
fn evaluate_order_fees(terms: &ResolvedVenueTerms, fills: &[FillTerm]) -> Result<Vec<Q>, String> {
    role_fees(terms, fills, std::iter::repeat_n(view::TermRole::Taker, fills.len()))
}

/// A change of liquidity role selects a new rate, never a new order.
/// Keep one ticket, cumulative cap and rounding account in execution order.
pub(crate) fn role_fees(
    terms: &ResolvedVenueTerms,
    fills: &[FillTerm],
    roles: impl ExactSizeIterator<Item = view::TermRole>,
) -> Result<Vec<Q>, String> {
    if roles.len() != fills.len() {
        return Err("fee fold did not cover execution path".into());
    }
    let mut ticket = false;
    let mut carry = Q::zero();
    let mut charged = Q::zero();
    let mut fees = Vec::with_capacity(fills.len());
    for (fill, role) in fills.iter().zip(roles) {
        let (schedule, trade) = match role {
            view::TermRole::Taker => (&terms.taker_fee, &terms.taker_trade_rounding),
            view::TermRole::Maker => (
                terms.maker_fee.as_ref().ok_or("missing maker fee schedule")?,
                &terms.maker_trade_rounding,
            ),
        };
        let raw = |rate: &Q| opt(
            raw_quadratic_fee(rate, &fill.qty, &fill.yes_price, terms.binary_unit()?),
            "invalid quadratic order fee",
        );
        let fee = match &terms.order_fold {
            OrderFeeFoldSpec::CumulativeCap { rounding, quantum, .. } => {
                let amount = if let FeeSchedule::QuadraticCumulative { rate, .. } = schedule {
                    raw(rate)?
                } else if matches!(schedule, FeeSchedule::Zero) {
                    Q::zero()
                } else {
                    return Err("incompatible cumulative fee law".into());
                };
                let (next, collected, fee) =
                    cumulative_step(&carry, &charged, &amount, *rounding, quantum);
                carry = next;
                charged = collected;
                fee
            }
            OrderFeeFoldSpec::FeeAccumulator => {
                if fill.outlay_price.is_negative() {
                    return Err("negative accumulator principal".into());
                }
                let amount = if let FeeSchedule::QuadraticAccumulator { rate, .. } = schedule {
                    let (rounding, quantum) = trade.as_ref().ok_or("missing trade rounding")?;
                    rounding.apply(quantum, &raw(rate)?)
                } else if matches!(schedule, FeeSchedule::Zero) {
                    Q::zero()
                } else {
                    return Err("incompatible accumulator fee law".into());
                };
                let (next, fee) = accumulator_step(&carry, fill, &amount, &terms.balance_grid);
                carry = next;
                fee
            }
            OrderFeeFoldSpec::PerFill => {
                if let FeeSchedule::FlatTicket { fee } = schedule {
                    if ticket {
                        Q::zero()
                    } else {
                        ticket = true;
                        fee.clone()
                    }
                } else {
                    opt(terms.fill_fee(schedule, &fill.qty, &fill.yes_price), "source fill fee failed")?
                }
            }
        };
        fees.push(fee);
    }
    Ok(fees)
}

/// Public depth consumed at dispatch. The unfilled remainder still
/// belongs to the order and its reserve, but has no displayed liquidity.
struct Displayed {
    fills: Vec<FillTerm>,
    route_uses: Vec<RouteUse>,
    remaining: Q,
}

impl NativeOrder {
    fn displayed(&self, quantity: &Q, limit: Option<&Q>) -> Result<Displayed, String> {
        let mut remaining = quantity.clone();
        let mut fills = Vec::new();
        let mut route_uses = Vec::new();
        for level in &self.levels {
            if remaining.is_zero() || limit.is_some_and(|at| match self.side {
                Side::Buy => q_lt(at, &level.price),
                Side::Sell => q_lt(&level.price, at),
            }) {
                break;
            }
            let qty = remaining.min(&level.capacity);
            if qty.is_zero() {
                continue;
            }
            remaining = checked(exact::conservation::remaining_commitment(&remaining, &qty))?;
            let outlay_price = match &self.binding {
                NativeBinding::Claim { .. } => opt(
                    self.terms.award_funding()?.outlay(self.side, &level.price),
                    "unsupported native principal",
                )?,
                NativeBinding::Delivery(_) => match self.side {
                    Side::Buy => level.price.clone(),
                    Side::Sell => level.price.neg(),
                },
            };
            route_uses.push(RouteUse {
                route_id: level.route_id,
                quantity: qty.clone(),
            });
            fills.push(FillTerm { qty, yes_price: level.price.clone(), outlay_price });
        }
        Ok(Displayed { fills, route_uses, remaining })
    }
}

fn evaluate_order(order: &NativeOrder, quantity: &Q) -> Result<Option<SelectedOrder>, String> {
    if quantity.is_zero() {
        return Ok(None);
    }
    let Displayed { fills, route_uses, remaining } = order.displayed(quantity, None)?;
    if !remaining.is_zero() {
        return Err("native sweep exceeds current source depth".to_owned());
    }
    // A displayed or improved fill price can lie between legal limit ticks. The order must
    // still be expressible on its declared grid and reach every quoted fill in this sweep.
    let last = &fills.last().ok_or("missing marginal execution")?.yes_price;
    let limit = match order.side {
        Side::Buy => exact::amount::Rounding::Up.apply(&order.terms.price_tick, last),
        Side::Sell => exact::amount::Rounding::Down.apply(&order.terms.price_tick, last),
    };
    let fees = evaluate_order_fees(&order.terms, &fills)?;
    let gross_fee = sum(fees);
    let rebate = if let Some(rebate) = &order.terms.taker_rebate {
        opt(
            eval_rebate(&gross_fee, &rebate.rate, rebate.rounding, &rebate.quantum),
            "source rebate failed",
        )?
    } else {
        Q::zero()
    };
    let worst_debit = order_debit(&order.terms, order.side, quantity, &limit, LimitMode::IOC)?;
    let quoted_outlay = sum(fills.iter().map(|f| f.qty.mul(&f.outlay_price)));
    let fee_and_slippage_bound = worst_debit.sub(&quoted_outlay).max(&gross_fee);
    Ok(Some(SelectedOrder {
        id: order.id.clone(),
        origin: order.origin.clone(),
        account: order.account.clone(),
        listing: order.listing.clone(),
        side: order.side,
        quantity: quantity.clone(),
        limit_price: limit,
        gross_fee,
        rebate,
        fee_and_slippage_bound,
        worst_debit,
        route_uses,
        provenance: order.provenance_for(&funding_terms(&order.terms, LimitMode::IOC)?),
    }))
}

fn executable_candidate(
    input: &EconomicInput,
    problem: &CompiledProblem,
    quantities: &[Q],
    declared: &[bool],
) -> Result<(Vec<Q>, Vec<SelectedOrder>), String> {
    let (matrix, bounds) = problem.constraints();
    let mut candidate = vec![Q::zero(); matrix.columns];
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
                payoff = sum(f
                    .holdings
                    .iter()
                    .zip(&f.outcomes[world])
                    .map(|(h, p)| claim_value(h, p)));
                for &i in &problem.orders_by_factor[factor_index] {
                    let order = &input.orders[i];
                    {
                        let change = checked(order.terms.award_funding()?.position(order.side, &quantities[i]))?;
                        payoff = payoff.add(&claim_value(&change, &f.outcomes[world][order.claim_index()?.1]));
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
        sparse_matrix_vector(matrix, &candidate),
        "native candidate and sparse constraint dimensions disagree",
    )?;
    for (i, (bound, used)) in bounds.iter().zip(native_use).enumerate() {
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

pub fn decide_input(input: &EconomicInput) -> EconomicDecision {
    decide_input_conditioned(input, None)
}

fn decide_input_conditioned(
    input: &EconomicInput,
    law: Option<&shadow::JointValuation<'_>>,
) -> EconomicDecision {
    let assets: BTreeMap<_, _> = input
        .pools
        .iter()
        .map(|p| (scoped_key(p.asset.id()), p.asset.clone()))
        .collect();
    if assets.len() <= 1 {
        return decide_currency_input(input, law, law.is_none());
    }
    let mut decision = initial_decision(input, law.is_none());
    if law.is_some() {
        shadow::identify(&mut decision);
    }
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
            let NativeBinding::Claim {factor: old, claim} = &order.binding else { continue };
            if let Some(&factor) = factor_map.get(old) {
                let mut order = order.clone();
                order.binding = NativeBinding::Claim { factor, claim: *claim };
                orders.push(order);
            }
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
            route_scope: input.route_scope.clone(),
            public_valuation: input.public_valuation.clone(),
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
            authorized_loss_room: if input.authorized_loss_asset.as_ref() == Some(asset) {
                input.authorized_loss_room.clone()
            } else {
                None
            },
            authorized_loss_asset: input.authorized_loss_asset.clone(),
            reservation_coverage_complete: input.reservation_coverage_complete,
        };
        let result = decide_currency_input(&native, law, true);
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
            if let Some(scope) = complete.get("credal_scope") {
                result.input_identity["credal_scope"] = scope.clone();
            }
            let key = if result.terminal_cash.is_some() { "terminal_problem" } else { "growth_problem" };
            if let Some(problem) = complete.get(key) {
                result.input_identity[key] = json!({
                    "matrix_rows":problem["matrix_rows"],
                    "matrix_columns":problem["matrix_columns"],
                    "nonzeros":problem["nonzeros"]});
            }
            complete
        })
        .collect();
    decision.input_identity["native_currency_problems"] = Value::Array(currency_identities);
    if let Some(task) = &input.policy {
        let policy = task.declaration();
        if policy.evidence.is_empty() {
            decision
                .admission_reasons
                .push("whole-policy source correspondence is absent".to_owned());
        } else {
            match task.solve() {
                Ok(checked) => {
                    decision.policy = Some(checked);
                    decision.policy_evidence = policy.evidence.clone();
                }
                Err(reason) => decision.failure = Some(reason.to_string()),
            }
        }
    }
    decision
}

/// Consume a fresh compilation without retaining a second copy of its source graph while the
/// global solve runs. The immutable-input API remains available for callers doing model studies.
pub fn decide_input_owned(mut input: EconomicInput) -> EconomicDecision {
    let profile = EconomicProfile::new();
    profile.mark("decision_owned_begin");
    // The large source graph is moved, but unresolved signed holding bases still affect
    // the meaning of the numerical bracket while it is being constructed.
    let holding_identity = match input.identity.get("unresolved_holding_bases") {
        Some(bases) => json!({"unresolved_holding_bases":bases}),
        None => json!({}),
    };
    let source = std::mem::replace(&mut input.identity, holding_identity);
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

fn initial_decision(input: &EconomicInput, retain_source_identity: bool) -> EconomicDecision {
    scoped_decision(input,retain_source_identity,None)
}
fn scoped_decision(input:&EconomicInput,retain_source_identity:bool,native:Option<&view::Key>)->EconomicDecision{
    // Missing terms can affect every pool of their liable account. An
    // unrelated account outside this opening has no such claim on it.
    let held_here = |record: &Value| native.is_none_or(|unit| {
        input.pools.iter().any(|pool| {
            scoped_key(pool.asset.id()) == *unit && record["origin"] == pool.origin
                && record["account"] == pool.account
                && (record["asset"].is_null() || record["asset"] == name(pool.asset.id()))
        })
    });
    let holding_basis_conditional = input.identity["unresolved_holding_bases"]
        .as_array()
        .is_some_and(|records| records.iter().any(held_here))
        || input.factors.iter().any(|factor| {
            native.is_none_or(|unit| scoped_key(factor.asset.id()) == *unit) &&
            factor.authority.iter().any(|source| {
                source.get("unresolved_holding_basis").is_some_and(|basis| {
                    basis.as_array().is_some_and(|records| records.iter().any(held_here))
                })
            })
        });
    let mut decision = EconomicDecision {
        cut: input.cut,
        public_valuation: input.public_valuation.clone(),
        input_identity: if retain_source_identity {
            input.identity.clone()
        } else {
            json!({})
        },
        selected: Vec::new(),
        selected_declarations: Vec::new(),
        portfolio: None,
        terminal_cash: None,
        policy: None,
        intervention: None,
        activation:None,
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
    };
    if input.pools.iter().filter(|pool|native.is_none_or(|a|*a==scoped_key(pool.asset.id()))).any(|pool| {
        pool.evidence
            .get("capital_environment")
            .and_then(Value::as_str)
            != Some("production")
    }) {
        decision.admission_reasons.push("recorded account attestations lack source-bound production capital-environment correspondence; they are not an established live bankroll".to_owned());
    }
    if holding_basis_conditional {
        decision.admission_reasons.push("the static bracket is conditional on holdings whose source-bound payoff and fixed cash entitlement are unestablished".to_owned());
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
        Some(task) => task.identity(),
        None => Value::Null,
    };
    decision.input_identity["native_domain"] = json!({"pools":input.pools.len(),"orders":input.orders.len(),"factors":input.factors.len(),"resources":input.resources.len(),"routes":input.routes.len(),
        "declared_actions":input.declarations.len(),"probability_family":"full simplex on declared native support", "normalization":"current keeper total cash in this native currency; no net-liquidation proxy",
        "capital_domain":"recorded account attestations; no production/simulation identity or live-bankroll aggregate is inferred",
        "holding_basis_conditional":holding_basis_conditional,
        "holding_interpretation":"source-bound quantity times the declared unit payoff plus its fixed cash entitlement; any missing native correspondence remains an explicit obligation"});
    if let Some(pool) = input.pools.first() {
        if input.pools.iter().all(|p| p.asset == pool.asset) {
            decision.input_identity["native_currency"] = name(pool.asset.id());
        }
    }
    decision
}

fn decide_currency_input(
    input: &EconomicInput,
    law: Option<&shadow::JointValuation<'_>>,
    retain_source_identity: bool,
) -> EconomicDecision {
    let profile = EconomicProfile::new();
    profile.mark("currency_decision_begin");
    let mut decision = initial_decision(input, retain_source_identity);
    if law.is_some() {
        shadow::identify(&mut decision);
    }
    let result = (|| -> Result<(), String> {
        verify_used_liquidity(input, &[])?;
        let mut problem = compile_problem(input)?;
        let proposal = match &problem.objective {
            Objective::Growth(growth) => solve_static_portfolio(growth, problem.native_columns),
            Objective::Cash { matrix, bounds, cost, .. } => {
                proposer::sparse_portfolio::solve_with_slack_basis(
                    matrix, bounds, cost, problem.native_columns,
                )
            }
        }.map_err(|e| e.to_string())?;
        let joint = if let (Some(law), Objective::Growth(_)) = (law, &problem.objective) {
            shadow::condition_problem(input, &mut problem, law)?;
            let growth = problem.growth()?;
            // Accuracy is stated in native settlement units and retained in the checked
            // bracket; it does not remove a world, order, route or portfolio coordinate.
            let cash_quantum = match input
                .orders
                .iter()
                .map(|o| o.terms.balance_grid.to_q())
                .reduce(|a, b| a.min(&b))
            {
                Some(value) => value,
                None => Q::one(),
            };
            let accuracy = cash_quantum.over(exact::num::Sign::Pos, &growth.bankroll);
            Some(
                proposer::sparse_portfolio::propose_joint_portfolio(
                    growth,
                    problem.native_columns,
                    &proposal.primal,
                    1,
                    &accuracy,
                )
                .map_err(|e| e.to_string())?,
            )
        } else {
            None
        };
        if let Some(joint) = &joint {
            decision.input_identity["joint_search"] = json!({
                "iterations":joint.iterations,"pivots":joint.pivots,
                "log_terms":joint.certificate.witness.log_terms,
                "status":match joint.status {
                    proposer::sparse_portfolio::JointSearchStatus::GapSatisfied => "checked_gap_satisfied",
                    proposer::sparse_portfolio::JointSearchStatus::RepeatedUpperCut => "repeated_upper_cut_with_checked_bracket",
                },
                "relaxation_lower":qs(&joint.certificate.checked.lower),
                "relaxation_upper":qs(&joint.certificate.checked.upper)
            });
        }
        let (matrix, bounds) = problem.constraints();
        profile.mark(&format!(
            "sparse_problem_rows_{}_columns_{}_nnz_{}",
            matrix.rows, matrix.columns, matrix.coefficients.len()
        ));
        // The two objectives cite the same exact constraints. Persist
        // the numerical instance even when all coordinates are zero.
        let (key, mut instance) = match &problem.objective {
            Objective::Growth(g) => ("growth_problem", json!({
                "bankroll":qs(&g.bankroll.to_q()), "base_cash":identity::vector(&g.base_cash),
                "cash_flow":identity::rows(&g.cash_flow),
                "fixed_cost":identity::vector(&g.fixed_cost),
                "unit_cost":identity::rows(&g.unit_cost),
                "continuation":identity::vector(&g.continuation),
                "credal":{"a":identity::rows(&g.credal.a),"b":identity::vector(&g.credal.b),
                    "projection":identity::rows(&g.credal.projection)}
            })),
            Objective::Cash { reference, holding, cost, .. } => {
                decision.input_identity["native_domain"]["normalization"] =
                    json!("signed terminal cash in the native unit");
                decision.input_identity["credal_scope"] =
                    json!("minimum across full declared payout support");
                ("terminal_problem", json!({"opening":qs(reference), "holding":qs(holding),
                    "minimize":identity::vector(cost)}))
            }
        };
        instance["matrix_rows"] = json!(matrix.rows);
        instance["matrix_columns"] = json!(matrix.columns);
        instance["nonzeros"] = json!(matrix.coefficients.len());
        instance["a"] = identity::matrix(matrix);
        instance["b"] = identity::vector(bounds);
        instance["rows"] = json!(problem.row_labels);
        instance["discharged_capacity_rows"] = json!({
            "encoding":"kind_colon_id_comma_remaining_rational_lines_v1",
            "count":problem.discharged_capacity_count,"entries":problem.discharged_capacity_rows,
            "verifier":"exact::sparse::check_sparse_primal, zero equality rows and all remaining capacities as nonnegative primal coordinates"
        });
        decision.input_identity[key] = instance;
        profile.mark(&format!(
            "sparse_simplex_checked_pivots_{}",
            proposal.pivots
        ));
        let proposed = match &joint {
            Some(joint) => &joint.primal,
            None => &proposal.primal,
        };
        let mut quantities = Vec::new();
        for (order, columns) in input.orders.iter().zip(&problem.order_columns) {
            let total = sum(columns.levels.iter().map(|&c| proposed[c].clone()));
            quantities.push(if input.reservation_coverage_complete {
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
            .map(|&c| input.reservation_coverage_complete && !q_lt(&proposed[c], &Q::one()))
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
            checked(check_sparse_primal(matrix, bounds, &candidate))?;
            break (candidate, selected);
        };
        let certificate = match &problem.objective {
            Objective::Growth(growth) => {
                let certificate = match &joint {
                    Some(joint) => proposer::sparse_portfolio::recertify_joint_portfolio(
                        growth, &candidate, &joint.certificate, problem.native_columns,
                        joint.certificate.witness.log_terms,
                    ),
                    None => certify_static_portfolio(growth, &candidate, &proposal, 12),
                }.map_err(|e| e.to_string())?;
                Some(certificate)
            }
            Objective::Cash { reference, holding, cost, .. } => {
                let checked = checked(exact::sparse::check_sparse_lp(
                    matrix, bounds, cost, &candidate, &proposal.dual,
                ))?;
                decision.terminal_cash = Some(TerminalCash {
                    reference: reference.clone(),
                    holding: holding.clone(),
                    lower: holding.sub(&checked.primal_objective),
                    upper: holding.sub(&checked.dual_objective),
                    candidate: candidate.clone(),
                    dual: proposal.dual,
                });
                decision.admission_reasons.push(
                    "positive opening wealth required for a log-growth comparison".into(),
                );
                None
            }
        };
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
        if let Some(proof) = &certificate {
            decision.pool_shadow_prices = input.pools.iter().enumerate()
                .map(|(i, p)| (p.id, proof.witness.portfolio_dual[i].neg()))
                .collect();
        }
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
            let columns = local.iter().map(|(_, o)| o.claim_index().map(|(_, j)| j))
                .collect::<Result<Vec<_>, _>>()?;
            let world_payoffs: Vec<Vec<Q>> = factor
                .outcomes
                .iter()
                .map(|world| columns.iter().map(|&j| world[j].clone()).collect())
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
            decision.admission_reasons.push("release paths and calibrated persistent transition laws are not established at this cut".to_owned());
        }
        decision.selected = selected;
        decision.portfolio = certificate;
        if let Some(task) = &input.policy {
            let policy = task.declaration();
            decision.admission_reasons.push("model-relative policy requires source-compiled correspondence before economic admission".to_owned());
            if policy.evidence.is_empty() {
                return Err("policy requires source-bound support, release time, laws and information classes".to_owned());
            }
            decision.policy = Some(task.solve()?);
            decision.policy_evidence = policy.evidence.clone();
            let checked = decision.policy.as_ref().expect("policy was checked");
            let active: BTreeSet<String> = policy
                .model
                .actions
                .iter()
                .enumerate()
                .filter(|(i, a)| {
                    a.from_state == policy.initial_state
                        && checked.probabilities()[*i].is_positive()
                })
                .map(|(i, _)| policy.action_ids[i].clone())
                .collect();
            let selected: BTreeSet<String> = decision
                .selected
                .iter()
                .map(|a| a.id.clone())
                .chain(decision.selected_declarations.iter().cloned())
                .collect();
            // A source reference alone does not establish a prospective transition model.
            // Preserve the checked model-relative policy and name the exact production seam;
            // no arbitrary `evidence` JSON or solver success flag can authorize a paid act.
            if pools_conserved
                && loss_allowed
                && active == selected
                && checked.lower().is_positive()
            {
                obligation(
                    &mut decision.obligations,
                    "policy-native-binding",
                    "source-compiled correspondence for every selected act, elapsed time, information state and calibrated persistent law",
                    json!({"cut":input.cut,"action_ids":policy.action_ids}),
                );
            }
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
                    value.insert("acquisition".to_owned(), obligation.acquisition());
                    Value::Object(value)
                })
                .collect(),
        );
        output
    }

    fn outcome_fields(&self) -> Value {
        let credal_scope = match self.input_identity.get("credal_scope") {
            Some(scope) => scope.clone(),
            None => json!("full probability simplex on the declared native support; no calibrated restrictions or time-normalized rate is inferred"),
        };
        let mut fields = json!({"schema":1,"cut":self.cut,
            "input_identity_ref":self.input_identity.get("input_identity_ref"),
            "native_currency":self.input_identity.get("native_currency"),
            "native_domain":self.input_identity.get("native_domain"),
            "problem_dimensions":self.input_identity.get("growth_problem").or_else(|| self.input_identity.get("terminal_problem")).map(|p|json!({"rows":p["matrix_rows"],"columns":p["matrix_columns"],"nonzeros":p["nonzeros"]})),
            "native_currency_results":null,
            "objective":"static completed-portfolio log wealth on full declared payout support; native continuous relaxation upper",
            "credal_scope":credal_scope,
            "execution_condition":"complete quoted fills; any-fill solvency checked separately; unconditional growth requires bound policy model",
            "admitted":self.admitted,"admission_reasons":self.admission_reasons,"failure":self.failure,
            "partial_fill_floor":self.partial_fill_floor.as_ref().map(qs),
            "growth":self.portfolio.as_ref().map(|p|json!({"lower":qs(&p.checked.lower),"upper":qs(&p.checked.upper),"gap":qs(&p.checked.gap),
                "candidate":identity::vector(&p.witness.candidate),"wealth":identity::vector(&p.checked.candidate_wealth),
                "reference":identity::vector(&p.witness.reference),"probability_dual":identity::vector(&p.witness.probability_dual),
                "adverse_lifts":identity::rows(&p.witness.adverse_lifts),
                "mixture":identity::vector(&p.witness.mixture),"adverse_law":identity::vector(&p.checked.adverse_law),
                "portfolio_dual":identity::vector(&p.witness.portfolio_dual),"maximum_gap":qs(&p.witness.maximum_gap),"log_terms":p.witness.log_terms})),
            "policy":self.policy.as_ref().map(|p|p.receipt(&self.policy_evidence)),
            "selected_orders":self.selected.iter().map(|o|json!({"id":o.id,"origin":o.origin,"account":o.account,"listing":name(o.listing.id()),
                "side":if matches!(o.side,Side::Buy){"buy"}else{"sell"},"quantity":qs(&o.quantity),"limit_price":qs(&o.limit_price),
                "quoted_gross_fee":qs(&o.gross_fee),"quoted_rebate":qs(&o.rebate),"fee_and_slippage_bound":qs(&o.fee_and_slippage_bound),"worst_debit":qs(&o.worst_debit),"source":o.provenance.to_json(),
                "route_uses":o.route_uses.iter().map(|u|json!({"route_id":u.route_id,"quantity":qs(&u.quantity)})).collect::<Vec<_>>() })).collect::<Vec<_>>(),
            "selected_declarations":self.selected_declarations,
            "shared_resource_use":self.resource_used.iter().map(|(id,q)|json!({"resource_id":id,"quantity":qs(q)})).collect::<Vec<_>>(),
            "pool_shadow_prices":self.pool_shadow_prices.iter().map(|(id,q)|json!({"pool_id":id,"price":qs(q),"unit":"log wealth per native cash unit"})).collect::<Vec<_>>(),
            "funding_path":self.funding.iter().map(|(id,q)|json!({"pool_id":id,"upfront_gross_reserve":qs(q),"release":"requires source declaration or conserved posting closure"})).collect::<Vec<_>>(),
            "obligations":null});
        if let Some(cash) = &self.terminal_cash {
            fields["objective"] = json!("minimum terminal cash in the native unit on declared support");
            fields["terminal_cash"] = json!({
                "opening":qs(&cash.reference), "holding":qs(&cash.holding),
                "lower":qs(&cash.lower), "upper":qs(&cash.upper),
                "gap":qs(&cash.upper.sub(&cash.lower)),
                "candidate":identity::vector(&cash.candidate),
                "portfolio_dual":identity::vector(&cash.dual),
            });
        }
        if let Some(policy) = &self.intervention {
            fields["intervention"] = policy.receipt();
        }
        if let Some(a)=&self.activation {
            fields["policy"]=a.receipt();
            fields["objective"]=json!("risk-budgeted native log-growth and paired holding contrast");
            fields["execution_condition"]=json!("common-horizon whole-action envelope; only reconciled quantity events receive a recovery floor; independent custody admission per wire");
            fields["execution"]=json!(a.manifest);
            fields["certificate"]=json!(a.certificate);
        }
        fields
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
                        writer
                            .write_all(&obligation.acquisition_json)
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

    fn off_tick_order(side: Side) -> NativeOrder {
        let listing = Agreement::of(exact::name::Scoped::of(b"native", b"claim"));
        let cent = PosQ::unit_fraction(exact::num::PosMag::from_u64(100).expect("100"));
        NativeOrder {
            id: "native-order".to_owned(),
            kind: "take".to_owned(),
            origin: "native".to_owned(),
            account: "account".to_owned(),
            listing: listing.clone(),
            side,
            pool_id: 1,
            terms: ResolvedVenueTerms {
                origin: "native".to_owned(),
                is_binary: true,
                short_unbounded: false,
                admits_sell: true,
                full_payout: Some(Q::one()),
                measured: None,
                conditions: view::terms::OrderConditions::default(),
                contract_size: Q::one(),
                least_fill: PosQ::one(),
                price_tick: cent.clone(),
                balance_grid: cent,
                taker_fee: FeeSchedule::Zero,
                maker_fee: Some(FeeSchedule::Zero),
                maker_error: None,
                order_fold: OrderFeeFoldSpec::PerFill,
                taker_rebate: None,
                flat_ticket_fee: Q::zero(),
                taker_rate: Q::zero(),
                maker_rate: Some(Q::zero()),
                taker_trade_rounding: None,
                maker_trade_rounding: None,
                term_ids_used: vec!["declared-cent-limit-grid".to_owned()],
                fee_term_roles: BTreeMap::new(),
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
            binding: NativeBinding::Claim { factor: 0, claim: 0 },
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
        let bases = input.identity["unresolved_holding_bases"]
            .as_array()
            .expect("basis identities");
        assert_eq!(bases.len(), 2);
        assert!(bases
            .iter()
            .any(|basis| basis["account"] == "negative" && basis["quantity"] == "-2"));
        assert!(bases
            .iter()
            .any(|basis| basis["account"] == "positive" && basis["quantity"] == "2"));
        assert!(input
            .obligations
            .iter()
            .any(|need| need.required
                == "source-bound signed-position payoff and collateral cash basis"));

        let borrowed = decide_input(&input);
        let owned = decide_input_owned(input.clone());
        assert_eq!(
            owned.input_identity["native_domain"]["holding_basis_conditional"],
            true
        );
        assert_eq!(
            crate::persistence::canonical_payload(&borrowed).expect("borrowed decision"),
            crate::persistence::canonical_payload(&owned).expect("owned decision"),
            "moving the source graph cannot erase its holding-basis qualification"
        );

        let mut netted = constant_capacity_input(Q::zero());
        netted.factors.push(PayoffFactor {
            id: "same-claim".to_owned(),
            asset,
            claims: vec![listing],
            outcomes: vec![vec![Q::zero()], vec![Q::one()]],
            holdings: vec![ClaimPosition {
                quantity: Q::zero(),
                cash_entitlement: Q::zero(),
            }],
            authority: vec![json!({"unresolved_holding_basis":bases})],
        });
        assert_eq!(
            initial_decision(&netted, true).input_identity["native_domain"]
                ["holding_basis_conditional"],
            true
        );
    }

    fn constant_capacity_input(reserved: Q) -> EconomicInput {
        let asset = Asset::of(exact::name::Scoped::of(b"unit", b"cash"));
        EconomicInput {
            cut: 1,
            route_scope: None,
            public_valuation: None,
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
            problem.growth().unwrap().portfolio_a.rows, 1,
            "only the cash-pool row remains"
        );
        let solution = solve_static_portfolio(problem.growth().unwrap(), problem.native_columns)
            .expect("exact idle optimum");
        assert!(solution.objective.is_zero());
        assert!(
            compile_problem(&constant_capacity_input(Q::from_u64(3))).is_err(),
            "an unused but over-reserved resource must still be refuted"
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
            holdings: vec![ClaimPosition {
                quantity: Q::zero(),
                cash_entitlement: Q::zero(),
            }],
            authority: vec![json!({"control":"complete unit claim support"})],
        });
        input.orders.push(order);
        let problem = compile_problem(&input).expect("native sparse input");
        let (candidate, selected) =
            executable_candidate(&input, &problem, &[Q::one()], &[]).expect("native sweep");
        assert_eq!(selected.len(), 1);
        assert_eq!(problem.growth().unwrap().portfolio_a.rows, 7);
        assert_eq!(problem.discharged_capacity_count, 0);
        // Independent known amounts: a one-unit .199 fill needs a legal .20 BUY limit;
        // gross funding leaves .80 cash and consumes one unit from each capacity of two.
        let cash_remaining = exact::decimal::read(b"0.8", exact::decimal::Exponents::None)
            .expect("exact cash remainder");
        assert!(candidate[problem.native_columns] == cash_remaining);
        assert!(candidate[problem.native_columns + 1] == Q::one());
        assert!(candidate[problem.native_columns + 2] == Q::one());
        checked(check_sparse_primal(
            &problem.growth().unwrap().portfolio_a,
            &problem.growth().unwrap().portfolio_b,
            &candidate,
        ))
        .expect("all native rows establish the executed candidate");
        let mut forged = candidate;
        forged[problem.native_columns + 1] = Q::from_u64(2);
        assert!(checked(check_sparse_primal(
            &problem.growth().unwrap().portfolio_a,
            &problem.growth().unwrap().portfolio_b,
            &forged,
        ))
        .is_err());
    }

    #[test]
    fn prepaid_sell_keeps_native_cash_and_claim_without_changing_terminal_wealth() {
        let mut input = constant_capacity_input(Q::zero());
        let order = off_tick_order(Side::Sell);
        input.factors.push(PayoffFactor {
            id: "prepaid-complement".to_owned(),
            asset: input.pools[0].asset.clone(),
            claims: vec![order.listing.clone()],
            outcomes: vec![vec![Q::zero()], vec![Q::one()]],
            holdings: vec![ClaimPosition {
                quantity: Q::zero(),
                cash_entitlement: Q::zero(),
            }],
            authority: vec![json!({"control":"fully paid binary claim algebra"})],
        });
        input.orders.push(order);
        let problem = compile_problem(&input).expect("native complement input");
        let (candidate, selected) =
            executable_candidate(&input, &problem, &[Q::one()], &[]).expect("native sweep");
        let column = problem.order_columns[0].levels[0];
        // The observed YES quote is .199, so opening its NO complement pays .801.
        // Its legal .19 SELL limit reserves .81; the .009 difference remains funded.
        assert_eq!(qs(&problem.growth().unwrap().cash_flow[0][column]), "-801/1000");
        assert_eq!(qs(&selected[0].worst_debit), "81/100");
        assert_eq!(qs(&candidate[problem.order_columns[0].fee]), "9/1000");
        let native = checked(funded_binary_claim(Side::Sell, &Q::one(), &Q::one()))
            .expect("prepaid complement");
        for (payoff, expected) in [(Q::zero(), "119/100"), (Q::one(), "19/100")] {
            let wealth = Q::one()
                .add(&problem.growth().unwrap().cash_flow[0][column])
                .sub(&candidate[problem.order_columns[0].fee])
                .add(&claim_value(&native, &payoff));
            // Independent signed-YES representation: opening cash 1 + proceeds .199
            // - funded limit slack .009 - YES payoff gives exactly the same result.
            let previous = Q::one()
                .add(&input.orders[0].levels[0].price)
                .sub(&candidate[problem.order_columns[0].fee])
                .sub(&payoff);
            assert_eq!(qs(&wealth), expected);
            assert!(wealth == previous);
        }
    }

    #[test]
    fn zero_net_quantity_does_not_erase_prepaid_claim_value() {
        let mut input = constant_capacity_input(Q::zero());
        let listing = Agreement::of(exact::name::Scoped::of(b"unit", b"claim"));
        let yes = checked(funded_binary_claim(Side::Buy, &Q::one(), &Q::one())).expect("YES claim");
        let no = checked(funded_binary_claim(Side::Sell, &Q::one(), &Q::one())).expect("NO claim");
        let paired = claim_after(&yes, &no);
        assert!(paired.quantity.is_zero());
        assert!(paired.cash_entitlement == Q::one());
        input.factors.push(PayoffFactor {
            id: "paired-rights".to_owned(),
            asset: input.pools[0].asset.clone(),
            claims: vec![listing],
            outcomes: vec![vec![Q::zero()], vec![Q::one()]],
            holdings: vec![paired],
            authority: vec![json!({"control":"one YES and one NO retain their dollar claim"})],
        });
        let problem = compile_problem(&input).expect("complete paired payoff");
        assert!(problem.factor_baseline[0] == Q::one());
        assert!(problem.growth().unwrap().base_cash[0] == Q::from_u64(2));
        input.factors[0].holdings[0].cash_entitlement = Q::zero();
        let discarded = compile_problem(&input).expect("deliberately discarded entitlement");
        assert!(discarded.factor_baseline[0].is_zero());
        assert!(discarded.growth().unwrap().base_cash[0] == Q::one());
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
        assert!(Arc::ptr_eq(
            &input.obligations[0].acquisition_json,
            &copy.obligations[0].acquisition_json
        ));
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
        assert_eq!(
            complete_bytes,
            serde_json::to_vec(&decision.to_json()).unwrap()
        );
        assert_eq!(
            complete["obligations"][0]["acquisition"],
            json!({
                "bytes":[0,255,10], "raw":"unchanged\nsource\"bytes"
            })
        );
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
        assert!(decision
            .write_outcome_json_with_fields(&mut rejected, &extra)
            .is_err());
        assert!(
            rejected.is_empty(),
            "metadata collisions reject before output"
        );
    }
}
