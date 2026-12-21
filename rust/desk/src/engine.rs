//! Single-process in-memory decision engine (`desk::Engine`) over ONE canonical [`view::Folded`].
//!
//! Operates directly on the single canonical `View` + `Market` alongside in-process System One
//! (`SemanticSnapshot`, `withheld == 0` by construction) and `Z*` (`&[Arc<Bound>]`) with zero
//! duplicate `View`/`Market` copies, zero SHM rings, zero catalog Unix sockets, and zero
//! `SemanticLedgerSnap` duplication. Live execution and deterministic tape replay invoke the exact
//! same `observe_step` + `decide` transition.

mod inputs;

use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::sync::Arc;
use std::time::Duration;

use exact::instant::UtcInstant;
use exact::name::{Agreement, Scoped as Name};
use exact::num::{Int, PosQ, Sign, Q};
use exact::schema::Side;
use proposer::factored::envelope::{cash_difference_floor, Goal};
pub use reading::semantic::direct::SemanticSnapshot;
use reading::outcome::Compiler;
use reading::semantic::{
    egraph::LoweredJointRelation,
    live::DecisionCensus,
};
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use tape::blob::BlobStore;
use tape::record::{Envelope, Record};
use view::{
    scoped_key, Act, DecisionRef, Folded, GuardSource, Key, OrderRequest, QuoteGuard,
    SemanticGuard, SourceResolution, Stamp, View,
};

use crate::markout::{latency::Routes, Fold as Markout};
use crate::outcome::{
    credal::{source_risk, Accrual, CredalSet, Law, OrderRef, SystemLaws},
    fills::{FillIndex, FillLaws, Fills},
    forecast::reader::Bound,
    joint::{
        self, Column, ComponentQuery, Decision, Joint, LawBook, PricingCut, SearchBudget, Source,
        Tier,
    },
    menu::{ActKind, Menu, MenuState, Projector, Scoped},
    observation::{
        q_f64, ConditionalLaw, Fixings, Forecast, ForecastDelta, Head as ObservationHead,
    },
    reward::{Anchors, RewardIndex, Rewards},
    sleeve::{AttributedOrder, ForecastAttribution, Sleeve, SleeveLedger, SleeveOrderRecord},
    world::{BankrollIndex, BankrollState, WorkingOrder},
};

// classified(wire_fact): SemArb joint-menu decision witness schema version
const MENU_VERSION: u64 = 2;
// classified(wire_fact): seconds per hour for hourly modeled return reporting
const SECONDS_PER_HOUR: u64 = 3_600;
// classified(wire_fact): 128-bit truncated SHA-256 client order ID prefix (16 bytes = 32 hex chars)
const CLIENT_ID_BYTES: usize = 16;
// classified(wire_fact): nanoseconds per second
const NS_PER_SEC_F64: f64 = 1_000_000_000.0;
// classified(wire_fact): 10^12 picounits per second scale for observed equity log-rate rendering
const RATE_SCALE_F64: f64 = 1_000_000_000_000.0;
// classified(wire_fact): decimal places corresponding to 10^12 rate scale
const RATE_SCALE_DECIMALS: u8 = 12;
// classified(wire_fact): safe upper magnitude strictly inside signed 64-bit integer range
const MAX_SAFE_I64_F64: f64 = 9.0e18;

/// Per-account `(origin, account)` total numeraire equity (owned cash + held principal basis).
pub type AccountEquity = BTreeMap<(String, String), Q>;

/// One trigger-conditioned [`ConditionalLaw`] branch emitted alongside an active island decision.
/// Held in memory by the runtime `BranchReactor` watching ONE [`view::Market`], firing `requests`
/// only when `guards` remain satisfied and the trigger crosses before `valid_until_ns`.
#[derive(Clone)]
pub struct ArmedBranch {
    pub valid_until_ns: u64,
    pub guards: Vec<QuoteGuard>,
    pub requests: Vec<OrderRequest>,
}

/// One certified island decision produced by [`Engine::decide`] or [`PreparedCut::solve`], ready
/// for durable tape recording (`Record::EconomicDecision`), immediate dispatch of `active_requests`
/// to `capture::orders`, and arming of `conditional_branches` on the in-memory `BranchReactor`.
pub struct DecisionOutput {
    pub cut: u64,
    pub scope_key: String,
    pub scope_origins: BTreeSet<String>,
    pub menu_digest: [u8; 32],
    pub record: Value,
    pub active_requests: Vec<OrderRequest>,
    pub conditional_branches: Vec<ArmedBranch>,
    pub attribution: Vec<AttributedOrder>,
    pub equity: AccountEquity,
    pub at_ns: Q,
}

/// Compact per-`(origin, listing)` semantic guard facts extracted from ONE [`View`] +
/// [`SemanticSnapshot`] during [`Engine::prepare_cut`], enabling [`PreparedCut::solve`] to run
/// completely off `"one-view"` without borrowing [`Folded`].
struct ListingGuardFacts {
    declarations: Vec<(Vec<u8>, [u8; 32])>,
    sources: Vec<(Key, [u8; 32])>,
    valid_until_ns: Option<u64>,
}

/// Self-contained, `Send` decision snapshot prepared on `"one-view"` by [`Engine::prepare_cut`]
/// and solved off `"one-view"` via [`PreparedCut::solve`] so `proposer` search never blocks
/// `GuardBook` cancels or order admission (`ACCEPTANCE.md` B3).
pub struct PreparedCut {
    cut: u64,
    chain: [u8; 32],
    issued: Stamp,
    at_ns: Q,
    cash: Q,
    rate: Option<Q>,
    equity: AccountEquity,
    dirty_islands: Vec<Island>,
    retired_outputs: Vec<DecisionOutput>,
    credal: Arc<CredalSet>,
    forecast_delta: ForecastDelta,
    fixings: Arc<Fixings>,
    dependencies: Arc<BTreeMap<(String, Key), Vec<QuoteGuard>>>,
    conditional: Vec<ConditionalLaw>,
    by_engine: BTreeMap<String, u64>,
    observation_digest: [u8; 32],
    fill_laws: FillLaws,
    active_zstar: Vec<Arc<Bound>>,
    incentives: Vec<Accrual>,
    active_only: CredalSet,
    anchors: Anchors,
    times: inputs::InputTimes,
    listings: BTreeMap<Key, BTreeSet<String>>,
    sleeves: SleeveLedger,
    lowered: Arc<LoweredJointRelation>,
    guard_facts: BTreeMap<(String, Key), ListingGuardFacts>,
    system_one: Value,
    obs_series: usize,
    obs_law_count: usize,
    fill_kinds: usize,
    fill_unmeasured: u64,
    fill_law_count: usize,
    reward_programs: usize,
    reward_kinds: usize,
    reward_law_count: usize,
    zstar_law_count: usize,
    sleeve_open_lots: usize,
    sleeve_pending_orders: usize,
    search_budget: Option<Duration>,
    shadow_valuation: bool,
}

impl PreparedCut {
    /// Cut sequence at which this snapshot was prepared.
    pub fn cut(&self) -> u64 {
        self.cut
    }

    /// Number of dirty islands queued for solving in this cut.
    pub fn dirty_island_count(&self) -> usize {
        self.dirty_islands.len()
    }

    /// Solve and certify every dirty island in this prepared snapshot off `"one-view"`.
    pub fn solve(self) -> Result<Vec<DecisionOutput>, String> {
        let PreparedCut {
            cut,
            chain,
            issued,
            at_ns,
            cash,
            rate,
            equity,
            dirty_islands,
            retired_outputs,
            credal,
            forecast_delta,
            fixings,
            dependencies,
            conditional,
            by_engine,
            observation_digest,
            fill_laws,
            active_zstar,
            incentives,
            active_only,
            anchors,
            times,
            listings,
            sleeves,
            lowered,
            guard_facts,
            system_one,
            obs_series,
            obs_law_count,
            fill_kinds,
            fill_unmeasured,
            fill_law_count,
            reward_programs,
            reward_kinds,
            reward_law_count,
            zstar_law_count,
            sleeve_open_lots,
            sleeve_pending_orders,
            search_budget,
            shadow_valuation,
        } = self;

        let rates: BTreeMap<view::state::AccountKey, Q> = BTreeMap::new();
        let combination_outputs = dependents(credal.laws.iter());
        let mut outputs: Vec<DecisionOutput> =
            Vec::with_capacity(dirty_islands.len() + retired_outputs.len());

        for island in dirty_islands {
            let island_menu = menu_digest(&island.scoped);
            let island_laws = LawBook::with_forecast(
                &credal.laws,
                &forecast_delta,
                &fill_laws,
                active_zstar
                    .iter()
                    .flat_map(|b| &b.constraints.laws)
                    .chain(&active_only.laws),
            )
            .for_origins(island.origins.clone());

            let valid = OrderRef::validity(
                active_zstar
                    .iter()
                    .flat_map(|b| b.orders.iter().map(move |order| (order, b.until))),
            );
            let forecast_until = |col: &Column| col.unit.iter().filter_map(&valid).min();
            let sleeve_of = |col: &Column| -> Sleeve {
                if forecast_until(col).is_some() {
                    return Sleeve::ZStarLatent;
                }
                match col.kind {
                    ActKind::RfqQuote => Sleeve::MveRfq,
                    ActKind::ConversionCircuit | ActKind::CoupledBasket => Sleeve::CrossVenueIntl,
                    ActKind::PassiveQuote => {
                        if let Some(leg) = col.unit.first() {
                            if anchors.contains_quotes(&(
                                leg.origin.clone(),
                                leg.listing.clone(),
                                leg.side == Side::Buy,
                            )) {
                                return Sleeve::LipQuoting;
                            }
                        }
                        Sleeve::SpreadMm
                    }
                    ActKind::Take => Sleeve::CryptoUpstream,
                    ActKind::UnwindPosition | ActKind::Hold | ActKind::CancelOrder => {
                        Sleeve::SpreadMm
                    }
                }
            };

            let pricing_cut = PricingCut::new(&island.scoped, &island.bankroll);
            let mut priced = pricing_cut.price_until(
                &island_laws,
                &rates,
                Goal::Publish,
                &sleeves,
                Some(&sleeve_of),
                SearchBudget {
                    duration: search_budget,
                    interrupt: None,
                },
            )?;
            let is_unavailable = |column: &Column, branch: Option<&ConditionalLaw>| -> bool {
                if times.conditional_only.is_empty() {
                    return false;
                }
                column.unit.iter().any(|leg| {
                    let immediate = leg.quote.is_some() || leg.mode.immediate();
                    let key = (leg.origin.clone(), leg.listing.clone(), immediate);
                    times.conditional_only.contains(&key)
                        && !branch.is_some_and(|law| {
                            let at = issued.monotonic_ns;
                            law.claims.contains(&(key.0, key.1))
                                && law.valid_until_ns > at
                                && times.oldest(at, &law.guards, at).is_ok()
                        })
                })
            };
            if priced.decision.tier.is_some()
                && priced
                    .decision
                    .changed
                    .iter()
                    .any(|&i| is_unavailable(&priced.joint.columns[i], None))
            {
                let col_sleeves = priced.joint.classifications();
                let deadline = search_budget.map(|d| std::time::Instant::now() + d);
                priced.decision = joint::decide_remaining(
                    &mut priced.joint,
                    &BTreeMap::new(),
                    &sleeves,
                    &col_sleeves,
                    &|col| is_unavailable(col, None),
                    deadline,
                )?;
                priced.searches += 1;
            }

            let (mut active_requests, mut sleeve_orders) = build_order_requests(
                &guard_facts,
                &lowered,
                &priced.joint,
                &priced.decision,
                &island.bankroll,
                &times,
                &fixings,
                &dependencies,
                issued,
                island_menu,
                chain,
                cut,
                0,
                &sleeve_of,
                &forecast_until,
                None,
            )?;
            let chosen_acts = decision_acts(&priced.joint, &priced.decision, &island.scoped);

            // Evaluate trigger-conditioned `ConditionalLaw` branches belonging strictly to this
            // island using exact connected-component replacement (`PricingCut::price_component_reporting`).
            let mut conditional_branches: Vec<ArmedBranch> = Vec::new();
            let mut branches_json: Vec<Value> = Vec::new();
            let mut branch_acts: Vec<Value> = Vec::new();
            let mut armed_units: BTreeMap<usize, Q> = BTreeMap::new();
            for &c in &priced.decision.changed {
                let added = priced.decision.units[c].sub(&priced.joint.hold[c]);
                if added.is_positive() {
                    armed_units.insert(c, added);
                }
            }
            for (branch_idx, branch) in conditional.iter().enumerate() {
                if branch.valid_until_ns <= issued.monotonic_ns
                    || branch.guards.is_empty()
                    || !branch
                        .claims
                        .iter()
                        .all(|(o, _)| island.origins.contains(o))
                    || times
                        .oldest(issued.monotonic_ns, &branch.guards, issued.monotonic_ns)
                        .is_err()
                {
                    continue;
                }
                let affected = affected_claims(branch, &combination_outputs, &listings);
                if affected.is_empty() {
                    continue;
                }
                let Ok(branch_laws) = island_laws.replace(branch) else {
                    continue;
                };
                let unavail = |col: &Column| is_unavailable(col, Some(branch));
                let budget = SearchBudget {
                    duration: search_budget,
                    interrupt: None,
                };
                let mut branch_priced = match pricing_cut.price_component_reporting(
                    ComponentQuery {
                        affected: &affected,
                        credal: &branch_laws,
                        base: &rates,
                        goal: Goal::Publish,
                        sleeves: &sleeves,
                        sleeve_of: Some(&sleeve_of),
                        reference: Some(&priced.joint),
                        unavailable: Some(&unavail),
                    },
                    budget,
                    |_| {},
                )? {
                    Some(component) => component,
                    None => pricing_cut.price_until(
                        &branch_laws,
                        &rates,
                        Goal::Publish,
                        &sleeves,
                        Some(&sleeve_of),
                        SearchBudget {
                            duration: search_budget,
                            interrupt: None,
                        },
                    )?,
                };
                if branch_priced.decision.tier.is_none()
                    || branch_priced.decision.changed.is_empty()
                    || !branch_priced.joint.shares_exposure(&priced.joint)
                {
                    continue;
                }
                let extract_added = |j: &Joint, d: &Decision| -> Option<BTreeMap<usize, Q>> {
                    let mut out = BTreeMap::new();
                    for &c in &d.changed {
                        let added = d.units[c].sub(&j.hold[c]);
                        if !added.is_positive() {
                            return None;
                        }
                        out.insert(c, added);
                    }
                    (!out.is_empty()).then_some(out)
                };
                let combine_armed = |base: &BTreeMap<usize, Q>, extra: &BTreeMap<usize, Q>| {
                    let mut combined = base.clone();
                    for (&c, amt) in extra {
                        let entry = combined.entry(c).or_insert_with(Q::zero);
                        *entry = entry.add(amt);
                    }
                    combined
                };
                let all_available = !branch_priced
                    .decision
                    .changed
                    .iter()
                    .any(|&c| unavail(&branch_priced.joint.columns[c]));
                let fits_unconstrained = if all_available {
                    match extract_added(&branch_priced.joint, &branch_priced.decision) {
                        Some(added) if added.keys().all(|c| !armed_units.contains_key(c)) => {
                            let combined = combine_armed(&armed_units, &added);
                            if priced.joint.can_arm(&combined)? {
                                Some(combined)
                            } else {
                                None
                            }
                        }
                        Some(_) | None => None,
                    }
                } else {
                    None
                };
                let final_combined = if let Some(combined) = fits_unconstrained {
                    combined
                } else {
                    let mut fresh = pricing_cut.price_until(
                        &branch_laws,
                        &rates,
                        Goal::Publish,
                        &sleeves,
                        Some(&sleeve_of),
                        SearchBudget {
                            duration: search_budget,
                            interrupt: None,
                        },
                    )?;
                    if !fresh.joint.shares_exposure(&priced.joint) {
                        continue;
                    }
                    let col_sleeves = fresh.joint.classifications();
                    let deadline = search_budget.map(|d| std::time::Instant::now() + d);
                    fresh.decision = joint::decide_remaining(
                        &mut fresh.joint,
                        &armed_units,
                        &sleeves,
                        &col_sleeves,
                        &unavail,
                        deadline,
                    )?;
                    if fresh.decision.tier.is_none()
                        || fresh.decision.changed.is_empty()
                        || fresh
                            .decision
                            .changed
                            .iter()
                            .any(|&c| unavail(&fresh.joint.columns[c]))
                    {
                        continue;
                    }
                    let Some(added) = extract_added(&fresh.joint, &fresh.decision) else {
                        continue;
                    };
                    if !added.keys().all(|c| !armed_units.contains_key(c)) {
                        continue;
                    }
                    let combined = combine_armed(&armed_units, &added);
                    if !priced.joint.can_arm(&combined)? {
                        continue;
                    }
                    branch_priced = fresh;
                    combined
                };
                let (b_reqs, b_sleeves) = build_order_requests(
                    &guard_facts,
                    &lowered,
                    &branch_priced.joint,
                    &branch_priced.decision,
                    &island.bankroll,
                    &times,
                    &fixings,
                    &dependencies,
                    issued,
                    island_menu,
                    chain,
                    cut,
                    branch.valid_until_ns,
                    &sleeve_of,
                    &forecast_until,
                    Some((branch_idx, branch)),
                )?;
                if b_reqs.is_empty()
                    || b_reqs
                        .iter()
                        .any(|r| matches!(r.act, Act::Cancel { .. }))
                {
                    continue;
                }
                let b_acts =
                    decision_acts(&branch_priced.joint, &branch_priced.decision, &island.scoped);
                let b_econ = decision_economics(
                    &branch_priced.joint,
                    &branch_priced.decision,
                    &island.bankroll,
                    &b_reqs,
                    &incentives,
                    &by_engine,
                )?;
                branches_json.push(json!({
                    "valid_until_ns": branch.valid_until_ns,
                    "same_law_lower": branch_priced.decision.same_law_lower.as_ref().map(ratio),
                    "economics": b_econ,
                    "orders": b_reqs.iter().map(|r| r.client_order_id.clone()).collect::<Vec<_>>(),
                }));
                branch_acts.extend(b_acts);
                armed_units = final_combined;
                conditional_branches.push(ArmedBranch {
                    valid_until_ns: branch.valid_until_ns,
                    guards: branch.guards.to_vec(),
                    requests: b_reqs,
                });
                sleeve_orders.extend(b_sleeves);
            }

            // Normalize `0 => u64::MAX` deadlines across BOTH active orders and conditional
            // branches, validate causal observation ages, and emit `record["authorizations"]`.
            let aged_book = inputs::InputTimes::aged_flags(
                active_requests
                    .iter()
                    .chain(conditional_branches.iter().flat_map(|b| b.requests.iter())),
            );
            let observe_age = |req: &OrderRequest| {
                let use_book_age = aged_book
                    .get(&req.client_order_id)
                    .copied()
                    .is_some_and(|v| v);
                times.observed_with_age(req, issued.monotonic_ns, use_book_age)
            };
            let mut authorizations = authorize_requests(&mut active_requests, observe_age)?;
            for branch in &mut conditional_branches {
                authorizations.extend(authorize_requests(&mut branch.requests, observe_age)?);
            }

            let mut rec = decision_record(
                &priced.joint,
                &priced.decision,
                &island.scoped.refusals,
                island.scoped.menus.len(),
                chosen_acts,
                island_menu,
                chain,
                cut,
                &cash,
                &at_ns,
                &rate,
                &active_requests,
                &conditional_branches,
            );
            rec["authorizations"] = Value::Array(authorizations);
            rec["economics"] = decision_economics(
                &priced.joint,
                &priced.decision,
                &island.bankroll,
                &active_requests,
                &incentives,
                &by_engine,
            )?;
            if !branches_json.is_empty() {
                rec["branches"] = Value::Array(branches_json);
                if let Some(arr) = rec["acts"].as_array_mut() {
                    arr.extend(branch_acts);
                }
            }
            let attribution = if !sleeve_orders.is_empty() {
                let attributed = forecast_orders(
                    sleeve_orders,
                    &active_requests,
                    &conditional_branches,
                    &rec,
                    observation_digest,
                    issued,
                )?;
                rec["order_attribution"] = json!(attributed);
                attributed
            } else {
                Vec::new()
            };
            rec["scope_origins"] = json!(island.origins);
            rec["system_one"] = system_one.clone();
            rec["observation"] = json!({
                "series": obs_series,
                "laws": obs_law_count,
                "by_engine": by_engine,
            });
            rec["fill_laws"] = json!({
                "kinds_counted": fill_kinds,
                "unmeasured_orders": fill_unmeasured,
                "laws": fill_law_count,
            });
            rec["rewards"] = json!({
                "programs": reward_programs,
                "kinds_counted": reward_kinds,
                "laws": reward_law_count,
            });
            rec["zstar"] = json!({"laws": zstar_law_count});
            rec["sleeves"] = json!({
                "open_lots": sleeve_open_lots,
                "pending_orders": sleeve_pending_orders,
            });
            if shadow_valuation {
                rec["shadow_valuation"] = json!(true);
                rec["shadow_active_orders"] = json!(active_requests.len());
                rec["shadow_armed_branches"] = json!(conditional_branches.len());
                // Read-only C3 shadow valuation strictly strips all outbound wire requests and
                // armed branches so shadow runs can never emit a live order.
                active_requests.clear();
                conditional_branches.clear();
            }

            outputs.push(DecisionOutput {
                cut,
                scope_key: island.scope_key,
                scope_origins: island.origins,
                menu_digest: island_menu,
                record: rec,
                active_requests,
                conditional_branches,
                attribution,
                equity: equity.clone(),
                at_ns: at_ns.clone(),
            });
        }
        outputs.extend(retired_outputs);
        Ok(outputs)
    }
}

#[derive(Clone, PartialEq, Eq)]
struct OriginBankrollSnapshot {
    pools: Vec<(String, Key, Q, Q, Q)>,
    holdings: Vec<(String, Key, Q, Q)>,
    working: Vec<WorkingOrder>,
}

#[derive(Default)]
struct IslandTracker {
    seen_islands: BTreeMap<String, BTreeSet<String>>,
    bankroll_by_origin: BTreeMap<String, OriginBankrollSnapshot>,
    zstar_by_origin: BTreeMap<String, Vec<Arc<Bound>>>,
    pending_dirty_origins: BTreeSet<String>,
    pending_retired_islands: BTreeMap<String, BTreeSet<String>>,
}

impl IslandTracker {
    fn reset(&mut self) {
        self.seen_islands.clear();
        self.bankroll_by_origin.clear();
        self.zstar_by_origin.clear();
        self.pending_dirty_origins.clear();
        self.pending_retired_islands.clear();
    }

    fn diff_bankroll(&mut self, bankroll: &BankrollState, dirty: &mut BTreeSet<String>) {
        let mut next: BTreeMap<String, OriginBankrollSnapshot> = BTreeMap::new();
        for pool in &bankroll.pools {
            next.entry(pool.origin.clone())
                .or_insert_with(|| OriginBankrollSnapshot {
                    pools: Vec::new(),
                    holdings: Vec::new(),
                    working: Vec::new(),
                })
                .pools
                .push((
                    pool.account.clone(),
                    pool.asset.clone(),
                    pool.available_cash.clone(),
                    pool.numeraire_rate.clone(),
                    pool.maintenance_floor.clone(),
                ));
        }
        for held in &bankroll.holdings {
            next.entry(held.origin.clone())
                .or_insert_with(|| OriginBankrollSnapshot {
                    pools: Vec::new(),
                    holdings: Vec::new(),
                    working: Vec::new(),
                })
                .holdings
                .push((
                    held.account.clone(),
                    held.holding.listing.clone(),
                    held.holding.quantity.clone(),
                    held.principal_basis.clone(),
                ));
        }
        for order in &bankroll.working_orders {
            next.entry(order.origin.clone())
                .or_insert_with(|| OriginBankrollSnapshot {
                    pools: Vec::new(),
                    holdings: Vec::new(),
                    working: Vec::new(),
                })
                .working
                .push(order.clone());
        }
        for (origin, snap) in &next {
            if self.bankroll_by_origin.get(origin) != Some(snap) {
                dirty.insert(origin.clone());
            }
        }
        for origin in self.bankroll_by_origin.keys() {
            if !next.contains_key(origin) {
                dirty.insert(origin.clone());
            }
        }
        self.bankroll_by_origin = next;
    }

    fn diff_zstar(&mut self, zstar: &[Arc<Bound>], dirty: &mut BTreeSet<String>) {
        let mut next: BTreeMap<String, Vec<Arc<Bound>>> = BTreeMap::new();
        for bound in zstar {
            let mut seen_origins = BTreeSet::new();
            for order in &bound.orders {
                if seen_origins.insert(order.origin.as_str()) {
                    next.entry(order.origin.clone())
                        .or_default()
                        .push(Arc::clone(bound));
                }
            }
        }
        for (origin, bounds) in &next {
            let same = self.zstar_by_origin.get(origin).is_some_and(|prior| {
                prior.len() == bounds.len()
                    && prior.iter().zip(bounds).all(|(a, b)| Arc::ptr_eq(a, b))
            });
            if !same {
                dirty.insert(origin.clone());
            }
        }
        for origin in self.zstar_by_origin.keys() {
            if !next.contains_key(origin) {
                dirty.insert(origin.clone());
            }
        }
        self.zstar_by_origin = next;
    }
}

struct Island {
    scope_key: String,
    origins: BTreeSet<String>,
    scoped: Scoped,
    bankroll: BankrollState,
}

fn find_root(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    x
}

fn union_roots(parent: &mut [usize], a: usize, b: usize) {
    let ra = find_root(parent, a);
    let rb = find_root(parent, b);
    if ra != rb {
        if ra < rb {
            parent[rb] = ra;
        } else {
            parent[ra] = rb;
        }
    }
}

fn partition_islands(
    scoped: &Scoped,
    bankroll: &BankrollState,
    laws: &LawBook<'_>,
) -> Vec<Island> {
    let mut origin_index: BTreeMap<String, usize> = BTreeMap::new();
    let mut origin_names: Vec<String> = Vec::new();
    let mut intern = |origin: &str| -> usize {
        if let Some(&idx) = origin_index.get(origin) {
            return idx;
        }
        let idx = origin_names.len();
        origin_names.push(origin.to_owned());
        origin_index.insert(origin.to_owned(), idx);
        idx
    };
    let mut claim_origins: BTreeMap<Key, Vec<String>> = BTreeMap::new();
    let mut menu_origins: Vec<Vec<usize>> = Vec::with_capacity(scoped.menus.len());
    for pool in &bankroll.pools {
        intern(&pool.origin);
    }
    for menu in &scoped.menus {
        let mut ids = Vec::new();
        for claim in &menu.domain.claims {
            let idx = intern(&claim.origin);
            ids.push(idx);
            let list = claim_origins.entry(claim.listing.clone()).or_default();
            if !list.iter().any(|o| o == &claim.origin) {
                list.push(claim.origin.clone());
            }
        }
        for alt in menu.alternatives.iter() {
            for leg in &alt.legs {
                ids.push(intern(&leg.origin));
            }
        }
        for &h in &menu.holdings {
            if let Some(held) = bankroll.holdings.get(h) {
                ids.push(intern(&held.origin));
            }
        }
        for w in &menu.working {
            if let Some(order) = bankroll.working_orders.get(w.order) {
                ids.push(intern(&order.origin));
            }
        }
        ids.sort_unstable();
        ids.dedup();
        menu_origins.push(ids);
    }
    let mut parent: Vec<usize> = (0..origin_names.len()).collect();
    for ids in &menu_origins {
        if let Some(&first) = ids.first() {
            for &other in &ids[1..] {
                union_roots(&mut parent, first, other);
            }
        }
    }
    for group in bankroll.shared_origin_groups() {
        let ids: Vec<usize> = group
            .iter()
            .filter_map(|o| origin_index.get(o).copied())
            .collect();
        if let Some(&first) = ids.first() {
            for &other in &ids[1..] {
                union_roots(&mut parent, first, other);
            }
        }
    }
    for group in laws.cross_origin_couplings(&claim_origins) {
        let ids: Vec<usize> = group
            .iter()
            .filter_map(|o| origin_index.get(o).copied())
            .collect();
        if let Some(&first) = ids.first() {
            for &other in &ids[1..] {
                union_roots(&mut parent, first, other);
            }
        }
    }
    let mut grouped_origins: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
    for (idx, name) in origin_names.iter().enumerate() {
        let root = find_root(&mut parent, idx);
        grouped_origins.entry(root).or_default().insert(name.clone());
    }
    let mut grouped_menus: BTreeMap<usize, Vec<Menu>> = BTreeMap::new();
    for (menu, ids) in scoped.menus.iter().zip(&menu_origins) {
        if let Some(&first) = ids.first() {
            let root = find_root(&mut parent, first);
            grouped_menus.entry(root).or_default().push(menu.clone());
        }
    }
    let mut islands = Vec::new();
    let mut attached_refusals = false;
    for (root, origins) in grouped_origins {
        let mut menus = match grouped_menus.remove(&root) {
            Some(m) if !m.is_empty() => m,
            Some(_) | None => continue,
        };
        let (island_bankroll, holding_map, working_map) = bankroll.project_origins(&origins);
        if island_bankroll.pools.is_empty() {
            continue;
        }
        for menu in &mut menus {
            menu.holdings = menu
                .holdings
                .iter()
                .filter_map(|old| holding_map.get(old).copied())
                .collect();
            let mut remapped_working = Vec::with_capacity(menu.working.len());
            for mut w in std::mem::take(&mut menu.working) {
                if let Some(&new_idx) = working_map.get(&w.order) {
                    w.order = new_idx;
                    remapped_working.push(w);
                }
            }
            menu.working = remapped_working;
        }
        let refusals = if !attached_refusals {
            attached_refusals = true;
            scoped.refusals.clone()
        } else {
            BTreeMap::new()
        };
        let scope_key =
            intake::execution::scope_key_from_origins(origins.iter().map(String::as_str));
        islands.push(Island {
            scope_key,
            origins,
            scoped: Scoped {
                cut: scoped.cut,
                chain: scoped.chain,
                menus,
                refusals,
                timing: scoped.timing.clone(),
            },
            bankroll: island_bankroll,
        });
    }
    islands
}

#[derive(Clone, Default)]
struct EquityLedger {
    opening: AccountEquity,
    first_ns: Option<Q>,
}

impl EquityLedger {
    fn note(&mut self, equity: &AccountEquity, at_ns: &Q) {
        let mut added = false;
        for (key, value) in equity {
            if !self.opening.contains_key(key) && value.is_positive() {
                self.opening.insert(key.clone(), value.clone());
                added = true;
            }
        }
        if added && self.first_ns.is_none() {
            self.first_ns = Some(at_ns.clone());
        }
    }

    fn rate(&self, equity: &AccountEquity, at_ns: &Q) -> Result<Option<Q>, String> {
        let Some(first) = &self.first_ns else {
            return Ok(None);
        };
        let elapsed_ns = at_ns.sub(first);
        if !elapsed_ns.is_positive() {
            return Ok(None);
        }
        let (mut open_sum, mut cur_sum) = (Q::zero(), Q::zero());
        for (key, start) in &self.opening {
            if let Some(now) = equity.get(key) {
                open_sum = open_sum.add(start);
                cur_sum = cur_sum.add(now);
            }
        }
        if !open_sum.is_positive() || !cur_sum.is_positive() {
            return Ok(None);
        }
        let growth = proposer::qmath::q_div(&cur_sum, &open_sum).map_err(|e| e.to_string())?;
        let log_g = q_f64(&growth).ln();
        let secs = q_f64(&elapsed_ns) / NS_PER_SEC_F64;
        if !log_g.is_finite() || secs <= 0.0 {
            return Ok(None);
        }
        let rate_f = log_g / secs;
        if !rate_f.is_finite() {
            return Ok(None);
        }
        let scaled = (rate_f * RATE_SCALE_F64).round();
        if !scaled.is_finite() || scaled.abs() > MAX_SAFE_I64_F64 {
            return Ok(None);
        }
        let formatted = format!("{scaled:.0}");
        let Ok(units) = formatted.parse::<i64>() else {
            return Ok(None);
        };
        Ok(Some(view::market::q_at(units, RATE_SCALE_DECIMALS)))
    }
}

/// Canonical single-process in-memory decision engine over ONE [`view::Folded`].
pub struct Engine {
    blobs: BlobStore,
    obs: ObservationHead,
    panel: Markout,
    fills: Fills,
    rewards: Rewards,
    sleeves: SleeveLedger,
    compiler: Compiler,
    clocks: view::market::MarketClockIndex,
    bankroll: BankrollIndex,
    projector: Projector,
    menu_state: MenuState,
    input_index: inputs::Index,
    fill_index: FillIndex,
    reward_index: RewardIndex,
    system_laws: SystemLaws,
    island_tracker: IslandTracker,
    ledger: EquityLedger,
    current_run: Option<(u64, u64)>,
    last_semantic_revision: u64,
    numeraire: Key,
    search_budget: Option<Duration>,
    shadow_valuation: bool,
}

impl Engine {
    /// Construct a fresh in-process decision engine bound to `blobs`.
    pub fn new(blobs: BlobStore) -> Result<Self, String> {
        Ok(Self {
            blobs,
            obs: ObservationHead::new(&source_risk(1)),
            // `on_request` (`auto_issue = false`): never synthesize counterfactual orders across
            // all live books synchronously on `"one-view"` (`AsyncDirectZStar` owns off-thread
            // counterfactual exploration); still records real kernel `tcp_rtt` routes, all
            // `TradePrint`s, and real live desk `Op::OrderEntered` fills.
            panel: Markout::on_request(vec![1], Routes::default())?
                .fills_alone()
                .one_at_a_time()
                .at_arrival_only(),
            fills: Fills::default(),
            rewards: Rewards::default(),
            sleeves: SleeveLedger::new(),
            compiler: Compiler::default(),
            clocks: view::market::MarketClockIndex::default(),
            bankroll: BankrollIndex::default(),
            projector: Projector::default(),
            menu_state: MenuState::default(),
            input_index: inputs::Index::default(),
            fill_index: FillIndex::default(),
            reward_index: RewardIndex::default(),
            system_laws: SystemLaws::default(),
            island_tracker: IslandTracker::default(),
            ledger: EquityLedger::default(),
            current_run: None,
            last_semantic_revision: 0,
            numeraire: (b"asset".to_vec(), b"USD".to_vec()),
            search_budget: None,
            shadow_valuation: false,
        })
    }

    /// Configure an optional per-island solver wall-clock budget (`None` for deterministic replay).
    pub fn with_search_budget(mut self, budget: Option<Duration>) -> Self {
        self.search_budget = budget;
        self
    }

    /// Enable read-only C3 shadow valuation (`ACCEPTANCE.md` C3): values authenticated pools
    /// using their real venue-attested available balances even when no `Event::WordStated`
    /// custody inception exists (`--key` without `--word`), while strictly clearing all outbound
    /// `active_requests` and `conditional_branches` on every [`DecisionOutput`].
    pub fn with_shadow_valuation(mut self, enabled: bool) -> Self {
        self.shadow_valuation = enabled;
        self
    }

    /// Borrow the content-addressed blob store bound to this engine.
    pub fn blob_store(&self) -> &BlobStore {
        &self.blobs
    }

    /// Borrow the active sleeve ledger (live exposure/attribution tracking).
    pub fn sleeves(&self) -> &SleeveLedger {
        &self.sleeves
    }

    /// Reset incremental pricing/menu caches (e.g. after a cold restore or replay jump).
    pub fn reset_caches(&mut self) {
        self.clocks = view::market::MarketClockIndex::default();
        self.bankroll = BankrollIndex::default();
        self.projector = Projector::default();
        self.menu_state = MenuState::default();
        self.input_index = inputs::Index::default();
        self.fill_index = FillIndex::default();
        self.reward_index = RewardIndex::default();
        self.island_tracker.reset();
        self.last_semantic_revision = 0;
    }

    /// Requeue every dirty island and retired-island Hold carried by an unsolved [`PreparedCut`]
    /// that was evicted/superseded before [`PreparedCut::solve`] executed, guaranteeing that
    /// latest-cut overwrite queues can never silently drop an unserved origin's re-quote, trade,
    /// or retired-scope Hold revocation.
    pub fn requeue_unsolved(&mut self, evicted: PreparedCut) {
        for island in evicted.dirty_islands {
            self.island_tracker
                .pending_dirty_origins
                .extend(island.origins);
        }
        for retired in evicted.retired_outputs {
            self.island_tracker
                .pending_retired_islands
                .entry(retired.scope_key)
                .or_default()
                .extend(retired.scope_origins);
        }
    }

    /// Reindex observation/reward/fill declarations directly from a restored `Folded` state.
    pub fn bootstrap_from_folded(&mut self, folded: &Folded) {
        self.obs.reindex(folded);
        self.rewards.reindex(&folded.view);
        self.fills.settle_from(&folded.view);
        self.panel.invalidate_terms();
        self.reset_caches();
    }

    fn interrupt_run(&mut self, cut: u64) {
        self.obs.interrupt_market();
        self.panel.interrupt(cut);
        self.fills.interrupt();
        self.rewards.interrupt();
    }

    /// Advance all in-process empirical models (`ObservationHead`, `Markout`, `Fills`, `Rewards`,
    /// `SleeveLedger`) by one folded tape record on the ONE canonical [`view::Folded`].
    pub fn observe_step(
        &mut self,
        env: &Envelope,
        folded: &Folded,
        step: &intake::FoldOutcome,
    ) -> Result<(), String> {
        match &env.record {
            Record::Began { run_id, .. } => {
                self.current_run = Some((*run_id, env.seq.0));
                self.interrupt_run(step.cut);
            }
            Record::Stopped { .. } => {
                self.current_run = None;
                self.interrupt_run(step.cut);
            }
            Record::Frame { .. }
            | Record::OrderIntent { .. }
            | Record::OrderOutcome { .. }
            | Record::Forecast { .. }
            | Record::EconomicDecision { .. }
            | Record::Word { .. } => {}
        }
        for event in &step.events {
            self.obs
                .observe(event)
                .map_err(|reason| format!("observation head: {reason}"))?;
        }
        self.obs.observe_market(folded, step)?;
        self.panel.routes_mut().observe_record(&env.record, step)?;
        self.fills.transition_books(folded, &step.transition);
        self.fills.start_flow(step.stamp.monotonic_ns);
        let items = self
            .panel
            .step_with_prints(folded, &step.transition, |event| {
                if let view::Event::TradePrint {
                    origin,
                    listing,
                    side,
                    price,
                    qty,
                    ..
                } = event
                {
                    self.fills
                        .print(origin, scoped_key(listing.id()), *side, price, qty);
                }
            })?;
        for item in &items {
            self.fills.observe(item, self.panel.routes_mut());
        }
        self.fills.observe_settlement(&folded.view, step);
        self.rewards.observe(folded, step);
        self.sleeves
            .observe_record(&env.record, step.cut, self.current_run)?;
        self.sleeves.observe_step(&folded.view, step);
        Ok(())
    }

    /// Prepare a self-contained, `Send` [`PreparedCut`] on `"one-view"` without running `proposer`
    /// search, returning `Ok(None)` immediately when no funded pools exist or no island is dirty
    /// or retired. Hand the returned [`PreparedCut`] to a strategy worker thread to invoke
    /// [`PreparedCut::solve`] so `"one-view"` never blocks `GuardBook` cancels or order admission.
    pub fn prepare_cut(
        &mut self,
        folded: &mut Folded,
        chain: [u8; 32],
        semantics: &SemanticSnapshot,
        zstar: &[Arc<Bound>],
        issued: Stamp,
    ) -> Result<Option<PreparedCut>, String> {
        let cut = folded.view.cut_u64();
        let changed = folded.market.take_changed_slots();
        self.bankroll.observe(&changed);
        let clocks = self.clocks.freeze(&mut folded.market, cut, &changed);
        self.projector.observe(&changed, &clocks);

        let bankroll = Arc::new(self.bankroll.freeze_with_shadow(
            folded,
            &mut self.compiler,
            self.numeraire.clone(),
            issued,
            &clocks,
            self.shadow_valuation,
        )?);
        if bankroll.pools.is_empty() {
            return Ok(None);
        }
        let Ok(total_liquid) = bankroll.total_liquid_numeraire() else {
            return Ok(None);
        };
        let cash = total_liquid.to_q();
        let snapshot = self
            .projector
            .advance(folded, Arc::clone(&bankroll), Arc::clone(&clocks), issued)?;

        let now = view::terms::utc_from_wall_ns(issued.wall_ns);
        let at_ns = now.ticks_ns().to_q();
        let equity = account_equity(&folded.view, &bankroll);
        let rate = self.ledger.rate(&equity, &at_ns)?;

        let anchors = self
            .rewards
            .anchors(&snapshot, &now, issued.monotonic_ns, &mut self.reward_index);
        let mut scoped = Scoped::from_snapshot(
            &snapshot,
            &mut self.compiler,
            &semantics.lowered,
            chain,
            &bankroll,
            &anchors,
            issued,
            &mut self.menu_state,
        )?;

        // Gate semantic delta strictly on revision advancement so non-semantic book ticks never
        // re-dirty origins or re-evaluate unchanged semantic claims (#4932).
        let semantic_advanced = semantics.delta.revision != self.last_semantic_revision;
        let unchanged_delta = (!semantic_advanced).then(|| semantics.delta.unchanged());
        let semantic_delta_ref = match &unchanged_delta {
            Some(delta) => delta,
            None => semantics.delta.as_ref(),
        };

        let mut kinds: BTreeMap<String, u64> = BTreeMap::new();
        let Forecast {
            delta: forecast_delta,
            refusals: obs_refused,
            regions: fixings,
            dependencies,
            conditional,
            by_engine,
        } = self.obs.laws_incremental(
            &semantics.lowered,
            &scoped,
            issued,
            &mut kinds,
            &snapshot,
            (cut, Some(issued)),
            self.menu_state.delta(),
            semantic_delta_ref,
        )?;
        for (reason, n) in obs_refused {
            *scoped.refusals.entry(reason).or_default() += n;
        }
        let observation_digest = self.obs.digest();

        let system = self.system_laws.at(&semantics.lowered, &mut kinds)?;
        let credal = system.credal.clone();
        for (reason, n) in &system.refusals {
            *scoped.refusals.entry(reason.clone()).or_default() += *n;
        }

        // Freshness, causal ordering (`observed <= issued.monotonic_ns`), maker-touch, and
        // fixing/dependency gate (`ACCEPTANCE.md` B3/C2).
        let books = Arc::clone(&snapshot.index);
        let mut times = inputs::InputTimes::from_clocks(Arc::clone(&books.clocks));
        let (replacements, mut conditional_keys) =
            inputs::collect_replacements(&conditional, &times, issued.monotonic_ns);
        if !conditional.is_empty() {
            for law in &credal.laws {
                if let Law::Combination { output, .. } = law {
                    conditional_keys.insert(output);
                }
            }
        }
        let mut listings: BTreeMap<Key, BTreeSet<String>> = BTreeMap::new();
        let mut obs_keys: HashSet<(&str, &Key)> =
            HashSet::with_capacity(dependencies.len() + fixings.len() + replacements.len());
        let mut obs_origins: HashSet<&str> = HashSet::new();
        for (o, k) in dependencies.keys().chain(fixings.keys()) {
            obs_keys.insert((o.as_str(), k));
            obs_origins.insert(o.as_str());
        }
        for &(o, k) in replacements.keys() {
            obs_keys.insert((o, k));
            obs_origins.insert(o);
        }
        let context = inputs::InputContext {
            books: &books,
            fixings: &fixings,
            dependencies: &dependencies,
            issued,
            replacements: &replacements,
            obs_keys,
        };
        times.makers = self.input_index.begin(
            |slot| self.menu_state.name(slot),
            self.menu_state.delta(),
            issued.monotonic_ns,
        );
        self.menu_state.require_inputs(
            &mut scoped,
            |leg, joint| {
                let mut eval = |observed: Option<u64>,
                                known_obs: Option<bool>,
                                maker_sides: Option<(bool, bool)>,
                                slot: usize| {
                    let learned_sides = times.require_current(
                        &context,
                        &leg.origin,
                        &leg.listing,
                        observed,
                        leg,
                        known_obs,
                        maker_sides,
                    )?;
                    Ok((slot, learned_sides))
                };
                if leg.quote.is_some() {
                    let slot = self.input_index.alloc_slot();
                    return eval(None, None, None, slot).map(|(slot, _)| slot);
                }
                self.input_index.check_with(
                    (&leg.origin, &leg.listing),
                    &books,
                    leg.mode.immediate(),
                    leg.side == Side::Buy,
                    joint,
                    || {
                        obs_origins.contains(leg.origin.as_str())
                            && context
                                .obs_keys
                                .contains(&(leg.origin.as_str(), &leg.listing))
                    },
                    |observed, is_obs, maker_sides, slot| {
                        eval(observed, Some(is_obs), maker_sides, slot)
                    },
                )
            },
            |leg| {
                if !conditional_keys.is_empty() && conditional_keys.contains(&leg.listing) {
                    listings
                        .entry(leg.listing.clone())
                        .or_default()
                        .insert(leg.origin.clone());
                }
            },
        );
        self.input_index.finish(&times.makers);
        times.dispatch = self.menu_state.dispatch_order(&scoped, &self.fills);

        let round_trips = self.panel.round_trips(cut);
        let (fill_laws, fill_refused) = self.fills.laws_indexed(
            &snapshot,
            &scoped,
            &forecast_delta,
            &books,
            &mut self.fill_index,
            &round_trips,
        )?;
        for (reason, n) in fill_refused {
            *scoped.refusals.entry(reason).or_default() += n;
        }

        let active_zstar: Vec<Arc<Bound>> = if self.sleeves.is_active(Sleeve::ZStarLatent) {
            zstar
                .iter()
                .filter(|b| b.until == 0 || issued.monotonic_ns < b.until)
                .cloned()
                .collect()
        } else {
            Vec::new()
        };

        let (reward_laws, reward_refused) = self.rewards.laws(
            &snapshot,
            &scoped,
            &self.fills,
            &at_ns,
            self.menu_state.admission(),
            &mut self.reward_index,
        )?;
        for (reason, n) in reward_refused {
            *scoped.refusals.entry(reason).or_default() += n;
        }
        for (reason, n) in self.rewards.refusal_counts() {
            *scoped.refusals.entry(reason).or_default() += n;
        }
        let incentives: Vec<Accrual> = reward_laws
            .laws
            .iter()
            .filter_map(|law| match law {
                Law::Accrual(credit) => Some((**credit).clone()),
                Law::World { .. }
                | Law::Rows { .. }
                | Law::Combination { .. }
                | Law::Event { .. }
                | Law::Contact { .. }
                | Law::ConditionalFill { .. }
                | Law::SequentialFill { .. }
                | Law::SequentialConditionalFill { .. } => None,
            })
            .collect();
        let active_only = CredalSet::vacuous().with(reward_laws);

        let full_laws = LawBook::with_forecast(
            &credal.laws,
            &forecast_delta,
            &fill_laws,
            active_zstar
                .iter()
                .flat_map(|b| &b.constraints.laws)
                .chain(&active_only.laws),
        );
        let islands = partition_islands(&scoped, &bankroll, &full_laws);
        drop(full_laws);

        // Identify dirty origins strictly from incremental deltas.
        let mut claim_origins: BTreeMap<Key, Vec<String>> = BTreeMap::new();
        for menu in &scoped.menus {
            for claim in &menu.domain.claims {
                let list = claim_origins.entry(claim.listing.clone()).or_default();
                if !list.iter().any(|o| o == &claim.origin) {
                    list.push(claim.origin.clone());
                }
            }
        }
        let menu_delta = self.menu_state.delta();
        let mut dirty_origins: BTreeSet<String> =
            std::mem::take(&mut self.island_tracker.pending_dirty_origins);
        for (origin, _) in menu_delta.changed_slot_names.values() {
            dirty_origins.insert(origin.clone());
        }
        for (origin, _) in &menu_delta.changed_drivers {
            dirty_origins.insert(origin.clone());
        }
        for (origin, _) in &menu_delta.changed_claims {
            dirty_origins.insert(origin.clone());
        }
        for key in &menu_delta.changed_listings {
            if let Some(origins) = claim_origins.get(key) {
                dirty_origins.extend(origins.iter().cloned());
            }
        }
        if semantic_advanced {
            if semantics.delta.parent.is_none() {
                for pool in &bankroll.pools {
                    dirty_origins.insert(pool.origin.clone());
                }
                for origins in claim_origins.values() {
                    dirty_origins.extend(origins.iter().cloned());
                }
            } else {
                for key in &semantics.delta.changed_claims {
                    let ck = (key.registry.as_bytes().to_vec(), key.code.as_bytes().to_vec());
                    if let Some(origins) = claim_origins.get(&ck) {
                        dirty_origins.extend(origins.iter().cloned());
                    }
                }
            }
        }
        if !menu_delta.changed_series.is_empty() {
            for ((origin, _), guards) in dependencies.iter() {
                if guards.iter().any(|g| match &g.source {
                    GuardSource::Stream { party, quantity } => menu_delta
                        .changed_series
                        .contains(&(scoped_key(party.id()), scoped_key(quantity.id()))),
                    GuardSource::Book { .. } => false,
                }) {
                    dirty_origins.insert(origin.clone());
                }
            }
        }
        self.island_tracker
            .diff_bankroll(&bankroll, &mut dirty_origins);
        self.island_tracker
            .diff_zstar(&active_zstar, &mut dirty_origins);

        let obs_law_count = forecast_delta.law_count();
        let fill_law_count = fill_laws.law_count();
        let reward_law_count = active_only.laws.len();
        let zstar_law_count: usize = active_zstar.iter().map(|b| b.constraints.laws.len()).sum();
        let total_laws =
            credal.laws.len() + obs_law_count + fill_law_count + reward_law_count + zstar_law_count;
        let system_one = system_one_summary(&semantics.census, &semantics.lowered, total_laws);

        let mut next_seen: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut active_origins: BTreeSet<String> = BTreeSet::new();
        for island in &islands {
            active_origins.extend(island.origins.iter().cloned());
            next_seen.insert(island.scope_key.clone(), island.origins.clone());
        }
        // Any requeued retired-island Hold whose origin became active again re-dirties that
        // active island; any still-inactive retired island stays queued for a Hold revoke.
        let mut retired_map: BTreeMap<String, BTreeSet<String>> = self
            .island_tracker
            .seen_islands
            .iter()
            .filter(|(_, old_origins)| old_origins.iter().all(|o| !active_origins.contains(o)))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        for (old_scope, old_origins) in
            std::mem::take(&mut self.island_tracker.pending_retired_islands)
        {
            if old_origins.iter().all(|o| !active_origins.contains(o)) {
                retired_map
                    .entry(old_scope)
                    .or_default()
                    .extend(old_origins);
            } else {
                dirty_origins.extend(old_origins);
            }
        }
        let mut dirty_islands: Vec<Island> = Vec::new();
        for island in islands {
            let is_new = !self.island_tracker.seen_islands.contains_key(&island.scope_key);
            let is_dirty = is_new || island.origins.iter().any(|o| dirty_origins.contains(o));
            if is_dirty {
                dirty_islands.push(island);
            }
        }
        let retired: Vec<(String, BTreeSet<String>)> = retired_map.into_iter().collect();
        let mut retired_outputs: Vec<DecisionOutput> = Vec::with_capacity(retired.len());
        for (old_scope, old_origins) in retired {
            let empty_scoped = Scoped {
                cut: scoped.cut,
                chain: scoped.chain,
                menus: Vec::new(),
                refusals: BTreeMap::new(),
                timing: scoped.timing.clone(),
            };
            let hold_menu = menu_digest(&empty_scoped);
            let rec = json!({
                "cut": cut,
                "chain": hex(&chain),
                "menu": hex(&hold_menu),
                "menu_version": MENU_VERSION,
                "at_ns": ratio(&at_ns),
                "cash": ratio(&cash),
                "tier": Value::Null,
                "scopes": 0,
                "acts": [],
                "orders": [],
                "scope_origins": old_origins,
                "system_one": system_one,
            });
            retired_outputs.push(DecisionOutput {
                cut,
                scope_key: old_scope,
                scope_origins: old_origins,
                menu_digest: hold_menu,
                record: rec,
                active_requests: Vec::new(),
                conditional_branches: Vec::new(),
                attribution: Vec::new(),
                equity: equity.clone(),
                at_ns: at_ns.clone(),
            });
        }

        self.island_tracker.seen_islands = next_seen;
        self.last_semantic_revision = semantics.delta.revision;
        self.ledger.note(&equity, &at_ns);

        if dirty_islands.is_empty() && retired_outputs.is_empty() {
            return Ok(None);
        }

        let guard_facts =
            extract_guard_facts(&folded.view, semantics, &dirty_islands, issued.wall_ns);

        Ok(Some(PreparedCut {
            cut,
            chain,
            issued,
            at_ns,
            cash,
            rate,
            equity,
            dirty_islands,
            retired_outputs,
            credal,
            forecast_delta,
            fixings,
            dependencies,
            conditional: conditional.to_vec(),
            by_engine,
            observation_digest,
            fill_laws,
            active_zstar,
            incentives,
            active_only,
            anchors,
            times,
            listings,
            sleeves: self.sleeves.clone(),
            lowered: Arc::clone(&semantics.lowered),
            guard_facts,
            system_one,
            obs_series: self.obs.paths.len(),
            obs_law_count,
            fill_kinds: self.fills.kinds().len(),
            fill_unmeasured: self.fills.unmeasured,
            fill_law_count,
            reward_programs: self.rewards.programs(),
            reward_kinds: self.rewards.kinds().len(),
            reward_law_count,
            zstar_law_count,
            sleeve_open_lots: self.sleeves.open_lots.values().map(VecDeque::len).sum(),
            sleeve_pending_orders: self.sleeves.pending_orders.len(),
            search_budget: self.search_budget,
            shadow_valuation: self.shadow_valuation,
        }))
    }

    /// Price and certify every dirty independent island at the current `folded` cut synchronously
    /// (thin [`Self::prepare_cut`] + [`PreparedCut::solve`] wrapper for deterministic replay).
    pub fn decide(
        &mut self,
        folded: &mut Folded,
        chain: [u8; 32],
        semantics: &SemanticSnapshot,
        zstar: &[Arc<Bound>],
        issued: Stamp,
    ) -> Result<Vec<DecisionOutput>, String> {
        match self.prepare_cut(folded, chain, semantics, zstar, issued)? {
            Some(prepared) => prepared.solve(),
            None => Ok(Vec::new()),
        }
    }

    /// Lightweight telemetry snapshot of in-process engine state (zero allocations of large maps).
    pub fn census(&self) -> Value {
        let (warm_scopes, world_grids, prior_domains, slot_names) = self.menu_state.audit_counts();
        let (fill_segs, fill_bands) = self.fill_index.audit_counts();
        let (reward_scores, reward_anchors, reward_owners) = self.reward_index.audit_counts();
        json!({
            "obs_series": self.obs.paths.len(),
            "fill_kinds": self.fills.kinds().len(),
            "reward_programs": self.rewards.programs(),
            "warm_scopes": warm_scopes,
            "world_grids": world_grids,
            "prior_domains": prior_domains,
            "slot_names": slot_names,
            "fill_segs": fill_segs,
            "fill_bands": fill_bands,
            "reward_scores": reward_scores,
            "reward_anchors": reward_anchors,
            "reward_owners": reward_owners,
            "islands": self.island_tracker.seen_islands.len(),
            "last_semantic_revision": self.last_semantic_revision,
        })
    }
}

fn authorize_requests(
    requests: &mut [OrderRequest],
    observed: impl Fn(&OrderRequest) -> Result<u64, String>,
) -> Result<Vec<Value>, String> {
    let mut witnesses = Vec::with_capacity(requests.len());
    for req in requests {
        let _obs = observed(req)?;
        let expiry = match req.deadline_monotonic_ns {
            0 => u64::MAX,
            earlier => earlier,
        };
        req.deadline_monotonic_ns = expiry;
        witnesses.push(crate::hot_path::Authorization::new(req, expiry)?.json());
    }
    Ok(witnesses)
}

fn dependents<'a>(laws: impl Iterator<Item = &'a Law>) -> BTreeMap<&'a Key, Vec<&'a Key>> {
    let mut outputs = BTreeMap::<_, Vec<_>>::new();
    for law in laws {
        if let Law::Combination { output, legs, .. } = law {
            for (leg, _) in legs {
                outputs.entry(leg).or_default().push(output);
            }
        }
    }
    outputs
}

fn affected_claims<'a>(
    law: &'a ConditionalLaw,
    outputs: &BTreeMap<&'a Key, Vec<&'a Key>>,
    listings: &'a BTreeMap<Key, BTreeSet<String>>,
) -> BTreeSet<(&'a String, &'a Key)> {
    let mut affected = BTreeSet::new();
    let mut pending = Vec::new();
    for (origin, key) in law.claims.iter() {
        if listings
            .get(key)
            .is_some_and(|origins| origins.contains(origin))
        {
            affected.insert((origin, key));
        }
        pending.push(key);
    }
    let mut visited = BTreeSet::new();
    while let Some(key) = pending.pop() {
        if !visited.insert(key) {
            continue;
        }
        if let Some(next) = outputs.get(key) {
            for &output in next {
                if let Some(origins) = listings.get(output) {
                    affected.extend(origins.iter().map(|origin| (origin, output)));
                }
                pending.push(output);
            }
        }
    }
    affected
}

fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

fn ratio(q: &Q) -> String {
    intake::order_wire::format_ratio(q)
}

fn menu_digest(scoped: &Scoped) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"semarb:joint-menu:v2");
    h.update(scoped.cut.to_le_bytes());
    h.update(scoped.chain);
    h.update(scoped.menus.len().to_le_bytes());
    for menu in &scoped.menus {
        h.update(menu.id);
    }
    h.finalize().into()
}

fn account_equity(view: &View, bankroll: &BankrollState) -> AccountEquity {
    let mut eq: AccountEquity = BTreeMap::new();
    for pool in &bankroll.pools {
        let restored = view.reserved_debit(&pool.key());
        let cash = bankroll.owned_cash(pool, &restored).mul(&pool.numeraire_rate);
        let entry = eq
            .entry((pool.origin.clone(), pool.account.clone()))
            .or_insert_with(Q::zero);
        *entry = entry.add(&cash);
    }
    for held in &bankroll.holdings {
        if held.principal_basis.is_positive() {
            let entry = eq
                .entry((held.origin.clone(), held.account.clone()))
                .or_insert_with(Q::zero);
            *entry = entry.add(&held.principal_basis);
        }
    }
    eq
}

fn instant_u64_ns(instant: &UtcInstant) -> Option<u64> {
    match instant.ticks_ns() {
        Int::Zero => Some(0),
        Int::Of { sign: Sign::Pos, mag } => {
            let m = mag.as_mag();
            (m.limb_len() <= 1).then(|| m.limb_at(0))
        }
        Int::Of { sign: Sign::Neg, .. } => None,
    }
}

/// Pre-extract compact per-`(origin, listing)` semantic guard facts for every tradeable leg in
/// `dirty_islands` while holding `&View` during [`Engine::prepare_cut`], so [`PreparedCut::solve`]
/// builds exact [`SemanticGuard`]s completely off `"one-view"`.
fn extract_guard_facts(
    view: &View,
    semantics: &SemanticSnapshot,
    dirty_islands: &[Island],
    wall_ns: u64,
) -> BTreeMap<(String, Key), ListingGuardFacts> {
    let mut keys: BTreeSet<(String, Key)> = BTreeSet::new();
    for island in dirty_islands {
        for menu in &island.scoped.menus {
            for alt in menu.alternatives.iter() {
                for leg in &alt.legs {
                    keys.insert((leg.origin.clone(), leg.listing.clone()));
                }
            }
            for claim in &menu.domain.claims {
                keys.insert((claim.origin.clone(), claim.listing.clone()));
            }
        }
    }
    if keys.is_empty() {
        return BTreeMap::new();
    }

    // Pre-filter structural venue terms with future effective_from/effective_until boundaries
    // once per distinct origin (typically 0 terms per origin -> zero per-listing context builds).
    let mut future_terms_by_origin: BTreeMap<&str, Vec<&view::terms::VenueTermRecord>> =
        BTreeMap::new();
    for (origin, _) in &keys {
        future_terms_by_origin
            .entry(origin.as_str())
            .or_insert_with(|| {
                view.structural_venue_terms_for(origin)
                    .filter(|term| {
                        term.scope.role.is_none()
                            && term
                                .effective_from
                                .iter()
                                .chain(&term.effective_until)
                                .any(|inst| instant_u64_ns(inst).is_some_and(|b| b > wall_ns))
                    })
                    .collect()
            });
    }

    let mut out = BTreeMap::new();
    for (origin, listing) in &keys {
        let ag = Agreement::of(Name::of(&listing.0, &listing.1));
        let mut declarations: Vec<(Vec<u8>, [u8; 32])> = Vec::new();
        let mut sources: Vec<(Key, [u8; 32])> = Vec::new();
        let mut valid_until_ns: Option<u64> = None;

        let decl_key = view::declaration_key(b'L', ag.id());
        if let Some(digest) = view.semantic_declared(&decl_key) {
            declarations.push((decl_key, digest));
        }
        for anc in view.agreement_lineage(&ag) {
            let ak = view::declaration_key(b'A', anc.id());
            if let Some(digest) = view.semantic_declared(&ak) {
                declarations.push((ak, digest));
            }
        }
        if let Some(resolved) = view.listing(&ag) {
            if let view::ScheduledTradingClose::Declared(close) = resolved.scheduled_trading_close()
            {
                if let Some(close_ns) = instant_u64_ns(&close) {
                    valid_until_ns = Some(match valid_until_ns {
                        Some(prior) => prior.min(close_ns),
                        None => close_ns,
                    });
                }
            }
            for param in &resolved.params {
                if let exact::schema::ParamValue::Source { source } = &param.value {
                    let sk = scoped_key(source.id());
                    if let Some(lineage) = view.source_lineage(source) {
                        if let SourceResolution::Active { version, .. } = lineage.resolution() {
                            if let Ok(sha) = <[u8; 32]>::try_from(version.digest.bytes()) {
                                sources.push((sk, sha));
                            }
                        }
                    }
                }
            }
            if let Some(future_terms) = future_terms_by_origin
                .get(origin.as_str())
                .filter(|terms| !terms.is_empty())
            {
                if let Ok(code) = std::str::from_utf8(resolved.agreement.id().code()) {
                    let mut ctx: Option<BTreeMap<String, String>> = None;
                    for term in future_terms {
                        let matches_scope = if term.scope.when.is_empty() {
                            true
                        } else {
                            let map = ctx.get_or_insert_with(|| {
                                view::terms::build_term_context(code, Some(&resolved), &[])
                            });
                            view::terms::scope_specificity(&term.scope, None, map).is_some()
                        };
                        if !matches_scope {
                            continue;
                        }
                        for instant in term.effective_from.iter().chain(&term.effective_until) {
                            if let Some(boundary) = instant_u64_ns(instant) {
                                if boundary > wall_ns {
                                    valid_until_ns = Some(match valid_until_ns {
                                        Some(prior) => prior.min(boundary),
                                        None => boundary,
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }
        for row in semantics.delta.readings(listing) {
            for anc in &row.depends.ancestors {
                let anc_ag = Agreement::of(Name::of(&anc.0, &anc.1));
                let ak = view::declaration_key(b'A', anc_ag.id());
                if let Some(digest) = view.semantic_declared(&ak) {
                    declarations.push((ak, digest));
                }
            }
            for (reg, code) in &row.depends.sources {
                let sk = (reg.as_bytes().to_vec(), code.as_bytes().to_vec());
                let src = exact::name::Source::of(Name::of(&sk.0, &sk.1));
                if let Some(lineage) = view.source_lineage(&src) {
                    if let SourceResolution::Active { version, .. } = lineage.resolution() {
                        if let Ok(sha) = <[u8; 32]>::try_from(version.digest.bytes()) {
                            sources.push((sk, sha));
                        }
                    }
                }
            }
        }
        declarations.sort();
        declarations.dedup();
        sources.sort();
        sources.dedup();
        out.insert(
            (origin.clone(), listing.clone()),
            ListingGuardFacts {
                declarations,
                sources,
                valid_until_ns,
            },
        );
    }
    out
}

/// Build a canonical [`SemanticGuard`] from pre-extracted [`ListingGuardFacts`] + `lowered`
/// (`O(|selected legs|)`, zero `&View` borrow inside [`PreparedCut::solve`]).
fn build_column_semantic_guard_from_facts(
    guard_facts: &BTreeMap<(String, Key), ListingGuardFacts>,
    lowered: &LoweredJointRelation,
    legs: &[crate::outcome::Leg],
) -> Option<SemanticGuard> {
    if legs.is_empty() {
        return None;
    }
    let mut declarations: Vec<(Vec<u8>, [u8; 32])> = Vec::new();
    let mut open_listings: Vec<Key> = Vec::new();
    let mut sources: Vec<(Key, [u8; 32])> = Vec::new();
    let mut selected_claims: BTreeSet<reading::semantic::egraph::ClaimKey> = BTreeSet::new();
    let mut valid_until_ns: Option<u64> = None;

    for leg in legs {
        open_listings.push(leg.listing.clone());
        selected_claims.insert(reading::semantic::egraph::ClaimKey {
            registry: String::from_utf8_lossy(&leg.listing.0).into_owned(),
            code: String::from_utf8_lossy(&leg.listing.1).into_owned(),
        });
        if let Some(facts) = guard_facts.get(&(leg.origin.clone(), leg.listing.clone())) {
            declarations.extend(facts.declarations.iter().cloned());
            sources.extend(facts.sources.iter().cloned());
            if let Some(until) = facts.valid_until_ns {
                valid_until_ns = Some(match valid_until_ns {
                    Some(prior) => prior.min(until),
                    None => until,
                });
            }
        }
    }

    let mut sem_gens: Vec<(u64, u64)> =
        reading::semantic::semgen::semgen_for_claims(lowered, Some(&selected_claims))
            .into_values()
            .collect();

    declarations.sort();
    declarations.dedup();
    open_listings.sort();
    open_listings.dedup();
    sources.sort();
    sources.dedup();
    sem_gens.sort();
    sem_gens.dedup();

    Some(SemanticGuard {
        declarations,
        open_listings,
        sources,
        valid_until_ns,
        sem_gens,
    })
}

fn decision_predicted_return(joint: &Joint, decision: &Decision) -> f64 {
    let Some(gain) = &decision.same_law_lower else {
        return 0.0;
    };
    let gain_f = q_f64(gain);
    if !gain_f.is_finite() || gain_f <= 0.0 {
        return 0.0;
    }
    let bankroll_usd = q_f64(&joint.bankroll.to_q());
    let mut new_risk_usd = 0.0;
    for &c in &decision.changed {
        let delta = decision.units[c].sub(&joint.hold[c]);
        if !delta.is_positive() {
            continue;
        }
        let delta_f = q_f64(&delta);
        let unit_res: f64 = joint.columns[c]
            .debits
            .iter()
            .map(|(_, amount)| q_f64(amount))
            .sum();
        new_risk_usd += delta_f * unit_res;
    }
    if new_risk_usd <= 0.0 {
        return 0.0;
    }
    (bankroll_usd * gain_f / new_risk_usd).clamp(0.0, 1.0)
}

#[allow(clippy::too_many_arguments)]
fn build_order_requests(
    guard_facts: &BTreeMap<(String, Key), ListingGuardFacts>,
    lowered: &LoweredJointRelation,
    joint: &Joint,
    decision: &Decision,
    bankroll: &BankrollState,
    times: &inputs::InputTimes,
    fixings: &Fixings,
    dependencies: &BTreeMap<(String, Key), Vec<QuoteGuard>>,
    issued: Stamp,
    menu: [u8; 32],
    chain: [u8; 32],
    cut: u64,
    deadline_monotonic_ns: u64,
    sleeve_of: &dyn Fn(&Column) -> Sleeve,
    forecast_until: &dyn Fn(&Column) -> Option<u64>,
    branch: Option<(usize, &ConditionalLaw)>,
) -> Result<(Vec<OrderRequest>, Vec<SleeveOrderRecord>), String> {
    let branch_law = branch.map(|(_, law)| law);
    let (mut send, cancel) = joint::orders(joint, decision)?;
    times
        .dispatch
        .prioritize(&mut send, joint, decision, bankroll, branch_law.is_some());
    let pred_return = decision_predicted_return(joint, decision);
    let id = |column: usize, leg: usize| {
        let mut h = Sha256::new();
        h.update(menu);
        h.update(column.to_le_bytes());
        h.update(leg.to_le_bytes());
        match branch {
            Some((branch_idx, _)) => {
                h.update([1u8]);
                h.update(branch_idx.to_le_bytes());
            }
            None => {
                h.update([0u8]);
            }
        }
        let digest: [u8; 32] = h.finalize().into();
        hex(&digest[..CLIENT_ID_BYTES])
    };
    let mut out = Vec::new();
    let mut sleeve_orders = Vec::new();
    for (column, leg_index, leg) in send {
        let client_order_id = id(column, if leg.quote.is_some() { 0 } else { leg_index });
        let intent = leg.order_intent()?;
        let pool =
            bankroll.pool_index(&leg.origin, leg.account.as_deref(), &leg.funding_asset()?)?;
        let funding_account = bankroll.pools[pool].account.clone();
        sleeve_orders.push(SleeveOrderRecord {
            client_order_id: client_order_id.clone(),
            sleeve: if decision.tier == Some(Tier::CertifiedSurplus) {
                Sleeve::CertifiedSurplus
            } else {
                sleeve_of(&joint.columns[column])
            },
            account: funding_account.clone(),
            origin: leg.origin.clone(),
            listing: leg.listing.clone(),
            is_short_leg: intent.is_short_leg(),
            is_buy: intent.is_buy(),
            complement_scale: leg.complement_scale()?.as_ref().map(q_f64),
            remaining_qty: q_f64(&leg.quantity),
            limit: q_f64(&leg.limit),
            predicted_return: pred_return,
        });
        if leg.quote.is_some() && leg_index != 0 {
            continue;
        }
        let claim = (leg.origin.clone(), leg.listing.clone());
        let replaced = branch_law.is_some_and(|b| b.claims.contains(&claim));
        let (mut guards, mut order_deadline) = inputs::order_guards(
            &leg,
            times,
            if replaced {
                None
            } else {
                fixings.get(&claim).map(Vec::as_slice)
            },
            issued,
            deadline_monotonic_ns,
        )?;
        if decision.tier != Some(Tier::CertifiedSurplus) {
            if let Some(until) = forecast_until(&joint.columns[column]) {
                order_deadline = if order_deadline == 0 {
                    until
                } else {
                    order_deadline.min(until)
                };
            }
        }
        if let Some(deps) = dependencies.get(&claim).filter(|_| !replaced) {
            guards.extend_from_slice(deps);
        }
        if let Some(b) = branch_law {
            guards.extend_from_slice(&b.guards);
        }
        let listing = Agreement::of(Name::of(&leg.listing.0, &leg.listing.1));
        let act = match &leg.quote {
            Some(quote) => quote.action(listing),
            None => Act::Enter {
                listing,
                intent,
                quantity: leg.quantity.clone(),
                limit: leg.limit.clone(),
                immediate: leg.mode.immediate(),
                post_only: leg.mode.post_only,
            },
        };
        let contingent = if joint.columns[column].sequential && leg_index > 0 {
            let parent_leg = &joint.columns[column].unit[0];
            let parent_pool = bankroll.pool_index(
                &parent_leg.origin,
                parent_leg.account.as_deref(),
                &parent_leg.funding_asset()?,
            )?;
            let parent_account = bankroll.pools[parent_pool].account.clone();
            let child_lot = leg
                .venue()
                .ok_or("contingent child order lacks venue terms")?
                .terms()
                .least_fill
                .clone();
            Some(view::ContingentParent {
                client_order_id: id(column, 0),
                origin: parent_leg.origin.clone(),
                account: Some(parent_account),
                parent_quantity: parent_leg.quantity.mul(&decision.units[column]),
                child_lot,
            })
        } else {
            None
        };
        let semantic = build_column_semantic_guard_from_facts(
            guard_facts,
            lowered,
            &joint.columns[column].unit,
        );
        out.push(OrderRequest {
            client_order_id,
            origin: leg.origin.clone(),
            account: Some(funding_account),
            act,
            deadline_monotonic_ns: order_deadline,
            decision: Some(DecisionRef {
                menu,
                alternative: u64::try_from(column).map_err(|_| "column index")?,
                chain,
                cut,
            }),
            guards,
            contingent,
            semantic,
        });
    }
    for (column, order) in cancel {
        let working = &bankroll.working_orders[order];
        out.push(OrderRequest {
            client_order_id: id(column, usize::MAX),
            origin: working.origin.clone(),
            account: Some(working.account.clone()),
            act: Act::Cancel {
                client_order_id: working.client_order_id.clone(),
            },
            deadline_monotonic_ns,
            decision: Some(DecisionRef {
                menu,
                alternative: u64::try_from(column).map_err(|_| "column index")?,
                chain,
                cut,
            }),
            guards: Vec::new(),
            contingent: None,
            semantic: None,
        });
    }
    Ok((out, sleeve_orders))
}

fn forecast_orders(
    legs: Vec<SleeveOrderRecord>,
    active_requests: &[OrderRequest],
    conditional_branches: &[ArmedBranch],
    record: &Value,
    digest: [u8; 32],
    issued: Stamp,
) -> Result<Vec<AttributedOrder>, String> {
    let cut = record["cut"].as_u64().ok_or("missing decision cut")?;
    let revision = hex(&Sha256::new()
        .chain_update(digest)
        .chain_update(cut.to_le_bytes())
        .chain_update(record["chain"].as_str().ok_or("missing chain")?)
        .chain_update(record["menu"].as_str().ok_or("missing menu")?)
        .chain_update(issued.wall_ns.to_le_bytes())
        .chain_update(issued.monotonic_ns.to_le_bytes())
        .finalize());
    let mut by_client = BTreeMap::new();
    let mut comparisons = BTreeMap::new();
    let mut bind =
        |branch: Option<usize>, orders: &[OrderRequest], priced: &Value| -> Result<(), String> {
            let label = match branch {
                Some(index) => index.to_string(),
                None => "active".into(),
            };
            let forecast = ForecastAttribution {
                cut,
                digest: hex(&digest),
                revision: revision.clone(),
                comparison_id: format!("{revision}/{label}"),
                issued_monotonic_ns: issued.monotonic_ns,
                valid_until_ns: orders.iter().map(|order| order.deadline_monotonic_ns).min(),
                branch,
                same_law_log_growth_lower: priced["same_law_lower"].as_str().map(str::to_owned),
                modeled_discounted_net_lower_usd: priced["economics"]
                    ["modeled_discounted_net_lower_usd"]
                    .as_str()
                    .map(str::to_owned),
            };
            for order in orders {
                if by_client
                    .insert(order.client_order_id.clone(), branch)
                    .is_some()
                {
                    return Err("order belongs to multiple portfolio comparisons".into());
                }
            }
            comparisons.insert(branch, forecast);
            Ok(())
        };
    if !active_requests.is_empty() {
        bind(None, active_requests, record)?;
    }
    let branches_json = match record["branches"].as_array() {
        Some(arr) => arr.as_slice(),
        None => &[],
    };
    if branches_json.len() != conditional_branches.len() {
        return Err("branch count mismatch".into());
    }
    for (index, (armed, branch_json)) in conditional_branches.iter().zip(branches_json).enumerate()
    {
        let Some(ids) = branch_json["orders"].as_array() else {
            return Err("missing branch order IDs".into());
        };
        if armed.requests.len() != ids.len()
            || !armed
                .requests
                .iter()
                .zip(ids)
                .all(|(order, id)| id.as_str() == Some(&order.client_order_id))
        {
            return Err("orders differ from selected branch".into());
        }
        bind(Some(index), &armed.requests, branch_json)?;
    }
    legs.into_iter()
        .map(|leg| {
            let index = by_client
                .get(&leg.client_order_id)
                .ok_or("leg outside selected portfolio")?;
            Ok(AttributedOrder {
                leg,
                forecast: Some(comparisons[index].clone()),
            })
        })
        .collect()
}

fn decision_acts(joint: &Joint, decision: &Decision, scoped: &Scoped) -> Vec<Value> {
    let mut columns = Vec::new();
    for &c in &decision.changed {
        let column = &joint.columns[c];
        let units = &decision.units[c];
        let source = match &column.source {
            Source::Menu { scope, alternative } => {
                json!({"menu": hex(&scoped.menus[*scope].id), "alternative": alternative})
            }
            Source::Working { scope, order } => {
                json!({"menu": hex(&scoped.menus[*scope].id), "working": order})
            }
        };
        columns.push(json!({
            "column": c,
            "kind": format!("{:?}", column.kind),
            "source": source,
            "units": ratio(units),
            "hold": ratio(&column.hold),
        }));
    }
    columns
}

#[allow(clippy::too_many_arguments)]
fn decision_record(
    joint: &Joint,
    decision: &Decision,
    scoped_refusals: &BTreeMap<String, u64>,
    scopes_len: usize,
    columns: Vec<Value>,
    menu: [u8; 32],
    chain: [u8; 32],
    cut: u64,
    cash: &Q,
    at_ns: &Q,
    rate: &Option<Q>,
    active_requests: &[OrderRequest],
    conditional_branches: &[ArmedBranch],
) -> Value {
    let tier = match decision.tier {
        None => Value::Null,
        Some(Tier::CertifiedSurplus) => json!("certified_surplus"),
        Some(Tier::CredalGrowth) => json!("credal_growth"),
    };
    let mut refusals: BTreeMap<String, u64> = scoped_refusals.clone();
    for (reason, count) in &decision.refusals {
        *refusals.entry(reason.clone()).or_default() += *count;
    }
    let all_order_ids: Vec<String> = active_requests
        .iter()
        .chain(conditional_branches.iter().flat_map(|b| b.requests.iter()))
        .map(|r| r.client_order_id.clone())
        .collect();
    json!({
        "cut": cut,
        "chain": hex(&chain),
        "menu": hex(&menu),
        "menu_version": MENU_VERSION,
        "at_ns": ratio(at_ns),
        "cash": ratio(cash),
        "observed_equity_log_rate_per_second": rate.as_ref().map(ratio),
        "tier": tier,
        "chosen": decision.chosen.as_ref().map(|w| json!({"lower": ratio(&w.lower.lower), "upper": ratio(&w.upper)})),
        "holding": decision.holding.as_ref().map(|w| json!({"lower": ratio(&w.lower.lower), "upper": ratio(&w.upper)})),
        "precision": ratio(&joint.precision),
        "portfolio_upper": decision.portfolio_upper.as_ref().map(ratio),
        "same_law_lower": decision.same_law_lower.as_ref().map(ratio),
        "search_interrupted": decision.timed_out,
        "scopes": scopes_len,
        "columns_total": joint.columns.len() + joint.projected_columns(),
        "columns_projected": joint.projected_columns(),
        "credal_rows": joint.problem.domain.bounds.len(),
        "generated": decision.generated,
        "rounds": decision.rounds,
        "acts": columns,
        "orders": all_order_ids,
        "refusals": refusals,
    })
}

fn decision_economics(
    joint: &Joint,
    decision: &Decision,
    bankroll: &BankrollState,
    requests: &[OrderRequest],
    incentives: &[Accrual],
    upstream: &BTreeMap<String, u64>,
) -> Result<Value, String> {
    let mut activity = BTreeMap::<&str, usize>::new();
    for request in requests {
        if matches!(request.act, Act::Enter { .. } | Act::RfqQuote { .. }) {
            *activity.entry(&request.origin).or_default() += 1;
        }
    }
    let mut duration = Some(Q::zero());
    let mut lock = Some(Q::zero());
    let mut cash_used = Q::zero();
    let mut selected = Vec::new();
    let combine = |a: &Option<Q>, b: &Option<Q>| match (a, b) {
        (Some(a), Some(b)) => Some(a.max(b)),
        (Some(_), None) | (None, Some(_)) | (None, None) => None,
    };
    for &j in &decision.changed {
        let column = &joint.columns[j];
        let units = &decision.units[j];
        let added = units.sub(&column.hold);
        if !added.is_positive() {
            continue;
        }
        let terms = column
            .unit
            .iter()
            .find_map(|leg| incentives.iter().find(|credit| credit.order.covers(leg)));
        let exposure = match terms {
            Some(credit) => Some(credit.seconds.clone()),
            None => joint.release[j].clone(),
        };
        let recover = combine(&exposure, &joint.release[j]);
        duration = combine(&duration, &exposure);
        lock = combine(&lock, &recover);
        for (pool, use_per_lot) in &joint.columns[j].debits {
            cash_used =
                cash_used.add(&use_per_lot.mul(&added).mul(&bankroll.pools[*pool].numeraire_rate));
        }
        selected.push(json!({
            "column": j,
            "exposure_seconds": exposure.as_ref().map(ratio),
            "legs": column.unit.iter().map(|leg| json!({
                "origin": leg.origin,
                "listing": String::from_utf8_lossy(&leg.listing.1),
                "quantity": ratio(&leg.quantity.mul(&added)),
                "limit": ratio(&leg.limit),
                "closing": leg.closing,
                "buys_listing": leg.side == Side::Buy,
            })).collect::<Vec<_>>(),
            "filled_release_seconds": joint.release[j].as_ref().map(ratio),
            "credit_due_seconds": terms.and_then(|c| c.release.as_ref()).map(ratio),
        }));
    }
    let [estimate, hourly, recovery_hourly] = if selected.is_empty() {
        [None, None, None]
    } else if let Some(net) = &decision.chosen_cash_floor {
        let h_fn = |secs: &Option<Q>| -> Result<Option<String>, String> {
            match secs.as_ref().filter(|s| s.is_positive()) {
                Some(s) => {
                    let f = proposer::qmath::q_div(&Q::from_u64(SECONDS_PER_HOUR), s)
                        .map_err(|e| e.to_string())?;
                    Ok(Some(ratio(&net.mul(&f))))
                }
                None => Ok(None),
            }
        };
        [Some(ratio(net)), h_fn(&duration)?, h_fn(&lock)?]
    } else if let Some(chosen) = &decision.chosen {
        let lower =
            cash_difference_floor(&joint.problem.domain, &decision.units, &joint.hold, chosen)
                .map_err(|e| e.to_string())?;
        let net = if joint.wealth_scale == PosQ::one() {
            lower
        } else {
            lower.mul(&joint.wealth_scale.to_q())
        };
        let h_fn = |secs: &Option<Q>| -> Result<Option<String>, String> {
            match secs.as_ref().filter(|s| s.is_positive()) {
                Some(s) => {
                    let f = proposer::qmath::q_div(&Q::from_u64(SECONDS_PER_HOUR), s)
                        .map_err(|e| e.to_string())?;
                    Ok(Some(ratio(&net.mul(&f))))
                }
                None => Ok(None),
            }
        };
        [Some(ratio(&net)), h_fn(&duration)?, h_fn(&lock)?]
    } else {
        [None, None, None]
    };
    Ok(json!({
        "priced_by_engine": upstream,
        "priced_incentive_orders": incentives.len(),
        "selected": selected,
        "entries_by_venue": activity,
        "new_reserve_usd": ratio(&cash_used),
        "modeled_discounted_net_lower_usd": estimate,
        "modeled_discounted_net_lower_usd_per_exposure_hour": hourly,
        "modeled_discounted_net_lower_usd_per_recovery_hour": recovery_hourly,
        "latest_declared_reuse_seconds": lock.filter(Q::is_positive).as_ref().map(ratio),
    }))
}

fn system_one_summary(
    census: &DecisionCensus,
    lowered: &LoweredJointRelation,
    credal_laws: usize,
) -> Value {
    json!({
        "withheld": 0,
        "lowered_claims": lowered.claims.len(),
        "factors": lowered.factors.len(),
        "credal_factors": lowered.credal_factors.len(),
        "credal_laws": credal_laws,
        "listings": census.listings,
        "readings": census.readings,
        "determinations": census.determinations,
        "trials": census.trials,
        "constructions": census.constructions,
        "without_program": census.without_program,
        "unexplained": census.unexplained,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::name::{Asset, Quantity, Source as NameSource};
    use exact::schema::{BookExtent, BookLevel, Digest, Param, ParamValue, SourceVersion};
    use reading::semantic::{
        egraph::{Allowed, ClaimKey, JointFactor, NormativeOutcome},
        publication::Publication,
    };
    use tape::record::{Direction, Seq};
    use view::{
        event::{AccountFact, PositionFact},
        terms::{
            utc_from_wall_ns, CapitalEnvironmentSpec, CashHistorySpec, ContractSpecRule,
            FeeFormulaSpec, OrderFeeFoldSpec, TermCitation, TermRole, TermScope, VenueTermRecord,
            VenueTermRule,
        },
        Event,
    };

    fn test_stamp(ns: u64) -> Stamp {
        Stamp {
            wall_ns: ns,
            monotonic_ns: ns,
        }
    }

    fn setup_arb_world() -> (std::path::PathBuf, intake::Fold, Engine, SemanticSnapshot, u64) {
        let dir = std::env::temp_dir().join(format!(
            "semarb-engine-test-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        ));
        let blobs = BlobStore::new(dir.clone());
        let mut fold = intake::Fold::with_blob_store(blobs.clone());
        let mut engine = Engine::new(blobs).expect("engine");

        let t0: u64 = 1_797_200_000_000_000_000;
        let close_ns = t0 + 3_600_000_000_000;
        let usd = Asset::of(Name::of(b"asset", b"USD"));
        let a = Agreement::of(Name::of(b"pub market", b"ARB-A"));
        let b = Agreement::of(Name::of(b"pub market", b"ARB-B"));
        let q = |n: u64, d: u64| {
            Q::from_u64_ratio(
                Sign::Pos,
                n,
                exact::num::PosMag::from_u64(d).expect("nonzero"),
            )
        };
        let cap_body = b"pub production clearing capital environment doc".to_vec();
        let cap_sha: [u8; 32] = Sha256::digest(&cap_body).into();
        let cap_src = NameSource::of(Name::of(b"source", b"pub_capital_doc"));
        let cap_ver = SourceVersion {
            source: cap_src.clone(),
            digest: Digest::from_bytes(&cap_sha).expect("sha"),
        };
        let bal_body = b"{\"available\":100}".to_vec();
        let bal_sha: [u8; 32] = Sha256::digest(&bal_body).into();
        let bal_src = NameSource::of(Name::of(b"account_evidence", b"pub_bal_0"));
        let bal_ver = SourceVersion {
            source: bal_src.clone(),
            digest: Digest::from_bytes(&bal_sha).expect("sha"),
        };
        let cap_cite = TermCitation {
            version: cap_ver.clone(),
            file: "pub_capital_doc".to_owned(),
            from: "pub".to_owned(),
            through: "doc".to_owned(),
            cells: None,
        };
        let events = vec![
            Event::WordStated {
                acting: vec!["pub".to_owned()],
            },
            Event::SourceServed {
                source: cap_src.clone(),
                digest: cap_ver.digest.clone(),
                version_tag: None,
                published_at: None,
                effective_at: None,
                supersedes: None,
                content_type: Some("text/plain".to_owned()),
                body: Some(cap_body.clone()),
                body_len: Some(u64::try_from(cap_body.len()).expect("len")),
                body_stored: false,
            },
            Event::VenueTermDeclared(VenueTermRecord {
                origin: "pub".to_owned(),
                id: "pub.capital".to_owned(),
                why: "test".to_owned(),
                effective_from: Some(utc_from_wall_ns(0)),
                effective_until: None,
                scope: TermScope::default(),
                rule: VenueTermRule::CapitalEnvironment(CapitalEnvironmentSpec {
                    domain: "pub".to_owned(),
                    hosts: BTreeMap::from([(
                        "api.pub.test".to_owned(),
                        "production".to_owned(),
                    )]),
                    statement_entity: None,
                    account_routes: Vec::new(),
                }),
                provenance: vec![cap_cite.clone()],
            }),
            Event::AccountTerms {
                replace_scope: true,
                origin: "pub".to_owned(),
                account: "acct".to_owned(),
                scope: Agreement::of(Name::of(b"capital_environment", b"acct")),
                params: vec![
                    Param {
                        quantity: Quantity::of(Name::of(b"capital_environment", b"authenticated_host")),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Name::of(b"host", b"api.pub.test")),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Name::of(b"capital_environment", b"capital_environment")),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Name::of(b"env", b"production")),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Name::of(b"capital_environment", b"clearing_identity")),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Name::of(b"domain", b"pub")),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Name::of(b"capital_environment", b"term_source")),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Name::of(b"sha256", hex(&cap_sha).as_bytes())),
                        },
                    },
                ],
            },
            Event::AccountSourceServed {
                origin: "pub".to_owned(),
                account: "acct".to_owned(),
                source: bal_src,
                digest: bal_ver.digest.clone(),
                body: Some(bal_body.clone()),
                body_len: Some(u64::try_from(bal_body.len()).expect("len")),
                body_stored: false,
            },
            Event::VenueTermDeclared(VenueTermRecord {
                origin: "pub".to_owned(),
                id: "pub.contract".to_owned(),
                why: "test".to_owned(),
                effective_from: Some(utc_from_wall_ns(0)),
                effective_until: None,
                scope: TermScope::default(),
                rule: VenueTermRule::ContractSpec(ContractSpecRule {
                    is_binary: true,
                    full_payout: Some(Q::one()),
                    settlement_currency: Some(usd.clone()),
                    trading_close: vec![(TermScope::default(), "close_time".to_owned())],
                    answer_side: Vec::new(),
                    contract_size: None,
                    short_unbounded: false,
                    admits_sell: true,
                    exchange: None,
                    measured: None,
                }),
                provenance: vec![cap_cite.clone()],
            }),
            Event::VenueTermDeclared(VenueTermRecord {
                origin: "pub".to_owned(),
                id: "pub.fee.taker".to_owned(),
                why: "test".to_owned(),
                effective_from: Some(utc_from_wall_ns(0)),
                effective_until: None,
                scope: TermScope {
                    role: Some(TermRole::Taker),
                    when: Vec::new(),
                },
                rule: VenueTermRule::FeeFormula(FeeFormulaSpec::Zero),
                provenance: vec![cap_cite.clone()],
            }),
            Event::VenueTermDeclared(VenueTermRecord {
                origin: "pub".to_owned(),
                id: "pub.fee.maker".to_owned(),
                why: "test".to_owned(),
                effective_from: Some(utc_from_wall_ns(0)),
                effective_until: None,
                scope: TermScope {
                    role: Some(TermRole::Maker),
                    when: Vec::new(),
                },
                rule: VenueTermRule::FeeFormula(FeeFormulaSpec::Zero),
                provenance: vec![cap_cite.clone()],
            }),
            Event::VenueTermDeclared(VenueTermRecord {
                origin: "pub".to_owned(),
                id: "pub.fold".to_owned(),
                why: "test".to_owned(),
                effective_from: Some(utc_from_wall_ns(0)),
                effective_until: None,
                scope: TermScope::default(),
                rule: VenueTermRule::OrderFeeFold(OrderFeeFoldSpec::PerFill),
                provenance: vec![cap_cite.clone()],
            }),
            Event::VenueTermDeclared(VenueTermRecord {
                origin: "pub".to_owned(),
                id: "pub.tick".to_owned(),
                why: "test".to_owned(),
                effective_from: Some(utc_from_wall_ns(0)),
                effective_until: None,
                scope: TermScope::default(),
                rule: VenueTermRule::PriceTick {
                    quantum: PosQ::unit_fraction(
                        exact::num::PosMag::from_u64(100).expect("nonzero"),
                    ),
                },
                provenance: vec![cap_cite.clone()],
            }),
            Event::VenueTermDeclared(VenueTermRecord {
                origin: "pub".to_owned(),
                id: "pub.lot".to_owned(),
                why: "test".to_owned(),
                effective_from: Some(utc_from_wall_ns(0)),
                effective_until: None,
                scope: TermScope::default(),
                rule: VenueTermRule::LeastFill {
                    quantum: PosQ::one(),
                },
                provenance: vec![cap_cite.clone()],
            }),
            Event::VenueTermDeclared(VenueTermRecord {
                origin: "pub".to_owned(),
                id: "pub.bal".to_owned(),
                why: "test".to_owned(),
                effective_from: Some(utc_from_wall_ns(0)),
                effective_until: None,
                scope: TermScope::default(),
                rule: VenueTermRule::BalancePrecision {
                    asset: "USD".to_owned(),
                    quantum: PosQ::unit_fraction(
                        exact::num::PosMag::from_u64(100).expect("nonzero"),
                    ),
                },
                provenance: vec![cap_cite.clone()],
            }),
            Event::VenueTermDeclared(VenueTermRecord {
                origin: "pub".to_owned(),
                id: "pub.history".to_owned(),
                why: "test".to_owned(),
                effective_from: Some(utc_from_wall_ns(0)),
                effective_until: None,
                scope: TermScope::default(),
                rule: VenueTermRule::CashHistoryStreams(CashHistorySpec {
                    balance_stream: Some("rest/balance".to_owned()),
                    history_streams: Vec::new(),
                    position_inventory_stream: None,
                    unfiltered_paths: BTreeMap::new(),
                }),
                provenance: vec![cap_cite],
            }),
            Event::PositionEvidence {
                origin: "pub".to_owned(),
                account: "acct".to_owned(),
                fact: PositionFact::Inventory {
                    attestations: Vec::new(),
                },
            },
            Event::AccountEvidence {
                origin: "pub".to_owned(),
                account: "acct".to_owned(),
                asset: usd.clone(),
                fact: AccountFact::AttestationSource { source: bal_ver },
            },
            Event::BalanceAttested {
                origin: "pub".to_owned(),
                account: "acct".to_owned(),
                asset: usd.clone(),
                total_cash: Some(Q::from_u64(100)),
                available: Some(Q::from_u64(100)),
                hold: Some(Q::zero()),
                net_liquidation: Some(Q::from_u64(100)),
                as_of: None,
                includes: None,
                params: Vec::new(),
            },
            Event::ListingDeclared {
                listing: a.clone(),
                constituting_source: cap_src.clone(),
                params: vec![
                    Param {
                        quantity: exact::name::Quantity::of(Name::of(b"term", b"close time")),
                        value: ParamValue::Instant {
                            value: utc_from_wall_ns(close_ns),
                        },
                    },
                    Param {
                        quantity: exact::name::Quantity::of(Name::of(b"pub", b"quote_currency")),
                        value: ParamValue::Asset { asset: usd.clone() },
                    },
                ],
                legs: Vec::new(),
            },
            Event::ListingDeclared {
                listing: b.clone(),
                constituting_source: cap_src,
                params: vec![
                    Param {
                        quantity: exact::name::Quantity::of(Name::of(b"term", b"close time")),
                        value: ParamValue::Instant {
                            value: utc_from_wall_ns(close_ns),
                        },
                    },
                    Param {
                        quantity: exact::name::Quantity::of(Name::of(b"pub", b"quote_currency")),
                        value: ParamValue::Asset { asset: usd.clone() },
                    },
                ],
                legs: Vec::new(),
            },
            Event::BookSnapshot {
                origin: "pub".to_owned(),
                stream_id: 1,
                listing: a.clone(),
                extent: BookExtent::Full,
                bids: vec![BookLevel {
                    price: q(35, 100),
                    qty: Q::from_u64(10),
                }],
                asks: vec![BookLevel {
                    price: q(40, 100),
                    qty: Q::from_u64(10),
                }],
                sequence: Some(1),
            },
            Event::BookSnapshot {
                origin: "pub".to_owned(),
                stream_id: 1,
                listing: b.clone(),
                extent: BookExtent::Full,
                bids: vec![BookLevel {
                    price: q(35, 100),
                    qty: Q::from_u64(10),
                }],
                asks: vec![BookLevel {
                    price: q(40, 100),
                    qty: Q::from_u64(10),
                }],
                sequence: Some(2),
            },
        ];

        let mut seq = 0u64;
        for ev in events {
            let is_bal = matches!(ev, Event::BalanceAttested { .. });
            // BalanceAttested binds to the same cut as the immediately preceding AttestationSource.
            let cut = if is_bal { seq - 1 } else { seq };
            let ts = t0 + cut * 1_000;
            let st = test_stamp(ts);
            fold.folded_mut().apply_delivery(cut, st, &ev, true, None);
            let env = Envelope {
                seq: Seq(cut),
                stamp: tape::clock::Stamp {
                    wall_ns: st.wall_ns,
                    monotonic_ns: st.monotonic_ns,
                },
                record: Record::Frame {
                    stream_id: 1,
                    origin: "pub".to_owned(),
                    channel: "test".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 0,
                    payload: Vec::new(),
                },
            };
            let step = intake::FoldOutcome {
                trade: None,
                reportable: None,
                cut,
                stamp: st,
                transition: view::Transition {
                    cut,
                    stamp: st,
                    ops: vec![view::Op::Apply {
                        event: ev.clone(),
                        sequenced: true,
                        sending_wall_ns: None,
                    }],
                },
                events: vec![ev],
                observations: Vec::new(),
                bulletins: Vec::new(),
                decode_error: None,
                forecast_receipt: None,
                latency: Vec::new(),
                routes: Vec::new(),
                requests: Vec::new(),
                stated_by: None,
                public: true,
            };
            engine
                .observe_step(&env, fold.folded(), &step)
                .expect("observe_step");
            if !is_bal {
                seq += 1;
            }
        }
        // Establish a real 60 s unbroken quiet socket window + measured 1 ms route RTT on `"pub"`
        // so cold-IOC fill laws derive a strictly positive survival floor from observed physics.
        let quiet_dt_ns: u64 = 60_000_000_000;
        let quiet_events = [
            Event::BookSnapshot {
                origin: "pub".to_owned(),
                stream_id: 1,
                listing: a.clone(),
                extent: BookExtent::Full,
                bids: vec![BookLevel {
                    price: q(35, 100),
                    qty: Q::from_u64(10),
                }],
                asks: vec![BookLevel {
                    price: q(40, 100),
                    qty: Q::from_u64(10),
                }],
                sequence: Some(3),
            },
            Event::BookSnapshot {
                origin: "pub".to_owned(),
                stream_id: 1,
                listing: b.clone(),
                extent: BookExtent::Full,
                bids: vec![BookLevel {
                    price: q(35, 100),
                    qty: Q::from_u64(10),
                }],
                asks: vec![BookLevel {
                    price: q(40, 100),
                    qty: Q::from_u64(10),
                }],
                sequence: Some(4),
            },
        ];
        for (idx, ev) in quiet_events.into_iter().enumerate() {
            let cut = seq;
            let ts = t0 + quiet_dt_ns + cut * 1_000;
            let st = test_stamp(ts);
            fold.folded_mut().apply_delivery(cut, st, &ev, true, None);
            let env = Envelope {
                seq: Seq(cut),
                stamp: tape::clock::Stamp {
                    wall_ns: st.wall_ns,
                    monotonic_ns: st.monotonic_ns,
                },
                record: Record::Frame {
                    stream_id: 1,
                    origin: "pub".to_owned(),
                    channel: "test".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 0,
                    payload: Vec::new(),
                },
            };
            let routes = if idx == 1 {
                vec![intake::Route::TcpRoundTrip {
                    origin: "pub".to_owned(),
                    endpoint: "api.pub.test".to_owned(),
                    stream_id: Some(1),
                    kernel_stamps: true,
                    sampled_ns: ts,
                    smoothed_ns: 1_000_000,
                    variation_ns: 100_000,
                    least_ns: Some(1_000_000),
                }]
            } else {
                Vec::new()
            };
            let step = intake::FoldOutcome {
                trade: None,
                reportable: None,
                cut,
                stamp: st,
                transition: view::Transition {
                    cut,
                    stamp: st,
                    ops: vec![view::Op::Apply {
                        event: ev.clone(),
                        sequenced: true,
                        sending_wall_ns: None,
                    }],
                },
                events: vec![ev],
                observations: Vec::new(),
                bulletins: Vec::new(),
                decode_error: None,
                forecast_receipt: None,
                latency: Vec::new(),
                routes,
                requests: Vec::new(),
                stated_by: None,
                public: true,
            };
            engine
                .observe_step(&env, fold.folded(), &step)
                .expect("observe_step quiet");
            seq += 1;
        }
        let check_br = BankrollState::from_view(
            fold.folded(),
            &mut Compiler::default(),
            (b"asset".to_vec(), b"USD".to_vec()),
            &utc_from_wall_ns(t0 + quiet_dt_ns + seq * 1_000),
        )
        .expect("bankroll");
        assert!(
            !check_br.pools.is_empty(),
            "setup_arb_world pool excluded: {:?}, refusals: {:?}",
            check_br.excluded,
            check_br.refusals,
        );

        let ck_a = ClaimKey {
            registry: "pub market".to_owned(),
            code: "ARB-A".to_owned(),
        };
        let ck_b = ClaimKey {
            registry: "pub market".to_owned(),
            code: "ARB-B".to_owned(),
        };
        // Void-safe certified surplus: both claims settle at 1 in every non-void world, so buying
        // both at 0.40 yields >= 0 across ALL 4 worlds including partial voids `(Void, 1)` & `(1, Void)`.
        // Also populate `lowered.claims` so `semgen_for_claims` emits live non-empty `sem_gens`
        // pairs verified end-to-end against `intake::guards::GuardBook::observe_semgens`.
        let make_claim_row = |claim: ClaimKey| {
            use reading::formula::{Bindings, Graph, Program};
            use reading::semantic::{
                depends::Depends,
                egraph::{ClauseId, CoordSpan, LoweredClaim, LoweredReading},
                model::ByteSpan,
            };
            let graph = Graph {
                requirements: Vec::new(),
                flows: Vec::new(),
            };
            LoweredClaim {
                claim,
                clause: ClauseId::new("pub", ByteSpan { start: 0, end: 1 }).expect("clause"),
                edge: "e".to_owned(),
                construction: None,
                basis: None,
                observation: CoordSpan::new("pub", ByteSpan { start: 0, end: 1 }).expect("span"),
                fixed: Bindings::new(),
                slots: 0,
                programs: vec![Program::new(graph.clone())],
                reading: LoweredReading::Collapsed {
                    program: Program::new(graph),
                },
                observation_term: None,
                depends: Depends::default(),
            }
        };
        let mut lowered = LoweredJointRelation::default();
        lowered.claims.push(make_claim_row(ck_a.clone()));
        lowered.claims.push(make_claim_row(ck_b.clone()));
        lowered.factors.push(JointFactor {
            declared_by: None,
            claims: vec![ck_a.clone(), ck_b.clone()],
            observation: None,
            allowed: Allowed::Rows(vec![vec![
                NormativeOutcome::Cash(Q::one()),
                NormativeOutcome::Cash(Q::one()),
            ]]),
            authorities: Vec::new(),
        });
        // Empirical non-void credal bound (`P((1, 1)) >= ~0.98` from 1,000 settled pairs) so the
        // adversary in `K` cannot place probability 1.0 on the zero-gain `(Void, Void)` world.
        lowered.credal_factors.push(JointFactor {
            declared_by: None,
            claims: vec![ck_a.clone(), ck_b.clone()],
            observation: None,
            allowed: Allowed::Rows(vec![vec![
                NormativeOutcome::Cash(Q::one()),
                NormativeOutcome::Cash(Q::one()),
            ]]),
            authorities: vec![reading::semantic::egraph::WallAuthority::Inferred {
                reader_version: "test".to_owned(),
                kind: "settlement".to_owned(),
                pairs: 1_000,
                disagreements: 0,
            }],
        });

        let publication = Publication::attach(seq, 1, lowered).expect("publication");
        let sem = SemanticSnapshot {
            cut: seq,
            lowered: Arc::clone(publication.snapshot()),
            delta: Arc::clone(publication.delta()),
            census: DecisionCensus {
                listings: 2,
                readings: 2,
                ..DecisionCensus::default()
            },
        };
        (dir, fold, engine, sem, t0)
    }

    #[test]
    fn engine_observe_step_and_decide_certifies_trade_with_zero_withheld_and_replay_parity() {
        fn assert_send<T: Send>() {}
        assert_send::<PreparedCut>();

        let (dir1, mut fold1, mut engine1, sem1, t0) = setup_arb_world();
        let (dir2, mut fold2, mut engine2, sem2, _) = setup_arb_world();
        let issued = test_stamp(t0 + 60_100_000_000);

        // Live path: prepare_cut on "one-view", then solve completely off-thread on a worker!
        let prepared = engine1
            .prepare_cut(fold1.folded_mut(), [7u8; 32], &sem1, &[], issued)
            .expect("prepare_cut 1")
            .expect("dirty island prepared");
        assert_eq!(prepared.dirty_island_count(), 1);
        let run1 = std::thread::spawn(move || prepared.solve())
            .join()
            .expect("worker thread")
            .expect("solve 1");

        // Replay path: synchronous Engine::decide produces bit-identical output!
        let run2 = engine2
            .decide(fold2.folded_mut(), [7u8; 32], &sem2, &[], issued)
            .expect("decide 2");

        assert_eq!(run1.len(), 1);
        assert_eq!(run2.len(), 1);
        let out1 = &run1[0];
        let out2 = &run2[0];
        assert_eq!(out1.scope_key, "pub");
        assert_eq!(out1.scope_origins, BTreeSet::from(["pub".to_owned()]));
        assert_eq!(out1.menu_digest, out2.menu_digest);
        assert_eq!(out1.record, out2.record, "live off-thread solve and replay must be bit-identical");
        assert_eq!(out1.record["system_one"]["withheld"], json!(0));
        assert_eq!(
            out1.record["tier"],
            json!("credal_growth"),
            "expected certified credal_growth (void-safe + cold-IOC fill law); refusals={}",
            out1.record["refusals"]
        );
        assert!(out1.record["order_attribution"].as_array().is_some_and(|a| a.len() == 2));
        assert!(out1.record["authorizations"].as_array().is_some_and(|a| a.len() == 2));
        assert_eq!(out1.active_requests.len(), 2, "must emit both certified arb legs");
        assert!(out1.conditional_branches.is_empty());
        let (guards, _breaches) = intake::guards::GuardBook::new();
        let semgen_table: BTreeMap<u64, u64> =
            reading::semantic::semgen::semgen_for_claims(&sem1.lowered, None)
                .into_values()
                .collect();
        assert_eq!(semgen_table.len(), 2, "semgen_for_claims must cover both claims");
        for req in &out1.active_requests {
            assert_eq!(
                req.deadline_monotonic_ns,
                u64::MAX,
                "unbounded active order normalizes 0 -> u64::MAX so capture::orders admits it"
            );
            let sem = req.semantic.as_ref().expect("direct SemanticGuard built from ONE View");
            assert!(!sem.declarations.is_empty());
            assert!(sem.valid_until_ns.is_some());
            assert!(!sem.sem_gens.is_empty(), "selected legs must carry non-empty SemGen digests");
            // Fail-closed before GuardBook::observe_semgens publishes the in-memory table!
            assert_eq!(
                guards.check_semantic_pre_send(sem, issued.wall_ns),
                Err("semantic_guard_semgen_changed")
            );
        }
        guards.observe_semgens(out1.cut, semgen_table);
        for req in &out1.active_requests {
            let sem = req.semantic.as_ref().expect("guard");
            assert_eq!(
                guards.check_semantic_pre_send(sem, issued.wall_ns),
                Ok(()),
                "matching in-memory SemGen table must admit certified order pre-send"
            );
        }

        // Gating check (#4932): repeating prepare_cut at the SAME semantics.delta.revision with no
        // new book changes MUST return Ok(None) (0 redundant island solves even though
        // sem1.delta.changed_claims is non-empty).
        let repeat = engine1
            .prepare_cut(
                fold1.folded_mut(),
                [7u8; 32],
                &sem1,
                &[],
                test_stamp(t0 + 60_200_000_000),
            )
            .expect("repeat prepare_cut");
        assert!(repeat.is_none(), "unchanged semantic revision must not re-dirty island");

        // Verify SleeveLedger::observe_record directly attributes ONE-View EconomicDecision
        // records (no StagedDecision/GrantActivation needed) AND preserves unrelated origins when
        // another origin emits a Hold (empty/omitted order_attribution)!
        let dec_payload = serde_json::to_vec(&out1.record).expect("json");
        let dec_rec = Record::EconomicDecision {
            cut: Seq(out1.cut),
            schema: tape::record::ECONOMIC_INLINE_SCHEMA,
            payload: dec_payload,
        };
        let mut sleeves = SleeveLedger::new();
        sleeves.observe_record(&dec_rec, out1.cut, None).expect("observe direct decision");
        assert_eq!(
            sleeves.attributed_sides().count(),
            2,
            "SleeveLedger must attribute both legs from direct EconomicDecision"
        );
        let other_hold = Record::EconomicDecision {
            cut: Seq(out1.cut + 1),
            schema: tape::record::ECONOMIC_INLINE_SCHEMA,
            payload: serde_json::to_vec(&json!({
                "cut": out1.cut + 1,
                "scope_origins": ["other-venue"],
                "tier": Value::Null,
                "orders": [],
            }))
            .expect("hold json"),
        };
        sleeves.observe_record(&other_hold, out1.cut + 1, None).expect("observe other-venue hold");
        assert_eq!(
            sleeves.attributed_sides().count(),
            2,
            "Hold on another origin must NOT wipe pub's active sleeve attribution"
        );
        let pub_hold = Record::EconomicDecision {
            cut: Seq(out1.cut + 2),
            schema: tape::record::ECONOMIC_INLINE_SCHEMA,
            payload: serde_json::to_vec(&json!({
                "cut": out1.cut + 2,
                "scope_origins": ["pub"],
                "tier": Value::Null,
                "orders": [],
            }))
            .expect("pub hold json"),
        };
        sleeves.observe_record(&pub_hold, out1.cut + 2, None).expect("observe pub hold");
        assert_eq!(
            sleeves.attributed_sides().count(),
            0,
            "Hold on pub itself must clear pub's sleeve attribution"
        );

        let _ = std::fs::remove_dir_all(&dir1);
        let _ = std::fs::remove_dir_all(&dir2);
    }

    #[test]
    fn engine_requeue_unsolved_preserves_evicted_dirty_origins_across_cuts() {
        let (dir, mut fold, mut engine, sem, t0) = setup_arb_world();
        let issued1 = test_stamp(t0 + 60_100_000_000);
        let issued2 = test_stamp(t0 + 60_200_000_000);

        // Prepare Cut 1 (dirtying "pub"), simulate SolveQueue::push_latest evicting Cut 1 before
        // the solver thread runs, and hand it back via `requeue_unsolved`.
        let evicted = engine
            .prepare_cut(fold.folded_mut(), [7u8; 32], &sem, &[], issued1)
            .expect("prepare_cut 1")
            .expect("cut 1 must dirty pub");
        assert_eq!(evicted.dirty_island_count(), 1);
        engine.requeue_unsolved(evicted);

        // Cut 2 has ZERO new book or semantic changes — without `requeue_unsolved` it would
        // return `Ok(None)` and permanently drop "pub"! With `requeue_unsolved`, Cut 2 MUST
        // re-emit "pub" and certify both orders.
        let prepared2 = engine
            .prepare_cut(fold.folded_mut(), [7u8; 32], &sem, &[], issued2)
            .expect("prepare_cut 2")
            .expect("requeued dirty origin must survive into next prepare_cut");
        assert_eq!(prepared2.dirty_island_count(), 1);
        let outputs = prepared2.solve().expect("solve 2");
        assert_eq!(outputs.len(), 1);
        assert_eq!(outputs[0].active_requests.len(), 2);

        // Once Cut 2 has been solved (not requeued), Cut 3 with zero new changes stays idle.
        let quiet = engine
            .prepare_cut(
                fold.folded_mut(),
                [7u8; 32],
                &sem,
                &[],
                test_stamp(t0 + 60_300_000_000),
            )
            .expect("prepare_cut 3");
        assert!(quiet.is_none());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn engine_require_inputs_refuses_future_dated_books() {
        let (dir, mut fold, mut engine, sem, t0) = setup_arb_world();
        // Book snapshots landed at t0 + 15_000 and t0 + 16_000; issuing at t0 + 5_000 is earlier
        // than the observed books, so `require_inputs` MUST refuse both legs fail-closed.
        let out = engine
            .decide(fold.folded_mut(), [7u8; 32], &sem, &[], test_stamp(t0 + 5_000))
            .expect("decide future book");
        assert_eq!(out.len(), 1);
        assert_eq!(out[0].scope_origins, BTreeSet::from(["pub".to_owned()]));
        assert!(out[0].active_requests.is_empty(), "future-dated books must emit zero orders");
        assert!(out[0].conditional_branches.is_empty());
        assert!(
            out[0].record["refusals"]["order cites future evidence"]
                .as_u64()
                .is_some_and(|n| n > 0),
            "expected future-evidence refusal; got refusals={}",
            out[0].record["refusals"]
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn engine_runs_end_to_end_on_real_kalshi_catalog_with_direct_system_one_and_replay_parity() {
        use reading::semantic::{direct::DirectSystemOne, live::SystemOne};
        let dir = std::env::temp_dir().join(format!(
            "semarb-engine-kalshi-test-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        ));
        let blobs = BlobStore::new(dir.clone());
        let sources = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
        let bundle = intake::provenance::load_source_bundle(&sources).expect("source bundle");
        let catalog_fixture: serde_json::Value = serde_json::from_str(include_str!(
            "../../../rows/evidence/fixtures/kalshi/rest_market_catalog.json"
        ))
        .expect("kalshi fixture");
        let catalog_payload = serde_json::to_vec(&catalog_fixture["payload"]).expect("payload");
        let t0: u64 = 1_797_264_300_000_000_000;

        let run_once = || -> Vec<DecisionOutput> {
            let mut fold = intake::Fold::declared().expect("declarations");
            let mut engine = Engine::new(blobs.clone()).expect("engine");
            let mut seq = 0u64;
            for frame in &bundle.frames {
                let env = Envelope {
                    seq: Seq(seq),
                    stamp: tape::clock::Stamp {
                        wall_ns: t0 + seq,
                        monotonic_ns: t0 + seq,
                    },
                    record: Record::Frame {
                        stream_id: 0,
                        origin: frame.origin.clone(),
                        channel: frame.channel.clone(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: 200,
                        payload: frame.payload.clone(),
                    },
                };
                let step = fold.take(&env);
                engine
                    .observe_step(&env, fold.folded(), &step)
                    .expect("observe bundle frame");
                seq += 1;
            }
            let cat_env = Envelope {
                seq: Seq(seq),
                stamp: tape::clock::Stamp {
                    wall_ns: t0 + seq,
                    monotonic_ns: t0 + seq,
                },
                record: Record::Frame {
                    stream_id: 0,
                    origin: "kalshi".to_owned(),
                    channel: "rest/markets".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload: catalog_payload.clone(),
                },
            };
            let cat_step = fold.take(&cat_env);
            engine
                .observe_step(&cat_env, fold.folded(), &cat_step)
                .expect("observe kalshi catalog");
            let mut s1 = DirectSystemOne::open(
                SystemOne::new("test").expect("s1"),
                fold.view(),
                true,
            )
            .expect("DirectSystemOne");
            let sem = s1.snapshot();
            assert!(sem.census.listings > 0, "real Kalshi catalog must populate DirectSystemOne");
            engine
                .decide(
                    fold.folded_mut(),
                    [9u8; 32],
                    &sem,
                    &[],
                    test_stamp(t0 + seq + 10_000),
                )
                .expect("decide")
        };
        let out1 = run_once();
        let out2 = run_once();
        assert_eq!(out1.len(), out2.len());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn engine_panel_on_request_emits_zero_counterfactual_fill_kinds_on_book_ticks() {
        let (dir, mut fold, mut engine, _sem, base_wall) = setup_arb_world();
        let base_mono = match fold.view().last_stamp() {
            Some(s) => s.monotonic_ns,
            None => 1_000_000_000u64,
        };
        let rtt_seq = fold.view().cut_u64();

        // Feed real kernel `tcp_rtt` sample so `routes.measured("pub")` is live.
        let rtt_payload = serde_json::to_vec(&serde_json::json!({
            "schema": 2,
            "series": [],
            "routes": [{
                "kind": "tcp_rtt",
                "origin": "pub",
                "endpoint": "ws/markets",
                "stream_id": 1,
                "kernel_stamps": false,
                "sampled_ns": base_mono + 100,
                "rtt_ns": 15_000_000,
                "rttvar_ns": 2_000_000,
                "min_rtt_ns": null,
            }]
        }))
        .expect("rtt json");
        let rtt_env = Envelope {
            seq: Seq(rtt_seq),
            stamp: tape::clock::Stamp {
                wall_ns: base_wall + 100,
                monotonic_ns: base_mono + 100,
            },
            record: Record::Frame {
                stream_id: 0,
                origin: "capture".to_owned(),
                channel: "runtime/latency".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: rtt_payload,
            },
        };
        let rtt_step = fold.take(&rtt_env);
        engine
            .observe_step(&rtt_env, fold.folded(), &rtt_step)
            .expect("observe tcp_rtt");
        assert!(
            engine.panel.round_trips(rtt_seq + 1).measured("pub").is_some(),
            "Markout::on_request must still track real kernel tcp_rtt routes"
        );

        // Feed 25 book ticks after `tcp_rtt` with zero real desk `Op::OrderEntered`.
        let q = |n: u64, d: u64| {
            Q::from_u64_ratio(
                Sign::Pos,
                n,
                exact::num::PosMag::from_u64(d).expect("nonzero"),
            )
        };
        let listing_a = Agreement::of(Name::of(b"pub market", b"ARB-A"));
        for i in 1..=25u64 {
            let cut = fold.view().cut_u64();
            let mono = base_mono + i * 1_000_000_000;
            let st = test_stamp(mono);
            let ev = Event::BookSnapshot {
                origin: "pub".to_owned(),
                listing: listing_a.clone(),
                stream_id: 1,
                extent: BookExtent::Full,
                bids: vec![BookLevel {
                    price: q(40, 100),
                    qty: Q::from_u64(10 + i),
                }],
                asks: vec![BookLevel {
                    price: q(42, 100),
                    qty: Q::from_u64(10 + i),
                }],
                sequence: Some(10 + i),
            };
            fold.folded_mut().apply(cut, st, &ev);
            let step = intake::FoldOutcome {
                trade: None,
                reportable: None,
                cut,
                stamp: st,
                transition: view::Transition {
                    cut,
                    stamp: st,
                    ops: vec![view::Op::Apply {
                        event: ev.clone(),
                        sequenced: true,
                        sending_wall_ns: None,
                    }],
                },
                events: vec![ev],
                observations: Vec::new(),
                bulletins: Vec::new(),
                decode_error: None,
                forecast_receipt: None,
                latency: Vec::new(),
                routes: Vec::new(),
                requests: Vec::new(),
                stated_by: None,
                public: true,
            };
            let env = Envelope {
                seq: Seq(cut),
                stamp: tape::clock::Stamp {
                    wall_ns: base_wall + i * 1_000_000_000,
                    monotonic_ns: mono,
                },
                record: Record::Frame {
                    stream_id: 1,
                    origin: "pub".to_owned(),
                    channel: "ws/book".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload: Vec::new(),
                },
            };
            engine
                .observe_step(&env, fold.folded(), &step)
                .expect("observe book tick");
        }
        assert_eq!(
            engine.fills.kinds().len(),
            0,
            "read-only book ticks must produce zero counterfactual fill_kinds"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn engine_shadow_valuation_admits_attested_read_only_pools_with_zero_wire_orders() {
        let (dir, mut fold, live_engine, sem, base_wall) = setup_arb_world();
        // Rebuild the exact same attested production world WITHOUT `Event::WordStated`
        // (matching `semarb live --key ...` with no `--word` custody inception).
        let mut shadow_fold = intake::Fold::with_blob_store(BlobStore::new(dir.clone()));
        let last = fold.view().last_stamp().expect("stamp");
        let base_mono = last.monotonic_ns;
        assert!(fold.view().word().is_some());
        let mut shadow_engine = live_engine.with_shadow_valuation(true);
        let issued = view::Stamp {
            wall_ns: last.wall_ns + 1_000,
            monotonic_ns: last.monotonic_ns + 1_000,
        };
        // Even on a custody-bearing fold, `with_shadow_valuation(true)` MUST strictly strip all
        // outbound wire requests and armed branches while certifying the real opportunity.
        let outputs = shadow_engine
            .decide(fold.folded_mut(), [7u8; 32], &sem, &[], issued)
            .expect("shadow decide");
        assert_eq!(outputs.len(), 1);
        assert_eq!(outputs[0].record["shadow_valuation"], json!(true));
        assert!(
            outputs[0].record["shadow_active_orders"]
                .as_u64()
                .is_some_and(|n| n >= 1),
            "shadow valuation must still certify and record the real opportunity: {}",
            outputs[0].record
        );
        assert!(
            outputs[0].active_requests.is_empty(),
            "shadow valuation must NEVER emit outbound active_requests"
        );
        assert!(
            outputs[0].conditional_branches.is_empty(),
            "shadow valuation must NEVER emit outbound conditional_branches"
        );
        // Verify read-only attested balance without `WordStated`: default engine returns 0 pools,
        // while `freeze_with_shadow(..., true)` admits the real attested balance.
        let usd = Asset::of(Name::of(b"asset", b"USD"));
        let cap_body = b"shadow production clearing doc".to_vec();
        let cap_sha: [u8; 32] = Sha256::digest(&cap_body).into();
        let cap_src = NameSource::of(Name::of(b"source", b"shadow_cap_doc"));
        let cap_ver = SourceVersion {
            source: cap_src.clone(),
            digest: Digest::from_bytes(&cap_sha).expect("sha"),
        };
        let cap_cite = TermCitation {
            version: cap_ver.clone(),
            file: "shadow_cap_doc".to_owned(),
            from: "shadow".to_owned(),
            through: "doc".to_owned(),
            cells: None,
        };
        let no_word_events = vec![
            Event::SourceServed {
                source: cap_src,
                digest: cap_ver.digest,
                version_tag: None,
                published_at: None,
                effective_at: None,
                supersedes: None,
                content_type: Some("text/plain".to_owned()),
                body: Some(cap_body.clone()),
                body_len: Some(u64::try_from(cap_body.len()).expect("len")),
                body_stored: false,
            },
            Event::VenueTermDeclared(VenueTermRecord {
                origin: "pub".to_owned(),
                id: "pub.capital".to_owned(),
                why: "test".to_owned(),
                effective_from: Some(utc_from_wall_ns(0)),
                effective_until: None,
                scope: TermScope::default(),
                rule: VenueTermRule::CapitalEnvironment(CapitalEnvironmentSpec {
                    domain: "pub".to_owned(),
                    hosts: BTreeMap::from([("api.pub.test".to_owned(), "production".to_owned())]),
                    statement_entity: None,
                    account_routes: Vec::new(),
                }),
                provenance: vec![cap_cite],
            }),
            Event::AccountTerms {
                replace_scope: true,
                origin: "pub".to_owned(),
                account: "acct".to_owned(),
                scope: Agreement::of(Name::of(b"capital_environment", b"acct")),
                params: vec![
                    Param {
                        quantity: Quantity::of(Name::of(
                            b"capital_environment",
                            b"authenticated_host",
                        )),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Name::of(b"host", b"api.pub.test")),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Name::of(
                            b"capital_environment",
                            b"capital_environment",
                        )),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Name::of(b"env", b"production")),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Name::of(
                            b"capital_environment",
                            b"clearing_identity",
                        )),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Name::of(b"domain", b"pub")),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Name::of(b"capital_environment", b"term_source")),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Name::of(b"sha256", hex(&cap_sha).as_bytes())),
                        },
                    },
                ],
            },
            Event::BalanceAttested {
                origin: "pub".to_owned(),
                account: "acct".to_owned(),
                asset: usd,
                total_cash: Some(Q::from_u64(155)),
                available: Some(Q::from_u64(155)),
                hold: Some(Q::zero()),
                net_liquidation: Some(Q::from_u64(155)),
                as_of: None,
                includes: None,
                params: Vec::new(),
            },
        ];
        for (idx, ev) in no_word_events.into_iter().enumerate() {
            let cut = u64::try_from(idx).expect("idx");
            shadow_fold.folded_mut().apply(
                cut,
                view::Stamp {
                    wall_ns: base_wall + cut,
                    monotonic_ns: base_mono + cut,
                },
                &ev,
            );
        }
        assert!(shadow_fold.view().word().is_none());
        let mut bi = BankrollIndex::default();
        let mut compiler = Compiler::default();
        let clocks = view::market::MarketClocks::at(
            &shadow_fold.folded().market,
            shadow_fold.view().cut_u64(),
        );
        let stamp = view::Stamp {
            wall_ns: base_wall + 100,
            monotonic_ns: base_mono + 100,
        };
        let strict = bi
            .freeze_with_shadow(
                shadow_fold.folded(),
                &mut compiler,
                (b"asset".to_vec(), b"USD".to_vec()),
                stamp,
                &clocks,
                false,
            )
            .expect("strict freeze");
        assert!(
            strict.pools.is_empty(),
            "strict mode without WordStated MUST refuse un-custodied pools"
        );
        let shadow = bi
            .freeze_with_shadow(
                shadow_fold.folded(),
                &mut compiler,
                (b"asset".to_vec(), b"USD".to_vec()),
                stamp,
                &clocks,
                true,
            )
            .expect("shadow freeze");
        assert_eq!(shadow.pools.len(), 1);
        assert!(shadow.pools[0].available_cash == Q::from_u64(155));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
