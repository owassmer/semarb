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
use reading::outcome::Compiler;
use reading::semantic::{
    egraph::LoweredJointRelation,
    live::DecisionCensus,
    publication::Delta,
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
    fills::{FillIndex, Fills},
    forecast::reader::Bound,
    joint::{
        self, Column, ComponentQuery, Decision, Joint, LawBook, PricingCut, SearchBudget, Source,
        Tier,
    },
    menu::{ActKind, Menu, MenuState, Projector, Scoped},
    observation::{q_f64, ConditionalLaw, Fixings, Forecast, Head as ObservationHead},
    reward::{RewardIndex, Rewards},
    sleeve::{AttributedOrder, ForecastAttribution, Sleeve, SleeveLedger, SleeveOrderRecord},
    world::{BankrollIndex, BankrollState, HeldClaim, WorkingOrder},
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

/// In-process System One publication snapshot at the exact same cut as `Folded` (`withheld == 0`).
#[derive(Clone, Default)]
pub struct SemanticSnapshot {
    pub cut: u64,
    pub lowered: Arc<LoweredJointRelation>,
    pub delta: Arc<Delta>,
    pub census: DecisionCensus,
}

/// One certified island decision produced by [`Engine::decide`], ready for durable tape recording
/// (`Record::EconomicDecision`) and direct in-process routing to `capture::orders`.
pub struct DecisionOutput {
    pub cut: u64,
    pub scope_key: String,
    pub menu_digest: [u8; 32],
    pub record: Value,
    pub requests: Vec<OrderRequest>,
    pub equity: AccountEquity,
    pub at_ns: Q,
}

#[derive(Clone, PartialEq, Eq)]
struct OriginBankrollSnapshot {
    pools: Vec<(String, Key, Q, Q, Q)>,
    holdings: Vec<HeldClaim>,
    working: Vec<WorkingOrder>,
}

#[derive(Default)]
struct IslandTracker {
    seen_islands: BTreeMap<String, BTreeSet<String>>,
    bankroll_by_origin: BTreeMap<String, OriginBankrollSnapshot>,
    zstar_by_origin: BTreeMap<String, Vec<Arc<Bound>>>,
}

impl IslandTracker {
    fn reset(&mut self) {
        self.seen_islands.clear();
        self.bankroll_by_origin.clear();
        self.zstar_by_origin.clear();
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
                .push(held.clone());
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
            next.entry(bound.order.origin.clone())
                .or_default()
                .push(Arc::clone(bound));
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
}

impl Engine {
    /// Construct a fresh in-process decision engine bound to `blobs`.
    pub fn new(blobs: BlobStore) -> Result<Self, String> {
        Ok(Self {
            blobs,
            obs: ObservationHead::new(&source_risk(1)),
            panel: Markout::new(vec![1], Routes::default())?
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
        })
    }

    /// Configure an optional per-island solver wall-clock budget (`None` for deterministic replay).
    pub fn with_search_budget(mut self, budget: Option<Duration>) -> Self {
        self.search_budget = budget;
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
                        .print(&origin, scoped_key(listing.id()), side, &price, &qty);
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

    /// Price and certify every dirty independent island at the current `folded` cut directly in
    /// process, returning one [`DecisionOutput`] per dirty (or newly retired) island.
    pub fn decide(
        &mut self,
        folded: &mut Folded,
        chain: [u8; 32],
        semantics: &SemanticSnapshot,
        zstar: &[Arc<Bound>],
        issued: Stamp,
    ) -> Result<Vec<DecisionOutput>, String> {
        let cut = folded.view.cut_u64();
        let changed = folded.market.take_changed_slots();
        self.bankroll.observe(&changed);
        let clocks = self.clocks.freeze(&mut folded.market, cut, &changed);
        self.projector.observe(&changed, &clocks);

        let bankroll = Arc::new(self.bankroll.freeze(
            folded,
            &mut self.compiler,
            self.numeraire.clone(),
            issued,
            &clocks,
        )?);
        if bankroll.pools.is_empty() {
            return Ok(Vec::new());
        }
        let Ok(total_liquid) = bankroll.total_liquid_numeraire() else {
            return Ok(Vec::new());
        };
        let cash = total_liquid.to_q();
        let snapshot = self
            .projector
            .advance(folded, Arc::clone(&bankroll), Arc::clone(&clocks), issued)?;

        let now = view::terms::utc_from_wall_ns(issued.wall_ns);
        let at_ns = now.ticks_ns().to_q();
        let equity = account_equity(&folded.view, &bankroll);
        let rate = self.ledger.rate(&equity, &at_ns)?;
        let rates: BTreeMap<view::state::AccountKey, Q> = BTreeMap::new();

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
        // `ObservationHead::laws_incremental` already keys its semantic cache on `delta.revision`.
        let semantic_advanced = semantics.delta.revision != self.last_semantic_revision;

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
            &semantics.delta,
        )?;
        for (reason, n) in obs_refused {
            *scoped.refusals.entry(reason).or_default() += n;
        }
        let observation_digest = self.obs.digest();

        let system = self.system_laws.at(&semantics.lowered, &mut kinds)?;
        let credal = system.credal;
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
        let mut dirty_origins: BTreeSet<String> = BTreeSet::new();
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
            for key in &semantics.delta.changed_claims {
                let ck = (key.registry.as_bytes().to_vec(), key.code.as_bytes().to_vec());
                if let Some(origins) = claim_origins.get(&ck) {
                    dirty_origins.extend(origins.iter().cloned());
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
        let combination_outputs = dependents(credal.laws.iter());

        let mut next_seen: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut active_origins: BTreeSet<String> = BTreeSet::new();
        let mut outputs: Vec<DecisionOutput> = Vec::new();

        for island in islands {
            let is_new = !self.island_tracker.seen_islands.contains_key(&island.scope_key);
            let is_dirty = is_new || island.origins.iter().any(|o| dirty_origins.contains(o));
            active_origins.extend(island.origins.iter().cloned());
            next_seen.insert(island.scope_key.clone(), island.origins.clone());
            if !is_dirty {
                continue;
            }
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

            let valid = OrderRef::validity(active_zstar.iter().map(|b| (&b.order, b.until)));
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
                Goal::CloseGap,
                &self.sleeves,
                Some(&sleeve_of),
                SearchBudget {
                    duration: self.search_budget,
                    interrupt: None,
                    replay_after: None,
                    replay_refined: false,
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
                let deadline = self
                    .search_budget
                    .map(|d| std::time::Instant::now() + d);
                priced.decision = joint::decide_remaining(
                    &mut priced.joint,
                    &BTreeMap::new(),
                    &self.sleeves,
                    &col_sleeves,
                    &|col| is_unavailable(col, None),
                    deadline,
                )?;
                priced.searches += 1;
            }

            let (mut requests, mut sleeve_orders) = build_order_requests(
                &folded.view,
                semantics,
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
            let active_len = requests.len();
            let chosen_acts = decision_acts(&priced.joint, &priced.decision, &island.scoped);

            // Evaluate trigger-conditioned `ConditionalLaw` branches belonging strictly to this
            // island using exact connected-component replacement (`PricingCut::price_component_reporting`).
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
                    duration: self.search_budget,
                    interrupt: None,
                    replay_after: None,
                    replay_refined: false,
                };
                let mut branch_priced = match pricing_cut.price_component_reporting(
                    ComponentQuery {
                        affected: &affected,
                        credal: &branch_laws,
                        base: &rates,
                        goal: Goal::Publish,
                        sleeves: &self.sleeves,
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
                        &self.sleeves,
                        Some(&sleeve_of),
                        SearchBudget {
                            duration: self.search_budget,
                            interrupt: None,
                            replay_after: None,
                            replay_refined: false,
                        },
                    )?,
                };
                if branch_priced.decision.tier.is_none() {
                    continue;
                }
                if !armed_units.is_empty() && branch_priced.joint.shares_exposure(&priced.joint) {
                    let col_sleeves = branch_priced.joint.classifications();
                    let deadline = self
                        .search_budget
                        .map(|d| std::time::Instant::now() + d);
                    branch_priced.decision = joint::decide_remaining(
                        &mut branch_priced.joint,
                        &armed_units,
                        &self.sleeves,
                        &col_sleeves,
                        &unavail,
                        deadline,
                    )?;
                }
                if branch_priced.decision.tier.is_none()
                    || branch_priced.decision.changed.is_empty()
                {
                    continue;
                }
                let (b_reqs, b_sleeves) = build_order_requests(
                    &folded.view,
                    semantics,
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
                if b_reqs.is_empty() {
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
                if branch_priced.joint.shares_exposure(&priced.joint) {
                    for &c in &branch_priced.decision.changed {
                        let added = branch_priced.decision.units[c]
                            .sub(&branch_priced.joint.hold[c]);
                        if added.is_positive() {
                            let entry = armed_units.entry(c).or_insert_with(Q::zero);
                            *entry = entry.add(&added);
                        }
                    }
                }
                requests.extend(b_reqs);
                sleeve_orders.extend(b_sleeves);
            }

            let mut rec = decision_record(
                &priced.joint,
                &priced.decision,
                island.scoped.menus.len(),
                chosen_acts,
                island_menu,
                chain,
                cut,
                &cash,
                &at_ns,
                &rate,
                &requests,
            );
            rec["economics"] = decision_economics(
                &priced.joint,
                &priced.decision,
                &island.bankroll,
                &requests[..active_len],
                &incentives,
                &by_engine,
            )?;
            if !branches_json.is_empty() {
                rec["branches"] = Value::Array(branches_json);
                if let Some(arr) = rec["acts"].as_array_mut() {
                    arr.extend(branch_acts);
                }
            }
            if !sleeve_orders.is_empty() {
                let attribution = forecast_orders(
                    sleeve_orders,
                    &requests,
                    active_len,
                    &rec,
                    observation_digest,
                    issued,
                )?;
                rec["order_attribution"] = json!(attribution);
            }
            rec["scope_origins"] = json!(island.origins);
            rec["system_one"] = system_one.clone();
            rec["observation"] = json!({
                "series": self.obs.paths.len(),
                "laws": obs_law_count,
                "by_engine": by_engine,
            });
            rec["fill_laws"] = json!({
                "kinds_counted": self.fills.kinds().len(),
                "unmeasured_orders": self.fills.unmeasured,
                "laws": fill_law_count,
            });
            rec["rewards"] = json!({
                "programs": self.rewards.programs(),
                "kinds_counted": self.rewards.kinds().len(),
                "laws": reward_law_count,
            });
            rec["zstar"] = json!({"laws": zstar_law_count});
            rec["sleeves"] = json!({
                "open_lots": self.sleeves.open_lots.values().map(VecDeque::len).sum::<usize>(),
                "pending_orders": self.sleeves.pending_orders.len(),
            });

            outputs.push(DecisionOutput {
                cut,
                scope_key: island.scope_key,
                menu_digest: island_menu,
                record: rec,
                requests,
                equity: equity.clone(),
                at_ns: at_ns.clone(),
            });
        }

        // Retired islands whose origins disappeared emit a scoped Hold so downstream revokes cleanly.
        let retired: Vec<(String, BTreeSet<String>)> = self
            .island_tracker
            .seen_islands
            .iter()
            .filter(|(_, old_origins)| old_origins.iter().all(|o| !active_origins.contains(o)))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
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
            outputs.push(DecisionOutput {
                cut,
                scope_key: old_scope,
                menu_digest: hold_menu,
                record: rec,
                requests: Vec::new(),
                equity: equity.clone(),
                at_ns: at_ns.clone(),
            });
        }
        self.island_tracker.seen_islands = next_seen;
        self.last_semantic_revision = semantics.delta.revision;
        self.ledger.note(&equity, &at_ns);
        Ok(outputs)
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

/// Build a canonical [`SemanticGuard`] directly from ONE [`View`] + [`SemanticSnapshot`] for a
/// selected order column (`O(|selected legs|)`, zero 200k-entry `SemanticLedgerSnap` shadow copy).
fn build_column_semantic_guard(
    view: &View,
    semantics: &SemanticSnapshot,
    legs: &[crate::outcome::Leg],
    wall_ns: u64,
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
        let ag = Agreement::of(Name::of(&leg.listing.0, &leg.listing.1));
        open_listings.push(leg.listing.clone());
        selected_claims.insert(reading::semantic::egraph::ClaimKey {
            registry: String::from_utf8_lossy(&leg.listing.0).into_owned(),
            code: String::from_utf8_lossy(&leg.listing.1).into_owned(),
        });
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
            if let Ok(code) = std::str::from_utf8(resolved.agreement.id().code()) {
                let mut ctx: Option<BTreeMap<String, String>> = None;
                for term in view.structural_venue_terms_for(&leg.origin) {
                    if term.scope.role.is_some() {
                        continue;
                    }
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
        for row in semantics.delta.readings(&leg.listing) {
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
    }

    let mut sem_gens: Vec<(u64, u64)> =
        reading::semantic::depends::semgen_for_claims(&semantics.lowered, Some(&selected_claims))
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
    view: &View,
    semantics: &SemanticSnapshot,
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
        let semantic =
            build_column_semantic_guard(view, semantics, &joint.columns[column].unit, issued.wall_ns);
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
    requests: &[OrderRequest],
    active: usize,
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
    let (current, mut pending) = requests
        .split_at_checked(active)
        .ok_or("active order count")?;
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
    if active > 0 {
        bind(None, current, record)?;
    }
    for (index, branch) in record["branches"]
        .as_array()
        .into_iter()
        .flatten()
        .enumerate()
    {
        let Some(ids) = branch["orders"].as_array() else {
            continue;
        };
        let (orders, rest) = pending
            .split_at_checked(ids.len())
            .ok_or("branch order count")?;
        if !orders
            .iter()
            .zip(ids)
            .all(|(order, id)| id.as_str() == Some(&order.client_order_id))
        {
            return Err("orders differ from selected branch".into());
        }
        bind(Some(index), orders, branch)?;
        pending = rest;
    }
    if !pending.is_empty() {
        return Err("missing selected branch comparison".into());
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
    scopes_len: usize,
    columns: Vec<Value>,
    menu: [u8; 32],
    chain: [u8; 32],
    cut: u64,
    cash: &Q,
    at_ns: &Q,
    rate: &Option<Q>,
    requests: &[OrderRequest],
) -> Value {
    let tier = match decision.tier {
        None => Value::Null,
        Some(Tier::CertifiedSurplus) => json!("certified_surplus"),
        Some(Tier::CredalGrowth) => json!("credal_growth"),
    };
    let refusals: BTreeMap<&String, &u64> = decision.refusals.iter().collect();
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
        "orders": requests.iter().map(|r| r.client_order_id.clone()).collect::<Vec<_>>(),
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
    use exact::name::{Asset, Source as NameSource};
    use exact::schema::{BookExtent, BookLevel, Param, ParamValue};
    use reading::semantic::{
        egraph::{Allowed, ClaimKey, JointFactor, NormativeOutcome},
        publication::Publication,
    };
    use tape::record::{Direction, Seq};
    use view::{
        terms::{
            utc_from_wall_ns, CashHistorySpec, ContractSpecRule, FeeFormulaSpec, OrderFeeFoldSpec,
            TermScope, VenueTermRecord, VenueTermRule,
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
        let src = NameSource::of(Name::of(b"source", b"pub"));
        let q = |n: u64, d: u64| {
            Q::from_u64_ratio(
                Sign::Pos,
                n,
                exact::num::PosMag::from_u64(d).expect("nonzero"),
            )
        };
        let events = vec![
            Event::WordStated {
                acting: vec!["pub".to_owned()],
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
                provenance: Vec::new(),
            }),
            Event::VenueTermDeclared(VenueTermRecord {
                origin: "pub".to_owned(),
                id: "pub.fee".to_owned(),
                why: "test".to_owned(),
                effective_from: Some(utc_from_wall_ns(0)),
                effective_until: None,
                scope: TermScope::default(),
                rule: VenueTermRule::FeeFormula(FeeFormulaSpec::Zero),
                provenance: Vec::new(),
            }),
            Event::VenueTermDeclared(VenueTermRecord {
                origin: "pub".to_owned(),
                id: "pub.fold".to_owned(),
                why: "test".to_owned(),
                effective_from: Some(utc_from_wall_ns(0)),
                effective_until: None,
                scope: TermScope::default(),
                rule: VenueTermRule::OrderFeeFold(OrderFeeFoldSpec::PerFill),
                provenance: Vec::new(),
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
                provenance: Vec::new(),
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
                provenance: Vec::new(),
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
                provenance: Vec::new(),
            }),
            Event::VenueTermDeclared(VenueTermRecord {
                origin: "pub".to_owned(),
                id: "pub.history".to_owned(),
                why: "test".to_owned(),
                effective_from: Some(utc_from_wall_ns(0)),
                effective_until: None,
                scope: TermScope::default(),
                rule: VenueTermRule::CashHistoryStreams(CashHistorySpec {
                    balance_stream: "rest/balance".to_owned(),
                    history_streams: Vec::new(),
                    position_inventory_stream: None,
                    unfiltered_paths: BTreeMap::new(),
                }),
                provenance: Vec::new(),
            }),
            Event::BalanceAttested {
                origin: "pub".to_owned(),
                account: "acct".to_owned(),
                asset: usd.clone(),
                total_cash: Some(Q::from_u64(100)),
                available: Some(Q::from_u64(100)),
                hold: Some(Q::zero()),
                net_liquidation: Some(Q::from_u64(100)),
                as_of: Some(utc_from_wall_ns(t0)),
                includes: None,
                params: Vec::new(),
            },
            Event::ListingDeclared {
                listing: a.clone(),
                constituting_source: src.clone(),
                params: vec![Param {
                    quantity: exact::name::Quantity::of(Name::of(b"pub", b"close_time")),
                    value: ParamValue::Instant {
                        value: utc_from_wall_ns(close_ns),
                    },
                }],
                legs: Vec::new(),
            },
            Event::ListingDeclared {
                listing: b.clone(),
                constituting_source: src,
                params: vec![Param {
                    quantity: exact::name::Quantity::of(Name::of(b"pub", b"close_time")),
                    value: ParamValue::Instant {
                        value: utc_from_wall_ns(close_ns),
                    },
                }],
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
            let ts = t0 + seq * 1_000;
            let st = test_stamp(ts);
            fold.folded_mut().apply(seq, st, &ev);
            let env = Envelope {
                seq: Seq(seq),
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
                cut: seq,
                stamp: st,
                events: vec![ev],
                transition: view::Transition {
                    cut: seq,
                    stamp: st,
                    ops: Vec::new(),
                },
                decode_error: None,
                requests: Vec::new(),
                routes: Vec::new(),
                trade: None,
                latency: Vec::new(),
            };
            engine
                .observe_step(&env, fold.folded(), &step)
                .expect("observe_step");
            seq += 1;
        }

        let ck_a = ClaimKey {
            registry: "pub market".to_owned(),
            code: "ARB-A".to_owned(),
        };
        let ck_b = ClaimKey {
            registry: "pub market".to_owned(),
            code: "ARB-B".to_owned(),
        };
        let mut lowered = LoweredJointRelation::default();
        lowered.factors.push(JointFactor {
            declared_by: None,
            claims: vec![ck_a.clone(), ck_b.clone()],
            observation: None,
            allowed: Allowed::Rows(vec![
                vec![NormativeOutcome::Cash(Q::one()), NormativeOutcome::Cash(Q::zero())],
                vec![NormativeOutcome::Cash(Q::zero()), NormativeOutcome::Cash(Q::one())],
            ]),
            authorities: Vec::new(),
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
        let (dir1, mut fold1, mut engine1, sem1, t0) = setup_arb_world();
        let (dir2, mut fold2, mut engine2, sem2, _) = setup_arb_world();
        let issued = test_stamp(t0 + 100_000);
        let run1 = engine1
            .decide(fold1.folded_mut(), [7u8; 32], &sem1, &[], issued)
            .expect("decide 1");
        let run2 = engine2
            .decide(fold2.folded_mut(), [7u8; 32], &sem2, &[], issued)
            .expect("decide 2");

        assert_eq!(run1.len(), 1);
        assert_eq!(run2.len(), 1);
        let out1 = &run1[0];
        let out2 = &run2[0];
        assert_eq!(out1.scope_key, "pub");
        assert_eq!(out1.menu_digest, out2.menu_digest);
        assert_eq!(out1.record, out2.record, "live and replay must be bit-identical");
        assert_eq!(out1.record["system_one"]["withheld"], json!(0));
        assert_eq!(out1.record["tier"], json!("certified_surplus"));
        assert!(out1.record["order_attribution"].as_array().is_some_and(|a| a.len() == 2));
        assert_eq!(out1.requests.len(), 2, "must emit both certified arb legs");
        for req in &out1.requests {
            assert_eq!(req.deadline_monotonic_ns, 0, "no hardcoded 30s timeout proxy");
            let sem = req.semantic.as_ref().expect("direct SemanticGuard built from ONE View");
            assert!(!sem.declarations.is_empty());
            assert!(sem.valid_until_ns.is_some());
        }

        // Gating check (#4932): repeating decide at the SAME semantics.delta.revision with no new
        // book changes MUST emit 0 redundant island solves even though sem1.delta.changed_claims
        // is non-empty!
        let repeat = engine1
            .decide(fold1.folded_mut(), [7u8; 32], &sem1, &[], test_stamp(t0 + 200_000))
            .expect("repeat decide");
        assert!(repeat.is_empty(), "unchanged semantic revision must not re-dirty island");

        let _ = std::fs::remove_dir_all(&dir1);
        let _ = std::fs::remove_dir_all(&dir2);
    }

    #[test]
    fn engine_require_inputs_refuses_future_dated_books() {
        let (dir, mut fold, mut engine, sem, t0) = setup_arb_world();
        // Book snapshots landed at t0 + 11_000 and t0 + 12_000; issuing at t0 + 5_000 is earlier
        // than the observed books, so `require_inputs` MUST refuse both legs fail-closed.
        let out = engine
            .decide(fold.folded_mut(), [7u8; 32], &sem, &[], test_stamp(t0 + 5_000))
            .expect("decide future book");
        assert_eq!(out.len(), 1);
        assert!(out[0].requests.is_empty(), "future-dated books must emit zero orders");
        assert!(out[0].record["refusals"]["order cites future evidence"].as_u64().is_some_and(|n| n > 0));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
