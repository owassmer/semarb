//! Universal world domain (`Γ`) and full multi-pool / multi-numeraire bankroll state.
//!
//! Which joint resolutions claims admit is System One's to state
//! (`reading::semantic::live::SystemOne::lowered`): its certified factors over claims, each the
//! rows the declarations and compiled programs allow (claims on one certified observation, an
//! event's exclusivity, a combination as a program of its legs). The desk couples claims by
//! nothing else.
//!
//! Every admissible world point specifies:
//! 1. The governing [`Resolution`] of every claim in the scope: each certified factor's rows,
//!    joined on the claims they share; a review or an undefined outcome open to every award the
//!    claim's terms allow; every claim's void with its consideration returned; and a claim no
//!    factor determines resolving by its own terms;
//! 2. Multi-asset numeraire marks for non-numeraire pools and spot deliveries;
//! 3. Infinite tail-ray solvency verification via `#![no_std]`
//!    `exact::payout::measured::joint_basis` + `exact::certificate::check_multi_basis_payoff_infimum`
//!    so unbounded naked exposures are refuted over `Γ` while hedged verticals
//!    and spreads whose tail slopes cancel are admitted cleanly.
use super::{Holding, Resolution};
use crate::markout::{cash::Venue, Fold};
use exact::{
    certificate::{check_multi_basis_payoff_infimum, UnderlyingDomain, Verdict},
    cumulative::Cumulative,
    funding::Funded,
    name::Agreement,
    num::{Cmp, PosQ, Q},
    payout::measured::{joint_basis, Measured},
    policy_certificate::{PolicyPool, PolicyState},
    schema::Side,
};
use reading::outcome::{Compiler, Law, Settlement};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};
use reading::formula::{Bindings, Graph};
use view::{scoped_key, AccountLedger, Folded, Key};

/// Positive MECE classification of which governing clause generated a claim's
/// resolution at a world point.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum RuleBasisTag {
    Nominal,
    FallbackDelayed { business_days: u32 },
    ReviewLower,
    ReviewUpper,
    VoidRefund,
}

#[derive(Clone, PartialEq, Eq)]
struct OrderedAssignment(Vec<Option<(Resolution, RuleBasisTag)>>);

impl PartialOrd for Resolution {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Resolution {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match (self, other) {
            (Resolution::Pending, Resolution::Pending)
            | (Resolution::VoidRefund, Resolution::VoidRefund) => std::cmp::Ordering::Equal,
            (Resolution::Pending, Resolution::Determined(_) | Resolution::VoidRefund) => {
                std::cmp::Ordering::Less
            }
            (Resolution::Determined(_), Resolution::Pending) => std::cmp::Ordering::Greater,
            (Resolution::Determined(x), Resolution::Determined(y)) => match x.compare(y) {
                Cmp::Less => std::cmp::Ordering::Less,
                Cmp::Equal => std::cmp::Ordering::Equal,
                Cmp::Greater => std::cmp::Ordering::Greater,
            },
            (Resolution::Determined(_), Resolution::VoidRefund) => std::cmp::Ordering::Less,
            (Resolution::VoidRefund, Resolution::Pending | Resolution::Determined(_)) => {
                std::cmp::Ordering::Greater
            }
        }
    }
}

impl Ord for OrderedAssignment {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.len().cmp(&other.0.len()).then_with(|| {
            for (a, b) in self.0.iter().zip(&other.0) {
                let ord = match (a, b) {
                    (None, None) => std::cmp::Ordering::Equal,
                    (None, Some(_)) => std::cmp::Ordering::Less,
                    (Some(_), None) => std::cmp::Ordering::Greater,
                    (Some((ra, ta)), Some((rb, tb))) => {
                        ra.cmp(rb).then_with(|| ta.cmp(tb))
                    }
                };
                if ord != std::cmp::Ordering::Equal {
                    return ord;
                }
            }
            std::cmp::Ordering::Equal
        })
    }
}

impl PartialOrd for OrderedAssignment {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

pub mod mdd;
pub use mdd::WorldMdd;

type Outcome = (Resolution, RuleBasisTag);

/// Distinct awards and exceptional bases are interned only within a
/// factor. Row order still follows first occurrence, including the order
/// of partial outages. No hash or symbol escapes into replay evidence.
struct Factor {
    columns: Vec<usize>,
    outcomes: Vec<Outcome>,
    rows: Vec<Arc<[usize]>>,
}

#[derive(Default)]
struct OutcomeClosure {
    ids: BTreeMap<Outcome, usize>,
    outcomes: Vec<Outcome>,
    seen: std::collections::HashSet<Arc<[usize]>>,
    rows: Vec<Arc<[usize]>>,
    visited: usize,
}

impl OutcomeClosure {
    fn symbol(&mut self, value: Outcome) -> usize {
        *self.ids.entry(value.clone()).or_insert_with(|| {
            self.outcomes.push(value);
            self.outcomes.len() - 1
        })
    }

    fn push(&mut self, row: Vec<usize>) {
        self.visited += 1;
        let row: Arc<[usize]> = row.into();
        if self.seen.insert(row.clone()) {
            self.rows.push(row);
        }
    }

    /// Add linear void-basis rows (`O(|seeds| + N * |distinct_outcomes|)`): for each voidable
    /// column, flip `VoidRefund` on the first seed row exhibiting each distinct non-void outcome
    /// (at most 2 rows per binary claim instead of `|seeds| * N`, eliminating `304 * 729 = 221,918`
    /// `10.4 GB`/scope `Vec<WorldPoint>` blowups), plus the simultaneous all-void variant of every
    /// seed row. Exact full `2^N` closure lives symbolically in `WorldGrid::mdd` (`WorldMdd`).
    fn add_void_basis(&mut self, voidable_cols: &[usize]) {
        if voidable_cols.is_empty() || self.rows.is_empty() {
            return;
        }
        let refund = self.symbol((Resolution::VoidRefund, RuleBasisTag::VoidRefund));
        let seed_count = self.rows.len();
        for &col in voidable_cols {
            let mut flipped_syms: BTreeSet<usize> = BTreeSet::new();
            for prior in 0..seed_count {
                let sym = self.rows[prior][col];
                if sym == refund || !flipped_syms.insert(sym) {
                    continue;
                }
                let mut row = self.rows[prior].to_vec();
                row[col] = refund;
                self.push(row);
            }
        }
        if voidable_cols.len() > 1 {
            for prior in 0..seed_count {
                let mut row = self.rows[prior].to_vec();
                let mut changed = false;
                for &col in voidable_cols {
                    if row[col] != refund {
                        row[col] = refund;
                        changed = true;
                    }
                }
                if changed {
                    self.push(row);
                }
            }
        }
    }
}

/// One of System One's certified factors over a scope's claims, by their index in the scope.
#[derive(Clone, PartialEq, Eq)]
pub enum ScopeFactor {
    /// The joint resolutions the claims admit: one completion per claim, in `claims` order.
    /// `None` is a review or an undefined outcome, open to every award the claim's terms allow.
    /// `observation` is whether the claims pay on one certified observation.
    Rows {
        claims: Vec<usize>,
        rows: Vec<Vec<Option<Resolution>>>,
        observation: bool,
    },
    /// The last claim's award as a program of the others' (`leg{i}`, the award of the claim at
    /// position `i`): a combination over its legs.
    Function { claims: Vec<usize>, program: Graph },
}

/// One claim registered in a coupled world scope.
#[derive(Clone)]
pub struct ClaimEntry {
    pub origin: String,
    pub listing: Key,
    pub venue: Arc<Venue>,
    pub settlement: Arc<Settlement>,
    /// Whether the claim can be voided with its consideration returned. Its compiled terms
    /// state no void basis either way, and no declaration excludes one, so every claim's worlds
    /// include its void: `Γ` holds every world the declarations do not rule out.
    pub admits_void_refund: bool,
    /// The latest instant its listing declares its award can be determined at (its latest
    /// expiration, or else its trading close), from which its release is counted; `None` where
    /// it declares neither.
    pub close: Option<exact::instant::UtcInstant>,
}

/// Valuation of a non-numeraire asset in the common numeraire at a world point.
#[derive(Clone, PartialEq, Eq)]
pub struct AssetMark {
    pub asset: Key,
    pub rate_in_numeraire: Q,
}

/// One complete world point `ω ∈ Γ`.
#[derive(Clone, PartialEq, Eq)]
pub struct WorldPoint {
    /// Per claim in [`WorldDomain::claims`].
    pub resolutions: Vec<Resolution>,
    /// Per claim in [`WorldDomain::claims`].
    pub basis_tags: Vec<RuleBasisTag>,
    /// Per non-numeraire asset in [`WorldDomain::assets`].
    pub asset_marks: Arc<[AssetMark]>,
}

/// Coupled admissible world set `Γ` for a decision scope.
#[derive(Clone)]
pub struct WorldDomain {
    pub claims: Vec<ClaimEntry>,
    grid: Arc<WorldGrid>,
    basket: Arc<BasketOwner>,
}

impl std::ops::Deref for WorldDomain {
    type Target = WorldGrid;

    fn deref(&self) -> &Self::Target {
        &self.grid
    }
}

type Roster = Vec<(String, Key, String, bool, bool)>;
// A repriced first book can retire its compiled menu immediately
// before the same scope is rebuilt. Keep its proof available through
// that handoff, independently of external readers of the old menu.
struct BasketOwner {
    grid: std::sync::Weak<WorldGrid>,
    current: std::sync::Mutex<Option<Arc<RosterBasis>>>,
}

impl Drop for BasketOwner {
    fn drop(&mut self) {
        let Some(basis) = self.current.get_mut().expect("scope basket").take() else { return };
        if let Some(grid) = self.grid.upgrade() {
            grid.retired.get_or_init(Default::default).lock().expect("retired baskets").push(basis);
        }
    }
}

pub(super) struct RosterBasis {
    grid: std::sync::Weak<WorldGrid>,
    roster: Roster,
    pub(super) basis: proposer::bracket::BracketBasis,
    pub(super) cover: super::menu::cover::Memo,
}

impl Drop for RosterBasis {
    fn drop(&mut self) {
        let Some(grid) = self.grid.upgrade() else { return };
        let mut slots = grid.baskets.lock().expect("basket index");
        if slots.get(&self.roster).is_some_and(|slot| slot.strong_count() == 0) {
            slots.remove(&self.roster);
        }
    }
}

/// Immutable settlement coordinates. All claim metadata is rebound at each cut.
pub struct WorldGrid {
    // Grids for independent identical claim shapes can share settlement
    // coordinates. Keep each roster's retained LP separate.
    baskets: std::sync::Mutex<BTreeMap<Roster, std::sync::Weak<RosterBasis>>>,
    retired: std::sync::OnceLock<std::sync::Mutex<Vec<Arc<RosterBasis>>>>,
    pub assets: Vec<Key>,
    pub worlds: Vec<WorldPoint>,
    /// Exact Reduced Ordered Multi-Valued Decision Diagram (`CONSTITUTION.md` §4.2, §10)
    /// over all `claims` including complete independent per-claim `VoidRefund` closures.
    /// Holds `11.53M+` admissible worlds of a 20-claim voidable event in `O(N)` DAG nodes.
    pub mdd: WorldMdd,
    /// True when `worlds` carries the compact `O(|seeds| + |distinct_outcomes|*N)` void basis
    /// rather than full `2^N` enumeration, so `mdd` holds symbolic partial-void worlds beyond
    /// `worlds` that production solvency verifies via `WorldMdd::minimize_linear_sparse`.
    pub compact_void_basis: bool,
    /// Per claim: the certified observation it pays on with others, as the index of the factor
    /// stating it, so a portfolio's measured tails are checked together where they share one.
    pub observed_with: Vec<Option<usize>>,
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct GridKey {
    branches: Vec<OrderedAssignment>,
    marks: Vec<(Key, [super::credal::OrderedQ; 2])>,
    // Distinguish unrelated factor programs with the same marginal supports.
    // Equality of the programs themselves is checked on every hit.
    coupled: Vec<(String, Key)>,
}

struct CachedGrid {
    factors: Vec<ScopeFactor>,
    grid: Arc<WorldGrid>,
}

#[derive(Default)]
pub struct WorldCache {
    grids: std::sync::RwLock<BTreeMap<GridKey, CachedGrid>>,
}

impl WorldCache {
    pub(super) fn compile(
        &self,
        claims: Vec<ClaimEntry>,
        factors: &[ScopeFactor],
        bounds: &[(Key, [Q; 2])],
    ) -> Result<WorldDomain, String> {
        use super::credal::OrderedQ;
        let key = GridKey {
            branches: claims.iter().map(|claim| {
                OrderedAssignment(own_branches(claim).into_iter().map(Some).collect())
            }).collect(),
            marks: bounds.iter().map(|(asset, ends)| {
                (asset.clone(), ends.clone().map(OrderedQ))
            }).collect(),
            coupled: if factors.is_empty() {
                Vec::new()
            } else {
                claims.iter().map(|c| (c.origin.clone(), c.listing.clone())).collect()
            },
        };
        {
            let grids = self.grids.read().map_err(|_| "world cache poisoned")?;
            if let Some(entry) = grids.get(&key).filter(|entry| entry.factors == factors) {
                return Ok(WorldDomain::bind(claims, entry.grid.clone()));
            }
        }
        // The join can be expensive. Never hold the shared lock while compiling.
        let domain = WorldDomain::compile(claims, factors, bounds)?;
        let mut grids = self.grids.write().map_err(|_| "world cache poisoned")?;
        grids.insert(key, CachedGrid { factors: factors.to_vec(), grid: domain.grid.clone() });
        Ok(domain)
    }

    pub fn grid_count(&self) -> Option<usize> {
        match self.grids.read() {
            Ok(grids) => Some(grids.len()),
            Err(_) => None,
        }
    }

    // Called after all builders join, while the current cut owns its grids.
    pub(super) fn retain_live(&mut self) -> Result<(), String> {
        self.grids.get_mut().map_err(|_| "world cache poisoned")?
            .retain(|_, entry| {
                if Arc::strong_count(&entry.grid) == 1 {
                    return false;
                }
                if let Some(retired) = entry.grid.retired.get() {
                    retired.lock().expect("retired baskets").clear();
                }
                true
            });
        Ok(())
    }
}

impl WorldDomain {
    fn bind(claims: Vec<ClaimEntry>, grid: Arc<WorldGrid>) -> Self {
        let basket = Arc::new(BasketOwner {
            grid: Arc::downgrade(&grid),
            current: Default::default(),
        });
        Self { claims, grid, basket }
    }

    pub(super) fn basket(&self, roster: Roster) -> Arc<RosterBasis> {
        let mut owner = self.basket.current.lock().expect("scope basket");
        if let Some(old) = owner.as_ref().filter(|v| v.roster == roster) {
            return old.clone();
        }
        let next = {
            let mut slots = self.grid.baskets.lock().expect("basket index");
            if let Some(prior) = slots.get(&roster).and_then(std::sync::Weak::upgrade) {
                prior
            } else {
                let next = Arc::new(RosterBasis {
                    grid: Arc::downgrade(&self.grid),
                    roster: roster.clone(),
                    basis: Default::default(),
                    cover: Default::default(),
                });
                slots.insert(roster, Arc::downgrade(&next));
                next
            }
        };
        *owner = Some(next.clone());
        next
    }

    pub(super) fn grid_identity(&self) -> std::sync::Weak<WorldGrid> {
        Arc::downgrade(&self.grid)
    }

    pub(super) fn same_grid(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.grid, &other.grid)
    }

    /// Compile the exact admissible world set `Γ` of a scope from System One's certified factors
    /// over its claims: each factor's rows (a review or undefined outcome opened to every award
    /// its claim's terms allow, and every claim's void added), joined on the claims factors share;
    /// each combination's award computed from its legs'; each claim no factor determines resolving
    /// by its own terms; crossed with every non-numeraire asset mark's interval ends.
    pub fn compile(
        claims: Vec<ClaimEntry>,
        factors: &[ScopeFactor],
        asset_bounds: &[(Key, [Q; 2])],
    ) -> Result<Self, String> {
        for (asset, [lo, hi]) in asset_bounds {
            if asset.0.is_empty() || lo.is_negative() || lo.compare(hi) == Cmp::Greater {
                return Err("asset mark interval requires 0 <= lo <= hi".into());
            }
        }
        let assets: Vec<Key> = asset_bounds.iter().map(|(k, _)| k.clone()).collect();
        let n_claims = claims.len();
        let own: Vec<Vec<(Resolution, RuleBasisTag)>> = claims.iter().map(own_branches).collect();

        let row_factor_count = factors
            .iter()
            .filter(|f| matches!(f, ScopeFactor::Rows { .. }))
            .count();
        let has_functions = factors
            .iter()
            .any(|f| matches!(f, ScopeFactor::Function { .. }));
        // Defer per-claim `VoidRefund` closure until AFTER all row factors are joined whenever
        // a scope combines multiple row factors without combination functions: expanding each
        // factor's `add_void_basis` before joining multiplies `(seeds_1 * k_1) * (seeds_2 * k_2)`
        // into tens of millions of redundant double-void rows (`74 GB` OOM), whereas joining the
        // compact seed tables first and closing once preserves exact `WorldMdd` + polynomial basis.
        let defer_void_closure = row_factor_count > 1 && !has_functions;

        // classified(measured_machine): full subset rows when small; polynomial basis + exact symbolic ROMDD for large voidable events
        const MAX_ENUMERATED_VOID_ROWS: u128 = 1024;
        // classified(wire_fact): 2^11 = 2048 > 1024 so any seed with >= 11 non-void voidable columns exceeds MAX_ENUMERATED_VOID_ROWS
        const MAX_ENUMERATED_VOID_BITS: usize = 10;

        let mut tables: Vec<Factor> = Vec::new();
        let mut factor_mdds: Vec<(Vec<usize>, WorldMdd)> = Vec::new();
        let mut covered = vec![false; n_claims];
        let mut observed_with = vec![None; n_claims];
        let mut functions: Vec<(Vec<usize>, &Graph)> = Vec::new();
        let mut compact_void_basis = false;
        for (f, factor) in factors.iter().enumerate() {
            match factor {
                ScopeFactor::Rows {
                    claims: idx,
                    rows,
                    observation,
                } => {
                    if idx.iter().any(|&i| i >= n_claims) {
                        return Err("a factor names a claim outside its scope".into());
                    }
                    let mut table = OutcomeClosure::default();
                    for row in rows {
                        if row.len() != idx.len() {
                            return Err("a factor's row does not state every claim it covers".into());
                        }
                        // Each open outcome is every award its claim's terms allow.
                        let mut partial = vec![Vec::with_capacity(idx.len())];
                        for (k, outcome) in row.iter().enumerate() {
                            let options: Vec<(Resolution, RuleBasisTag)> = match outcome {
                                Some(Resolution::VoidRefund) => {
                                    vec![(Resolution::VoidRefund, RuleBasisTag::VoidRefund)]
                                }
                                Some(r) => vec![(r.clone(), RuleBasisTag::Nominal)],
                                None => own[idx[k]]
                                    .iter()
                                    .filter(|(_, tag)| *tag != RuleBasisTag::VoidRefund)
                                    .enumerate()
                                    .map(|(j, (r, _))| {
                                        let tag = if j == 0 {
                                            RuleBasisTag::ReviewLower
                                        } else {
                                            RuleBasisTag::ReviewUpper
                                        };
                                        (r.clone(), tag)
                                    })
                                    .collect(),
                            };
                            let options: Vec<_> = options.into_iter().map(|o| table.symbol(o)).collect();
                            let mut next = Vec::with_capacity(partial.len() * options.len());
                            for prefix in &partial {
                                for o in &options {
                                    let mut v = prefix.clone();
                                    v.push(*o);
                                    next.push(v);
                                }
                            }
                            partial = next;
                        }
                        for v in partial {
                            table.push(v);
                        }
                    }
                    let seeds = table.rows.len();
                    let seed_rows: Vec<Vec<usize>> = table.rows.iter().map(|r| r.to_vec()).collect();
                    let mut fmdd = WorldMdd::from_rows(idx.len(), table.outcomes.clone(), &seed_rows);
                    let mut voidable_cols = Vec::new();
                    for (col, &i) in idx.iter().enumerate() {
                        if claims[i].admits_void_refund {
                            fmdd.add_void(col);
                            voidable_cols.push(col);
                        }
                    }
                    if !defer_void_closure {
                        let refund_sym = table
                            .outcomes
                            .iter()
                            .position(|(r, _)| *r == Resolution::VoidRefund);
                        let fits_seed_count = match u128::try_from(seeds) {
                            Ok(s) => s <= MAX_ENUMERATED_VOID_ROWS,
                            Err(_) => false,
                        };
                        let may_fit_enumerated = fits_seed_count
                            && seed_rows.iter().all(|row| {
                                let flips = voidable_cols
                                    .iter()
                                    .filter(|&&col| Some(row[col]) != refund_sym)
                                    .count();
                                flips <= MAX_ENUMERATED_VOID_BITS
                            });
                        if may_fit_enumerated
                            && fmdd
                                .model_count()
                                .is_some_and(|n| n <= MAX_ENUMERATED_VOID_ROWS)
                        {
                            if !voidable_cols.is_empty() && !table.rows.is_empty() {
                                let refund = table.symbol((Resolution::VoidRefund, RuleBasisTag::VoidRefund));
                                for &col in &voidable_cols {
                                    let prior = table.rows.len();
                                    for row_idx in 0..prior {
                                        if table.rows[row_idx][col] == refund {
                                            continue;
                                        }
                                        let mut row = table.rows[row_idx].to_vec();
                                        row[col] = refund;
                                        table.push(row);
                                    }
                                }
                            }
                        } else {
                            if !voidable_cols.is_empty() {
                                compact_void_basis = true;
                            }
                            table.add_void_basis(&voidable_cols);
                        }
                    }
                    if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
                        eprintln!(
                            "world_closure claims={} seeds={seeds} basis={} mdd_nodes={} voidable={} outcomes={}",
                            idx.len(),
                            table.rows.len(),
                            fmdd.node_count(),
                            voidable_cols.len(),
                            table.outcomes.len()
                        );
                    }
                    if table.rows.is_empty() || fmdd.is_empty() {
                        return Err("a certified factor admits no joint resolution".into());
                    }
                    for &i in idx {
                        covered[i] = true;
                        if *observation {
                            observed_with[i] = Some(f);
                        }
                    }
                    factor_mdds.push((idx.clone(), fmdd));
                    tables.push(Factor { columns: idx.clone(), outcomes: table.outcomes, rows: table.rows });
                }
                ScopeFactor::Function {
                    claims: idx,
                    program,
                } => {
                    if idx.len() <= 1 || idx.iter().any(|&i| i >= n_claims) {
                        return Err("a combination names no legs or a claim outside its scope".into());
                    }
                    functions.push((idx.clone(), program));
                }
            }
        }
        let outputs: BTreeSet<usize> = functions
            .iter()
            .filter_map(|(idx, _)| idx.last().copied())
            .collect();
        for i in 0..n_claims {
            if !covered[i] {
                let single_rows: Vec<Vec<usize>> = (0..own[i].len()).map(|index| vec![index]).collect();
                if !outputs.contains(&i) {
                    factor_mdds.push((vec![i], WorldMdd::from_rows(1, own[i].clone(), &single_rows)));
                }
                tables.push(Factor {
                    columns: vec![i],
                    outcomes: own[i].clone(),
                    rows: (0..own[i].len()).map(|index| Arc::from([index])).collect(),
                });
            }
        }
        // Build the canonical scope ROMDD over all claims (conjoining all row factors and
        // single-claim domains symbolically; when combination `functions` determine outputs,
        // fold the evaluated function rows directly into the ROMDD below).
        let base_mdd = if functions.is_empty() {
            WorldMdd::conjoin_factors(n_claims, &factor_mdds)
        } else {
            WorldMdd::from_rows(n_claims, Vec::new(), &[])
        };

        // The join: a claim two factors cover resolves alike in both.
        // Order factors greedily (pure filters first, then overlapping-extending by smallest row
        // count, then disjoint by smallest row count) so coupling factors like binary SemanticWalls
        // prune immediately instead of taking a blind Cartesian product of disjoint factors first.
        let mut assignments: Vec<Vec<Option<(Resolution, RuleBasisTag)>>> =
            vec![vec![None; n_claims]];
        let mut assigned_cols = vec![false; n_claims];
        let mut remaining: Vec<usize> = (0..tables.len())
            .filter(|&k| !(tables[k].columns.len() == 1 && outputs.contains(&tables[k].columns[0])))
            .collect();
        while !remaining.is_empty() {
            let pick_pos = remaining
                .iter()
                .enumerate()
                .min_by_key(|&(_, &k)| {
                    let indices = &tables[k].columns;
                    let overlap_count = indices.iter().filter(|&&c| assigned_cols[c]).count();
                    let new_count = indices.len() - overlap_count;
                    // classified(measured_machine): join ordering tier (0=pure filter, 1=overlap+extend, 2=disjoint).
                    let tier: u8 = if overlap_count > 0 && new_count == 0 {
                        0
                    } else if overlap_count > 0 {
                        1
                    } else {
                        2
                    };
                    (tier, tables[k].rows.len(), k)
                })
                .expect("nonempty remaining factors")
                .0;
            let k = remaining.remove(pick_pos);
            let Factor { columns: indices, outcomes, rows } = &tables[k];
            let overlaps = indices.iter().any(|&c| assigned_cols[c]);
            let mut next = Vec::new();
            let mut seen = BTreeSet::new();
            for prefix in &assignments {
                for row in rows {
                    if overlaps {
                        let mut agrees = true;
                        for (&claim_idx, &symbol) in indices.iter().zip(row.iter()) {
                            if let Some((held, _)) = &prefix[claim_idx] {
                                if *held != outcomes[symbol].0 {
                                    agrees = false;
                                    break;
                                }
                            }
                        }
                        if !agrees {
                            continue;
                        }
                    }
                    let mut candidate = prefix.clone();
                    for (&claim_idx, &symbol) in indices.iter().zip(row.iter()) {
                        if candidate[claim_idx].is_none() {
                            candidate[claim_idx] = Some(outcomes[symbol].clone());
                        }
                    }
                    if !overlaps || seen.insert(OrderedAssignment(candidate.clone())) {
                        next.push(candidate);
                    }
                }
            }
            for &c in indices {
                assigned_cols[c] = true;
            }
            assignments = next;
        }
        drop(tables);
        if defer_void_closure {
            // If two factors disagreed on every non-void value of a shared voidable claim, their
            // intersection lives on `VoidRefund` rows inside the exact symbolic `base_mdd`.
            if assignments.is_empty() && !base_mdd.is_empty() {
                let outcomes = base_mdd.outcomes();
                assignments = base_mdd
                    .enumerate_seed_rows()
                    .into_iter()
                    .map(|row| row.into_iter().map(|sym| Some(outcomes[sym].clone())).collect())
                    .collect();
            }
            let voidable_claims: Vec<usize> = (0..n_claims)
                .filter(|&i| claims[i].admits_void_refund && !outputs.contains(&i))
                .collect();
            if !voidable_claims.is_empty() && !assignments.is_empty() {
                let refund = Some((Resolution::VoidRefund, RuleBasisTag::VoidRefund));
                let fits_seed_count = match u128::try_from(assignments.len()) {
                    Ok(s) => s <= MAX_ENUMERATED_VOID_ROWS,
                    Err(_) => false,
                };
                let fits_enum = fits_seed_count
                    && voidable_claims.len() <= MAX_ENUMERATED_VOID_BITS
                    && base_mdd
                        .model_count()
                        .is_some_and(|n| n <= MAX_ENUMERATED_VOID_ROWS);
                let mut seen: BTreeSet<OrderedAssignment> = assignments
                    .iter()
                    .map(|a| OrderedAssignment(a.clone()))
                    .collect();
                if fits_enum {
                    for &col in &voidable_claims {
                        let prior = assignments.len();
                        for idx in 0..prior {
                            if assignments[idx][col] == refund {
                                continue;
                            }
                            let mut row = assignments[idx].clone();
                            row[col] = refund.clone();
                            if seen.insert(OrderedAssignment(row.clone())) {
                                assignments.push(row);
                            }
                        }
                    }
                } else {
                    compact_void_basis = true;
                    let seed_count = assignments.len();
                    for &col in &voidable_claims {
                        let mut flipped_res: BTreeSet<OrderedAssignment> = BTreeSet::new();
                        for idx in 0..seed_count {
                            if assignments[idx][col] == refund {
                                continue;
                            }
                            let key = OrderedAssignment(vec![assignments[idx][col].clone()]);
                            if !flipped_res.insert(key) {
                                continue;
                            }
                            let mut row = assignments[idx].clone();
                            row[col] = refund.clone();
                            if seen.insert(OrderedAssignment(row.clone())) {
                                assignments.push(row);
                            }
                        }
                    }
                    if voidable_claims.len() > 1 {
                        for idx in 0..seed_count {
                            let mut row = assignments[idx].clone();
                            let mut changed = false;
                            for &col in &voidable_claims {
                                if row[col] != refund {
                                    row[col] = refund.clone();
                                    changed = true;
                                }
                            }
                            if changed && seen.insert(OrderedAssignment(row.clone())) {
                                assignments.push(row);
                            }
                        }
                    }
                }
            }
        }
        // Each combination's award from its legs', where every leg is determined; where a leg is
        // voided or pending, the combination resolves by its own terms.
        for (idx, program) in &functions {
            let Some((&out, legs)) = idx.split_last() else {
                continue;
            };
            let mut next = Vec::with_capacity(assignments.len());
            let mut seen = BTreeSet::new();
            for a in &assignments {
                let mut facts = Bindings::new();
                let mut determined = true;
                for (k, &leg) in legs.iter().enumerate() {
                    match &a[leg] {
                        Some((Resolution::Determined(v), _)) => {
                            facts.insert(format!("leg{k}"), v.clone());
                        }
                        Some(_) | None => determined = false,
                    }
                }
                let options: Vec<(Resolution, RuleBasisTag)> = if determined {
                    let paid = program.evaluate(&facts)?;
                    let mut amounts = paid.values();
                    let award = match (amounts.next(), amounts.next()) {
                        (None, None) => Q::zero(),
                        (Some(v), None) => v.clone(),
                        (Some(_) | None, Some(_)) => {
                            return Err("a combination pays in more than one asset".into())
                        }
                    };
                    let mut options = vec![(Resolution::Determined(award), RuleBasisTag::Nominal)];
                    if claims[out].admits_void_refund {
                        options.push((Resolution::VoidRefund, RuleBasisTag::VoidRefund));
                    }
                    options
                } else {
                    own[out].clone()
                };
                for o in options {
                    match &a[out] {
                        Some((held, _)) if *held != o.0 => {}
                        Some(_) | None => {
                            let mut v = a.clone();
                            v[out] = Some(o);
                            if seen.insert(OrderedAssignment(v.clone())) {
                                next.push(v);
                            }
                        }
                    }
                }
            }
            assignments = next;
        }
        if assignments.is_empty() {
            return Err("System One's factors leave the scope no admissible world".into());
        }

        // Cross with non-numeraire asset mark endpoints.
        let mut mark_combos: Vec<Vec<AssetMark>> = vec![Vec::new()];
        for (asset, [lo, hi]) in asset_bounds {
            let endpoints = if lo == hi {
                vec![lo.clone()]
            } else {
                vec![lo.clone(), hi.clone()]
            };
            let mut next = Vec::with_capacity(mark_combos.len() * endpoints.len());
            for prefix in &mark_combos {
                for rate in &endpoints {
                    let mut row = prefix.clone();
                    row.push(AssetMark {
                        asset: asset.clone(),
                        rate_in_numeraire: rate.clone(),
                    });
                    next.push(row);
                }
            }
            mark_combos = next;
        }

        let mdd = if functions.is_empty() {
            base_mdd
        } else {
            let mut closure = OutcomeClosure::default();
            let mut full_rows = Vec::with_capacity(assignments.len());
            for assign in &assignments {
                let mut syms = Vec::with_capacity(n_claims);
                for slot in assign {
                    let item = slot
                        .as_ref()
                        .ok_or("incomplete claim assignment in world domain")?;
                    syms.push(closure.symbol(item.clone()));
                }
                full_rows.push(syms);
            }
            WorldMdd::from_rows(n_claims, closure.outcomes, &full_rows)
        };
        let mark_combos: Vec<Arc<[AssetMark]>> =
            mark_combos.into_iter().map(Arc::from).collect();
        let mut worlds = Vec::with_capacity(assignments.len() * mark_combos.len());
        for assign in assignments {
            let mut resolutions = Vec::with_capacity(n_claims);
            let mut basis_tags = Vec::with_capacity(n_claims);
            for slot in assign {
                let (res, tag) = slot
                    .ok_or("incomplete claim assignment in world domain")?;
                resolutions.push(res);
                basis_tags.push(tag);
            }
            let Some((last, rest)) = mark_combos.split_last() else {
                return Err("asset marks admit no endpoint".into());
            };
            for marks in rest {
                worlds.push(WorldPoint {
                    resolutions: resolutions.clone(),
                    basis_tags: basis_tags.clone(),
                    asset_marks: marks.clone(),
                });
            }
            worlds.push(WorldPoint { resolutions, basis_tags, asset_marks: last.clone() });
        }
        Ok(Self::bind(claims, Arc::new(WorldGrid {
            assets,
            worlds,
            mdd,
            compact_void_basis,
            observed_with,
            baskets: Default::default(),
            retired: Default::default(),
        })))
    }

    /// Refine a scope's [`WorldDomain`] by admitting exact `Resolution::Determined(val)` payoff
    /// milestones for sloped [`view::terms::MeasuredAward`] claims (bounded or unbounded
    /// nonnegative) without removing any existing world from `Γ`. Every added amount is verified
    /// by `#![no_std]` `exact::payout::measured::preimage` via [`view::terms::MeasuredAward::contains`].
    pub fn with_measured_outcomes(
        &self,
        extra: &BTreeMap<usize, Vec<Q>>,
    ) -> Result<Self, String> {
        let n_claims = self.claims.len();
        let mut additions: Vec<(usize, Vec<Q>)> = Vec::new();
        for (&claim_idx, vals) in extra {
            let entry = self
                .claims
                .get(claim_idx)
                .ok_or("measured outcome refinement names claim outside scope")?;
            let Some(measured) = entry.settlement.measurement() else {
                continue;
            };
            let has_slope = measured
                .legs()
                .any(|leg| !leg.left_slope.is_zero() || !leg.piece.slope.is_zero());
            if !has_slope {
                continue;
            }
            let mut present: BTreeSet<Resolution> = self
                .worlds
                .iter()
                .map(|w| w.resolutions[claim_idx].clone())
                .collect();
            let mut fresh = Vec::new();
            for val in vals {
                if !measured.contains(val) {
                    continue;
                }
                let res = Resolution::Determined(val.clone());
                if present.insert(res) {
                    fresh.push(val.clone());
                }
            }
            if !fresh.is_empty() {
                additions.push((claim_idx, fresh));
            }
        }
        if additions.is_empty() {
            return Ok(self.clone());
        }
        let mut worlds = self.worlds.clone();
        for (claim_idx, fresh) in additions {
            let coupled_factor = self.observed_with[claim_idx];
            let primary_measured = self.claims[claim_idx].settlement.measurement();
            let snapshot_len = worlds.len();
            for idx in 0..snapshot_len {
                for val in &fresh {
                    let mut next = worlds[idx].clone();
                    next.resolutions[claim_idx] = Resolution::Determined(val.clone());
                    next.basis_tags[claim_idx] = RuleBasisTag::Nominal;
                    // When sibling claims share one certified fixing (`observed_with[j] == Some(f)`)
                    // and `claim_idx` is a single-leg one-sided sloped award (`f_i(x) == val` has a
                    // unique exact rational preimage `x` via `#![no_std]` `preimage`), propagate the
                    // exact coupled sibling payoff `f_j(x)` on nominal sibling branches instead of
                    // creating off-factor Cartesian worlds (keeping `VoidRefund` branches intact).
                    if let (Some(factor_id), Some(measured)) = (coupled_factor, primary_measured) {
                        let one_sided_sloped = measured.further.is_empty()
                            && (measured.normal.left_slope.is_zero()
                                != measured.normal.piece.slope.is_zero());
                        if one_sided_sloped {
                            if let exact::opt::Opt::Some { value: x } =
                                exact::payout::measured::preimage(
                                    measured.domain,
                                    std::slice::from_ref(&measured.normal),
                                    std::slice::from_ref(val),
                                )
                            {
                                for (sib_idx, sib_claim) in self.claims.iter().enumerate() {
                                    if sib_idx == claim_idx
                                        || self.observed_with[sib_idx] != Some(factor_id)
                                        || next.resolutions[sib_idx] == Resolution::VoidRefund
                                    {
                                        continue;
                                    }
                                    if let Some(sib_measured) = sib_claim.settlement.measurement() {
                                        let sib_val = sib_measured.amount(&x);
                                        next.resolutions[sib_idx] =
                                            Resolution::Determined(sib_val);
                                        next.basis_tags[sib_idx] = RuleBasisTag::Nominal;
                                    }
                                }
                            }
                        }
                    }
                    if !worlds.contains(&next) {
                        worlds.push(next);
                    }
                }
            }
        }
        let mut closure = OutcomeClosure::default();
        let mut full_rows: Vec<Vec<usize>> = Vec::new();
        let mut seen_rows: BTreeSet<Vec<usize>> = BTreeSet::new();
        for w in &worlds {
            let mut syms = Vec::with_capacity(n_claims);
            for (res, tag) in w.resolutions.iter().zip(&w.basis_tags) {
                syms.push(closure.symbol((res.clone(), tag.clone())));
            }
            if seen_rows.insert(syms.clone()) {
                full_rows.push(syms);
            }
        }
        let mut mdd = WorldMdd::from_rows(n_claims, closure.outcomes, &full_rows);
        for (i, claim) in self.claims.iter().enumerate() {
            if claim.admits_void_refund {
                mdd.add_void(i);
            }
        }
        Ok(Self::bind(
            self.claims.clone(),
            Arc::new(WorldGrid {
                assets: self.assets.clone(),
                worlds,
                mdd,
                compact_void_basis: self.compact_void_basis,
                observed_with: self.observed_with.clone(),
                baskets: Default::default(),
                retired: Default::default(),
            }),
        ))
    }

    /// Verify in `#![no_std]` `exact` (`joint_basis` + `check_multi_basis_payoff_infimum`)
    /// that a portfolio's net signed claim quantities (`signed_contracts` per
    /// claim in `self.claims`, including held inventory + executed legs) have
    /// a finite lower bound across every infinite tail ray of every observation System One
    /// certifies their claims share — refuting naked unbounded-loss tails while
    /// certifying hedged verticals and spreads whose tail slopes cancel!
    pub fn check_tail_solvency(&self, signed_contracts: &[Q]) -> Result<(), String> {
        if signed_contracts.len() != self.claims.len() {
            return Err("tail solvency vector length differs from world claims".into());
        }
        // Claims on one certified observation are checked together; a measured claim on no
        // observation System One certifies is checked alone.
        let mut groups: BTreeMap<(Option<usize>, usize), (UnderlyingDomain, Vec<Measured>)> =
            BTreeMap::new();
        for (i, (entry, qty)) in self.claims.iter().zip(signed_contracts).enumerate() {
            if qty.is_zero() {
                continue;
            }
            let Some(m) = entry.settlement.measurement() else {
                continue;
            };
            let mult = match &entry.settlement.law {
                Law::Complement { .. } => Q::one(),
                Law::Premium { multiplier, .. } => multiplier.clone(),
                Law::Exchange(_) => continue,
            };
            let group = match self.observed_with[i] {
                Some(f) => (Some(f), 0),
                None => (None, i),
            };
            let (dom, legs) = groups.entry(group).or_insert_with(|| (m.domain, Vec::new()));
            if *dom != m.domain {
                *dom = UnderlyingDomain::FullLine;
            }
            // An award of several legs pays their sum: each enters the joint basis.
            legs.extend(m.legs().map(|leg| leg.scale(&qty.mul(&mult))));
        }
        for (domain, legs) in groups.into_values() {
            let basis = joint_basis(domain, &legs);
            // The kernel states the infimum of the joint payoff over the
            // whole underlying domain, tails included, or refutes it.
            match check_multi_basis_payoff_infimum(std::slice::from_ref(&basis)) {
                Verdict::Established { .. } => {}
                Verdict::Refuted { .. } => {
                    return Err("portfolio has unbounded loss along an underlying tail ray".into())
                }
                Verdict::Rejected { .. } => {
                    return Err("kernel rejected joint payoff infimum check".into())
                }
            }
        }
        Ok(())
    }

    /// Index of `(origin, listing)` in `self.claims`, if present.
    pub fn claim_index(&self, origin: &str, listing: &Key) -> Option<usize> {
        self.claims
            .iter()
            .position(|c| c.origin == origin && &c.listing == listing)
    }
}

/// One capital pool at a connected account and asset.
#[derive(Clone, PartialEq, Eq)]
pub struct PoolAccount {
    pub origin: String,
    pub account: String,
    pub asset: Key,
    pub available_cash: Q,
    pub numeraire_rate: Q,
    pub maintenance_floor: Q,
}

impl PoolAccount {
    pub fn key(&self) -> view::state::AccountKey {
        (self.origin.clone(), self.account.clone(), self.asset.clone())
    }
}

/// Keep the pool indexes for each connected set of clearing accounts.
fn shared_collateral(view: &view::View, pools: &[PoolAccount]) -> Vec<Vec<usize>> {
    let mut rows = Vec::new();
    for group in view.collateral_groups() {
        let members: Vec<_> = pools.iter().enumerate().filter_map(|(k, p)| {
            group.contains(&(p.origin.as_str(), p.account.as_str())).then_some(k)
        }).collect();
        if members.len() > 1 {
            rows.push(members);
        }
    }
    rows
}

/// Held claim position in the desk's live bankroll, paired with its compiled
/// settlement terms and venue fee schedule so untouched inventory is always
/// included in the log-wealth base and available for early-exit unwinding.
#[derive(Clone)]
pub struct HeldClaim {
    pub origin: String,
    pub account: String,
    pub holding: Holding,
    pub principal_basis: Q,
    pub venue: Arc<Venue>,
    pub settlement: Arc<Settlement>,
}

/// Working resting order currently open at a venue, eligible for cancel or
/// cancel-replace.
#[derive(Clone, PartialEq, Eq)]
pub struct WorkingOrder {
    pub origin: String,
    pub account: String,
    pub client_order_id: String,
    pub listing: Agreement,
    pub intent: view::OrderIntent,
    pub limit: Q,
    pub remaining_qty: Q,
}

impl WorkingOrder {
    fn from_ledger(ledger: &AccountLedger, order: &view::state::OrderRecord) -> Option<Self> {
        let Cumulative::OrderOpen { summed, .. } = ledger.check_order_cumulative(&order.order_id)?
        else {
            return None;
        };
        // A fill can arrive before the next order update or after it. Both streams describe
        // the same executions, so take the greatest known cumulative quantity only once.
        let mut filled = summed;
        if let Some(stated) = &order.filled {
            filled = filled.max(stated);
        }
        if let Some((lower, _)) = &order.stated_filled_lower_bound {
            filled = filled.max(lower);
        }
        let remaining_qty = order.qty.sub(&filled);
        remaining_qty.is_positive().then(|| Self {
            origin: ledger.origin.clone(),
            account: ledger.account.clone(),
            client_order_id: order.client_order_id.clone(),
            listing: order.listing.clone(),
            intent: order.intent,
            limit: order.limit.clone(),
            remaining_qty,
        })
    }
}

mod marks;
pub use marks::BankrollIndex;

/// Complete multi-pool, multi-asset bankroll state of the desk at a cut.
#[derive(Clone)]
pub struct BankrollState {
    /// Cash owned independently of the buying power the keeper extends.
    cash_limits: BTreeMap<view::state::AccountKey, Q>,
    /// Each row contains the pools drawing on a common collateral source.
    pub(crate) shared: Vec<Vec<usize>>,
    pub numeraire: Key,
    pub pools: Vec<PoolAccount>,
    pub holdings: Vec<HeldClaim>,
    pub working_orders: Vec<WorkingOrder>,
    /// One reason per excluded keeper coordinate, in the same key space as the pools.
    pub excluded: BTreeMap<view::state::AccountKey, String>,
    /// Position and order refusals on the consuming path.
    pub refusals: BTreeMap<String, u64>,
}

/// The decision report and the optimizer use the same keeper verdict.
/// A clearing line can extend buying power beyond cash owned by that line.
fn funded_pool(
    view: &view::View,
    ledger: &view::state::AccountLedger,
    numeraire: &Key,
    spot_marks: &marks::Marks,
    now: &exact::instant::UtcInstant,
    shadow_valuation: bool,
) -> Result<(PoolAccount, Q), String> {
    let domain = intake::clearing::domain_at(view, ledger, now)
        .map_err(|reason| format!("clearing domain: {reason}"))?;
    if domain.environment != "production" {
        return Err(format!("clearing environment {}", domain.environment));
    }
    let no_custody = view
        .word()
        .is_none_or(|w| !w.custody.contains_key(&ledger.origin));
    let left = match view.check_funded(&ledger.origin, &ledger.account, &ledger.asset, &Q::zero()) {
        Funded::Admits { left } => left,
        Funded::Short { by } => {
            return Err(format!("reserve shortfall {}", intake::order_wire::format_ratio(&by)));
        }
        Funded::Invalid { reason } => {
            use exact::funding::FundingInvalid;
            if shadow_valuation
                && no_custody
                && matches!(
                    reason,
                    FundingInvalid::ConservationRefused | FundingInvalid::BalanceMissing
                )
            {
                // Read-only C3 shadow valuation (`--key` without `--word`): no custody inception
                // (`Event::WordStated`) has been opened on this origin, so value against the real
                // venue-attested available balance while `Engine` strips all outbound wire orders.
                ledger
                    .attested_available
                    .clone()
                    .ok_or_else(|| "missing available balance attestation".to_owned())?
            } else {
                let reason = match reason {
                    FundingInvalid::ConservationRefused => "conservation refused",
                    FundingInvalid::BalanceMissing => "available balance lacks current keeper coverage",
                    FundingInvalid::ReserveMissing => "missing reserve",
                    FundingInvalid::ReserveNegative => "negative reserve",
                    FundingInvalid::DebitMissing => "missing debit",
                    FundingInvalid::DebitNegative => "negative debit",
                };
                return Err(reason.to_owned());
            }
        }
    };
    if left.is_negative() {
        return Err("funded balance below zero".into());
    }
    let owned = match &ledger.attested_total_cash {
        Some(total) => total.clone(),
        None if shadow_valuation && no_custody => left.clone(),
        None => return Err("missing cash attestation".into()),
    };
    let asset = scoped_key(ledger.asset.id());
    let numeraire_rate = if &asset == numeraire {
        Q::one()
    } else {
        spot_marks.get(&(ledger.origin.clone(), asset.clone()))
            .ok_or("no executable bid in the numeraire")?.clone()
    };
    Ok((PoolAccount {
        origin: ledger.origin.clone(),
        account: ledger.account.clone(),
        asset,
        available_cash: left,
        numeraire_rate,
        maintenance_floor: Q::zero(),
    }, owned))
}

impl BankrollState {
    /// Construct a bankroll state directly from explicit pools and holdings (used both by live
    /// [`Self::from_view`] and deterministic controls). A bankroll with no funded pool is a state
    /// of its own: there is nothing to decide with it.
    pub fn new(
        numeraire: Key,
        pools: Vec<PoolAccount>,
        holdings: Vec<HeldClaim>,
        working_orders: Vec<WorkingOrder>,
    ) -> Result<Self, String> {
        let mut keys = BTreeSet::new();
        for p in &pools {
            if !keys.insert((&p.origin, &p.account, &p.asset)) {
                return Err("duplicate clearing coordinate".into());
            }
            if p.available_cash.is_negative()
                || !p.numeraire_rate.is_positive()
                || p.maintenance_floor.is_negative()
                || p.available_cash.compare(&p.maintenance_floor) == Cmp::Less
            {
                return Err("pool violates positive numeraire rate or maintenance floor".into());
            }
        }
        Ok(Self {
            numeraire,
            cash_limits: BTreeMap::new(),
            excluded: BTreeMap::new(),
            shared: Vec::new(),
            pools,
            holdings,
            working_orders,
            refusals: BTreeMap::new(),
        })
    }

    /// Return any origin groups of size >= 2 whose pools share a common collateral line.
    pub fn shared_origin_groups(&self) -> Vec<Vec<String>> {
        let mut groups = Vec::new();
        for row in &self.shared {
            let origins: BTreeSet<&str> = row
                .iter()
                .filter_map(|&idx| self.pools.get(idx).map(|p| p.origin.as_str()))
                .collect();
            if origins.len() > 1 {
                groups.push(origins.into_iter().map(str::to_owned).collect());
            }
        }
        groups
    }

    /// Project this bankroll onto an independent island's `origins`, preserving `cash_limits`,
    /// remapping `shared` pool indices, and returning the exact `old -> new` index maps for
    /// `holdings` and `working_orders` so `Menu::holdings` and `Menu::working` remap cleanly.
    pub fn project_origins(
        &self,
        origins: &BTreeSet<String>,
    ) -> (Self, BTreeMap<usize, usize>, BTreeMap<usize, usize>) {
        let mut index_map = BTreeMap::new();
        let mut pools = Vec::new();
        for (old_idx, pool) in self.pools.iter().enumerate() {
            if origins.contains(&pool.origin) {
                let new_idx = pools.len();
                index_map.insert(old_idx, new_idx);
                pools.push(pool.clone());
            }
        }
        let shared = self
            .shared
            .iter()
            .filter_map(|row| {
                let mapped: Vec<usize> = row
                    .iter()
                    .filter_map(|old| index_map.get(old).copied())
                    .collect();
                if mapped.len() > 1 {
                    Some(mapped)
                } else {
                    None
                }
            })
            .collect();
        let cash_limits = self
            .cash_limits
            .iter()
            .filter(|(k, _)| origins.contains(&k.0))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        let mut holding_map = BTreeMap::new();
        let mut holdings = Vec::new();
        for (old_idx, held) in self.holdings.iter().enumerate() {
            if origins.contains(&held.origin) {
                let new_idx = holdings.len();
                holding_map.insert(old_idx, new_idx);
                holdings.push(held.clone());
            }
        }
        let mut working_map = BTreeMap::new();
        let mut working_orders = Vec::new();
        for (old_idx, order) in self.working_orders.iter().enumerate() {
            if origins.contains(&order.origin) {
                let new_idx = working_orders.len();
                working_map.insert(old_idx, new_idx);
                working_orders.push(order.clone());
            }
        }
        let excluded = self
            .excluded
            .iter()
            .filter(|(k, _)| origins.contains(&k.0))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        let projected = Self {
            cash_limits,
            shared,
            numeraire: self.numeraire.clone(),
            pools,
            holdings,
            working_orders,
            excluded,
            refusals: self.refusals.clone(),
        };
        (projected, holding_map, working_map)
    }

    pub fn for_origins(&self, origins: &BTreeSet<String>) -> Self {
        self.project_origins(origins).0
    }

    /// Build the live production bankroll state from `View` across all accounts
    /// that pass funding and production clearing admission, deriving non-numeraire
    /// asset marks from live executable spot/exchange books where available.
    pub fn from_view(
        view: &Folded,
        compiler: &mut Compiler,
        numeraire: Key,
        now: &exact::instant::UtcInstant,
    ) -> Result<Self, String> {
        let clocks = view::market::MarketClocks::at(&view.market, view.cut_u64());
        let stamp = view.last_stamp().ok_or("bankroll without a receipt stamp")?;
        BankrollIndex::default().freeze_at(view, compiler, numeraire, now, stamp.monotonic_ns, &clocks)
    }

    pub(super) fn with_marks_mode(
        view: &Folded,
        compiler: &mut Compiler,
        numeraire: Key,
        now: &exact::instant::UtcInstant,
        spot_marks: &marks::Marks,
        shadow_valuation: bool,
    ) -> Result<Self, String> {
        let mut pools = Vec::new();
        let mut holdings = Vec::new();
        let mut cash_limits = BTreeMap::new();
        let mut excluded = BTreeMap::new();
        let mut refusals: BTreeMap<String, u64> = BTreeMap::new();
        let mut refuse = |reason: String| *refusals.entry(reason).or_default() += 1;

        for (key, ledger) in view.accounts() {
            match funded_pool(view, ledger, &numeraire, spot_marks, now, shadow_valuation) {
                Ok((pool, owned)) => {
                    cash_limits.insert(key.clone(), owned);
                    pools.push(pool);
                }
                Err(reason) => {
                    excluded.insert(key.clone(), reason);
                    continue;
                }
            }

            // Collect held claim positions on this production ledger.
            for pos in view.account_positions(&ledger.origin, &ledger.account)
                .into_iter().flat_map(|inventory| inventory.positions.values())
                .filter_map(|position| position.attestation.as_ref())
            {
                // A position is counted in the pool its asset names, once.
                if pos.asset.as_ref().is_some_and(|asset| *asset != ledger.asset) {
                    continue;
                }
                let instrument = &pos.listing;
                if pos.qty.is_zero() {
                    continue;
                }
                let Some(declared) = view.listing(instrument) else {
                    refuse("position: no listing declaration".into());
                    continue;
                };
                let settlement = match compiler.compile(view, &declared) {
                    Ok(settlement) => settlement,
                    Err(reason) => {
                        refuse(format!("position: settlement terms: {reason}"));
                        continue;
                    }
                };
                if matches!(settlement.law, Law::Exchange(_)) {
                    // An asset delivered is a balance of its pool, not a claim.
                    continue;
                }
                let venue = match Fold::venue_for(view, &ledger.origin, &declared, Some(&ledger.account), now) {
                    Ok((Ok(venue), ..)) => venue,
                    Ok((Err(reason), ..)) | Err(reason) => {
                        refuse(format!("position: venue terms: {reason}"));
                        continue;
                    }
                };
                let (side, qty) = if pos.qty.is_positive() {
                    (Side::Buy, pos.qty.clone())
                } else {
                    (Side::Sell, pos.qty.neg())
                };
                holdings.push(HeldClaim {
                    origin: ledger.origin.clone(),
                    account: ledger.account.clone(),
                    holding: Holding {
                        listing: scoped_key(instrument.id()),
                        side,
                        quantity: qty,
                    },
                    principal_basis: Q::zero(),
                    venue: Arc::new(venue),
                    settlement: Arc::new(settlement),
                });
            }
        }

        // Collect open working orders from open reserves where the listing is known.
        let mut working_orders = Vec::new();
        let mut live = BTreeMap::new();
        for (key, ledger) in view.accounts() {
            for order in ledger.working_orders() {
                // Keep the first native id on duplicate client ids, as in keeper order.
                live.entry((key, order.client_order_id.as_str())).or_insert((ledger, order));
            }
        }
        for ((origin, account, client_id), reserve) in view.open_reserves() {
            let key = (origin.clone(), account.clone(), scoped_key(reserve.asset.id()));
            if let Some(order) = live.get(&(&key, client_id.as_str()))
                .and_then(|(ledger, order)| WorkingOrder::from_ledger(ledger, order))
            {
                let funded = cash_limits.contains_key(&key);
                if !funded {
                    *refusals
                        .entry(format!("working order: no funded pool at its origin ({origin})"))
                        .or_default() += 1;
                    continue;
                }
                working_orders.push(order);
            }
        }

        let mut state = Self::new(numeraire, pools, holdings, working_orders)?;
        state.cash_limits = cash_limits;
        state.excluded = excluded;
        state.shared = shared_collateral(view, &state.pools);
        state.refusals = refusals;
        Ok(state)
    }

    /// Funding reads custody coordinates and held amounts. Settlement
    /// cash is valued afresh on each evidence cut.
    pub(super) fn same_funding(&self, other: &Self) -> bool {
        self.cash_limits == other.cash_limits
            && self.pools == other.pools
            && self.same_funding_structure(other)
    }

    /// Cash and maintenance move right-hand sides. A different pool order,
    /// conversion, collateral grouping or obligation can move coefficients.
    pub(super) fn same_funding_structure(&self, other: &Self) -> bool {
        self.numeraire == other.numeraire
            && self.pools.len() == other.pools.len()
            && self.pools.iter().zip(&other.pools).all(|(a, b)| {
                a.origin == b.origin && a.account == b.account
                    && a.asset == b.asset && a.numeraire_rate == b.numeraire_rate
            })
            && self.shared == other.shared
            && self.working_orders == other.working_orders
            && self.holdings.len() == other.holdings.len()
            && self.holdings.iter().zip(&other.holdings).all(|(a, b)| {
                a.origin == b.origin && a.account == b.account
                    && a.holding == b.holding && a.principal_basis == b.principal_basis
            })
    }

    /// Total starting bankroll value in the common numeraire across all pools.
    pub fn total_liquid_numeraire(&self) -> Result<PosQ, String> {
        let mut sum = Q::zero();
        for p in &self.pools {
            sum = sum.add(&self.owned_cash(p, &Q::zero()).mul(&p.numeraire_rate));
        }
        match sum {
            Q::Of {
                sign: exact::num::Sign::Pos,
                size,
            } => Ok(size),
            Q::Zero | Q::Of { .. } => {
                Err("total liquid bankroll in numeraire must be strictly positive".into())
            }
        }
    }

    /// Restore a working reserve only within cash the keeper actually
    /// attributes to this coordinate. Margin headroom can exceed it.
    pub fn owned_cash(&self, pool: &PoolAccount, restored: &Q) -> Q {
        let free = pool.available_cash.add(restored);
        match self.cash_limits.get(&pool.key()) {
            Some(limit) => free.min(limit),
            None => free,
        }
    }

    pub fn pool_index(&self, origin: &str, account: Option<&str>, asset: &Key) -> Result<usize, String> {
        let mut matches = self.pools.iter().enumerate().filter(|(_, p)| {
            p.origin == origin && account.is_none_or(|a| p.account == a) && &p.asset == asset
        });
        let (index, _) = matches.next().ok_or("no funded pool for the order account and asset")?;
        if matches.next().is_some() {
            return Err("ambiguous funding account".into());
        }
        Ok(index)
    }

    /// Project the pools into `#![no_std]` [`PolicyState`] at `information_class = 0`.
    pub fn policy_state(&self) -> PolicyState {
        PolicyState {
            information_class: 0,
            pools: self
                .pools
                .iter()
                .zip(1..)
                .map(|(p, id)| PolicyPool {
                    pool_id: id,
                    // Each pool is its own accounting unit: no two pools net.
                    unit_id: id,
                    opening_cash: self.owned_cash(p, &Q::zero()),
                    numeraire_rate: p.numeraire_rate.clone(),
                })
                .collect(),
        }
    }
}

/// A claim's resolutions by its own terms, where no certified factor determines it: nothing or
/// its full award for a fixed award, nothing or its cap for a capped measured one, pending for a
/// delivery; and its void where it admits one.
fn own_branches(entry: &ClaimEntry) -> Vec<(Resolution, RuleBasisTag)> {
    let mut branches = Vec::new();
    match &entry.settlement.law {
        Law::Complement { full, .. } => {
            branches.push((Resolution::Determined(Q::zero()), RuleBasisTag::Nominal));
            if !full.is_zero() {
                branches.push((Resolution::Determined(full.clone()), RuleBasisTag::Nominal));
            }
        }
        Law::Premium { measured, .. } => {
            branches.push((Resolution::Determined(Q::zero()), RuleBasisTag::Nominal));
            if let Some(upper) = &measured.upper {
                if !upper.is_zero() {
                    branches.push((Resolution::Determined(upper.clone()), RuleBasisTag::Nominal));
                }
            }
        }
        Law::Exchange(_) => branches.push((Resolution::Pending, RuleBasisTag::Nominal)),
    }
    if entry.admits_void_refund {
        branches.push((Resolution::VoidRefund, RuleBasisTag::VoidRefund));
    }
    branches
}

#[cfg(test)]
mod basket_tests {
    use super::*;
    use proposer::bracket::{solve_tier1_bracket, BookLevel, InstrumentBook};

    #[test]
    fn compact_closure_retains_exact_order_and_every_partial_outage() {
        let (scoped, _, _) = crate::outcome::tests::decision::one_take(10);
        let claim = &scoped.menus[0].domain.claims[0];
        let mut claims = vec![claim.clone(); 7];
        claims[3].admits_void_refund = false;
        let high = Some(Resolution::Determined(Q::one()));
        let low = Some(Resolution::Determined(Q::zero()));
        let mut rows = vec![vec![high.clone(); claims.len()], vec![low; claims.len()]];
        let mut partial = rows[0].clone();
        partial[0] = Some(Resolution::VoidRefund);
        rows.push(partial);
        rows.push(rows[0].clone());
        let factor = ScopeFactor::Rows {
            claims: (0..claims.len()).collect(), rows: rows.clone(), observation: true,
        };
        let domain = WorldDomain::compile(claims.clone(), &[factor], &[]).unwrap();
        let mut cold = Vec::new();
        for row in rows {
            if !cold.contains(&row) {
                cold.push(row);
            }
        }
        for (j, member) in claims.iter().enumerate() {
            if member.admits_void_refund {
                for prior in 0..cold.len() {
                    let mut variant = cold[prior].clone();
                    variant[j] = Some(Resolution::VoidRefund);
                    if !cold.contains(&variant) {
                        cold.push(variant);
                    }
                }
            }
        }
        assert_eq!(domain.mdd.model_count(), Some(128));
        let mdd_rows = domain.mdd.enumerate();
        assert_eq!(mdd_rows.len(), cold.len());
        let cold_set: BTreeSet<Vec<(Resolution, RuleBasisTag)>> = cold
            .into_iter()
            .map(|row| {
                row.into_iter()
                    .map(|val| {
                        let res = val.expect("determined");
                        let tag = if res == Resolution::VoidRefund {
                            RuleBasisTag::VoidRefund
                        } else {
                            RuleBasisTag::Nominal
                        };
                        (res, tag)
                    })
                    .collect()
            })
            .collect();
        let mdd_set: BTreeSet<Vec<(Resolution, RuleBasisTag)>> = mdd_rows
            .into_iter()
            .map(|row| {
                row.into_iter()
                    .map(|sym| domain.mdd.outcomes()[sym].clone())
                    .collect()
            })
            .collect();
        assert!(mdd_set == cold_set, "ROMDD must represent every single partial outage exactly");
    }

    #[test]
    fn twenty_claim_voidable_event_compiles_in_romdd_without_exponential_blowup() {
        // Adversarial OOM-kill control (`CONSTITUTION.md` §4.2, §10):
        // A 20-claim mutually-exclusive event where every claim admits `VoidRefund` has
        // `21` nominal seeds (one winner each + all-zero) and `11,534,336` void-closed worlds
        // (`20 * 2^19 + 2^20 = 11,534,336`, previously a 73.8 GB OOM in `table.void(col)`).
        // With `WorldMdd`, compilation finishes in milliseconds with O(N) DAG nodes and
        // `minimize_linear` finds the exact worst multi-void world over all 11.53M worlds!
        let (scoped, _, _) = crate::outcome::tests::decision::one_take(10);
        let mut template = scoped.menus[0].domain.claims[0].clone();
        template.admits_void_refund = true;
        let n = 20usize;
        let claims = vec![template; n];
        let mut rows = Vec::with_capacity(n + 1);
        for winner in 0..n {
            let mut r = vec![Some(Resolution::Determined(Q::zero())); n];
            r[winner] = Some(Resolution::Determined(Q::one()));
            rows.push(r);
        }
        rows.push(vec![Some(Resolution::Determined(Q::zero())); n]);
        let factor = ScopeFactor::Rows {
            claims: (0..n).collect(),
            rows,
            observation: false,
        };
        let t0 = std::time::Instant::now();
        let domain = WorldDomain::compile(claims, &[factor], &[]).unwrap();
        let elapsed = t0.elapsed();
        assert!(
            elapsed < std::time::Duration::from_millis(500),
            "20-claim voidable ROMDD compile must stay sub-second (took {elapsed:?})"
        );
        // Exact model count: 20 * 2^19 (winner stays 1, others in {0, Void}) + 2^20 (all in {0, Void})
        assert_eq!(domain.mdd.model_count(), Some(11_534_336));
        assert!(
            domain.mdd.node_count() < 200,
            "ROMDD must stay O(N) compact (got {} nodes)",
            domain.mdd.node_count()
        );
        assert!(
            domain.worlds.len() < 1_000,
            "explicit basis worlds must stay polynomial (got {})",
            domain.worlds.len()
        );
        // Exact O(|nodes|) DP minimization over all 11,534,336 worlds:
        // Suppose claims 0..5 lose -3 on VoidRefund (vs 0 nominal), while claims 5..20 lose -1
        // on nominal 0 (vs 0 on VoidRefund). The unique global worst world voids 0..5 and leaves
        // 5..20 at nominal 0 (total = -15 - 15 = -30), found directly without enumeration!
        let mut payoffs: Vec<BTreeMap<usize, Q>> = Vec::with_capacity(n);
        let neg3 = Q::from_u64(3).neg();
        let neg1 = Q::one().neg();
        for c in 0..n {
            let mut map = BTreeMap::new();
            for (sym, (res, _)) in domain.mdd.outcomes().iter().enumerate() {
                let v = match res {
                    Resolution::VoidRefund => {
                        if c < 5 {
                            neg3.clone()
                        } else {
                            Q::zero()
                        }
                    }
                    Resolution::Determined(val) if val.is_zero() => {
                        if c < 5 {
                            Q::zero()
                        } else {
                            neg1.clone()
                        }
                    }
                    Resolution::Determined(_) | Resolution::Pending => Q::one(),
                };
                map.insert(sym, v);
            }
            payoffs.push(map);
        }
        let (min_val, witness) = domain
            .mdd
            .minimize_linear(&payoffs)
            .expect("minimum over 11.53M worlds");
        assert!(min_val == Q::from_u64(30).neg());
        assert_eq!(witness.len(), n);
        for (c, &sym) in witness.iter().enumerate() {
            if c < 5 {
                assert!(domain.mdd.outcomes()[sym].0 == Resolution::VoidRefund);
            } else {
                assert!(domain.mdd.outcomes()[sym].0 == Resolution::Determined(Q::zero()));
            }
        }
        // Existential projection onto 2 active claims yields at most 8 exact worlds (3^2 - {1,1}).
        let projected = domain.mdd.project(&[2, 7]);
        assert_eq!(projected.model_count(), Some(8));
    }

    #[test]
    fn eighty_claim_paired_voidable_event_compiles_without_oom_and_minimizes_exact() {
        // Exact live probe-2 OOM shape: 80 voidable claims with 41 seeds (all-zero + 40 paired
        // non-adjacent outcomes `(i, i + 40)`), which previously exploded to 51.8M MDD nodes (45 GB).
        let (scoped, _, _) = crate::outcome::tests::decision::one_take(10);
        let mut template = scoped.menus[0].domain.claims[0].clone();
        template.admits_void_refund = true;
        let pairs = 40usize;
        let n = pairs * 2;
        let claims = vec![template; n];
        let mut rows: Vec<Vec<Option<Resolution>>> = Vec::with_capacity(pairs + 1);
        rows.push(vec![Some(Resolution::Determined(Q::zero())); n]);
        for p in 0..pairs {
            let mut row = vec![Some(Resolution::Determined(Q::zero())); n];
            row[p] = Some(Resolution::Determined(Q::one()));
            row[p + pairs] = Some(Resolution::Determined(Q::one()));
            rows.push(row);
        }
        let factors = vec![ScopeFactor::Rows {
            claims: (0..n).collect(),
            rows,
            observation: false,
        }];
        let domain = WorldDomain::compile(claims, &factors, &[]).expect("80-claim paired compile");
        assert!(
            domain.mdd.node_count() < 5_000,
            "symbolic void closure must avoid 51.8M node blowup, got {} nodes",
            domain.mdd.node_count()
        );
        // Exact linear minimization: claim 0 costs -10 on 1 and -4 on VoidRefund; claim 40 costs -7
        // on 1 and -2 on VoidRefund; claims 1..4 cost -3 on VoidRefund, +1 on 0/1; rest 0 on 0/Void.
        let mut payoffs: Vec<BTreeMap<mdd::Symbol, Q>> = Vec::with_capacity(n);
        for c in 0..n {
            let mut map = BTreeMap::new();
            for (sym, (res, _)) in domain.mdd.outcomes().iter().enumerate() {
                let v = match res {
                    Resolution::VoidRefund => {
                        if c == 0 {
                            Q::from_u64(4).neg()
                        } else if c == pairs {
                            Q::from_u64(2).neg()
                        } else if (1..4).contains(&c) {
                            Q::from_u64(3).neg()
                        } else {
                            Q::zero()
                        }
                    }
                    Resolution::Determined(q) if q == &Q::one() => {
                        if c == 0 {
                            Q::from_u64(10).neg()
                        } else if c == pairs {
                            Q::from_u64(7).neg()
                        } else {
                            Q::from_u64(5)
                        }
                    }
                    Resolution::Determined(_) | Resolution::Pending => {
                        if (1..4).contains(&c) {
                            Q::one()
                        } else {
                            Q::zero()
                        }
                    }
                };
                map.insert(sym, v);
            }
            payoffs.push(map);
        }
        // Optimal world picks seed p=0 (claims 0 and 40 both = 1 -> -10 + -7 = -17) and voids
        // claims 1, 2, 3 (-3 * 3 = -9) for exact minimum -26.
        let (min_val, witness) = domain
            .mdd
            .minimize_linear(&payoffs)
            .expect("exact minimum over 80 paired voidable claims");
        assert!(min_val == Q::from_u64(26).neg(), "expected -26 over 80 paired voidable claims");
        assert_eq!(witness.len(), n);
        assert!(domain.mdd.outcomes()[witness[0]].0 == Resolution::Determined(Q::one()));
        assert!(domain.mdd.outcomes()[witness[pairs]].0 == Resolution::Determined(Q::one()));
        for &sym in &witness[1..4] {
            assert!(domain.mdd.outcomes()[sym].0 == Resolution::VoidRefund);
        }
        // Projection onto coupled pair (0, 40): nominal seeds are {(0,0), (1,1)} -> with voiding
        // on both coordinates: {(0,0),(0,V),(V,0),(V,V),(1,1),(1,V),(V,1)} = 7 exact worlds!
        let projected = domain.mdd.project(&[0, pairs]);
        assert_eq!(projected.model_count(), Some(7));
    }

    #[test]
    fn recorded_claim_rebinds_basis_only_to_its_same_eligible_roster() {
        let (scoped, _, leg) = crate::outcome::tests::decision::one_take(10);
        let domain = &scoped.menus[0].domain;
        let cache = WorldCache::default();
        let bind = || cache.compile(domain.claims.clone(), &[], &[]).unwrap();
        let first = bind();
        let roster = |sell| vec![(leg.origin.clone(), leg.listing.clone(), String::new(), true, sell)];
        let prior = first.basket(roster(false));
        let rows: Vec<_> = domain.worlds.iter().filter_map(|w| match &w.resolutions[0] {
            Resolution::Determined(q) => Some(vec![q.clone()]),
            Resolution::VoidRefund | Resolution::Pending => None,
        }).collect();
        let book = |quantity| InstrumentBook::new(vec![
            BookLevel::new(leg.limit.clone(), quantity, Q::zero()).unwrap()
        ], vec![]);
        let old = prior.basis.solve(&[book(leg.quantity.clone())], &rows, &[], None).unwrap();
        assert!(old.simplex_pivots > 0);
        let weak = Arc::downgrade(&prior);
        drop(prior);
        drop(first);
        let next = bind();
        let rebound = next.basket(roster(false));
        let prior = weak.upgrade().expect("a menu reader is not required for reuse");
        assert!(Arc::ptr_eq(&prior, &rebound));
        let changed = [book(leg.quantity.add(&leg.quantity))];
        let warm = rebound.basis.solve(&changed, &rows, &[], None).unwrap();
        let cold = solve_tier1_bracket(&changed, &rows, &[], None).unwrap();
        assert_eq!(warm.simplex_pivots, 0);
        assert!(warm.primal == cold.primal && warm.dual == cold.dual);
        assert!(!Arc::ptr_eq(&prior, &next.basket(roster(true))));
        let replacement = WorldDomain::compile(domain.claims.clone(), &[], &[]).unwrap();
        assert!(!Arc::ptr_eq(&prior, &replacement.basket(roster(false))));
    }

    #[test]
    fn certified_unary_semantic_wall_lowers_into_gamma_factor_while_inferred_wall_stays_in_k() {
        use exact::amount::ScalarExpr as E;
        use reading::formula::{Bindings, Clock, Flow, FlowKey, Graph, Program, Requirement};
        use reading::semantic::determination::{port_name, Port};
        use reading::semantic::egraph::{
            Allowed, ClaimKey, ClauseId, CoordSpan, CredalAlternative, CredalEGraph, HyperEdge,
            HyperEdgeKind, Layer, NormativeOutcome, Stratum, WallAuthority,
        };
        use reading::semantic::graph::ByteSpan;

        let (scoped, _, _) = crate::outcome::tests::decision::one_take(10);
        let claim = scoped.menus[0].domain.claims[0].clone();
        let ck = ClaimKey {
            registry: String::from_utf8(claim.listing.0.clone()).expect("utf8 reg"),
            code: String::from_utf8(claim.listing.1.clone()).expect("utf8 code"),
        };
        let layer = Layer::new("L-WALL");
        let span = ByteSpan::new(0, 6).expect("span");
        let obs = CoordSpan::new(layer.clone(), span).expect("coord");
        let clause = ClauseId::new(layer, span).expect("clause");

        // Program pays 1 iff underlying >= -5 (on unrestricted real line: {0, 1}; on x0 >= 0: {1} only!).
        let stated = E::Input { name: port_name(Port::Stated) };
        let neg5 = E::Const { value: Q::from_u64(5).neg() };
        let cond = E::IfLe {
            a: Box::new(neg5),
            b: Box::new(stated),
            when_le: Box::new(E::Const { value: Q::one() }),
            otherwise: Box::new(E::Const { value: Q::zero() }),
        };
        let doc = reading::corpus::Document::field(b"layer", b"terms", Arc::from(b"payoff".as_slice())).unwrap();
        let ev = vec![doc.passage(0..6).unwrap().into()];
        let graph = Graph {
            requirements: vec![Requirement {
                obligation: "pay".into(),
                when: cond.clone(),
                evidence: ev.clone(),
            }],
            flows: vec![Flow {
                key: FlowKey {
                    obligation: "pay".into(),
                    asset: (b"currency".to_vec(), b"USD".to_vec()),
                    observation: Clock::Event("settle".into()),
                    due: Clock::Event("settle".into()),
                },
                when: cond,
                amount: E::Const { value: Q::one() },
                evidence: ev,
            }],
        };
        let prog = Program::new(graph);
        let non_neg = E::IfLe {
            a: Box::new(E::Const { value: Q::zero() }),
            b: Box::new(E::Input { name: "x0".into() }),
            when_le: Box::new(E::Const { value: Q::one() }),
            otherwise: Box::new(E::Const { value: Q::zero() }),
        };
        let reading_edge = HyperEdge {
            id: "E-0".into(),
            stratum: Stratum::NormativeConsequence,
            kind: HyperEdgeKind::NormativeReading {
                claim: ck,
                construction: None,
                basis: Some(WallAuthority::Compiled {
                    compiler: "test".into(),
                    evidence: vec!["ev".into()],
                }),
                coords: vec![obs.clone()],
                alternatives: Arc::from([CredalAlternative {
                    label: "pay".into(),
                    weight: Q::one(),
                    program: prog,
                }]),
            },
        };

        // Positive control: certified VenueEnforced `x0 >= 0` lowers directly through
        // `CredalEGraph::lower_joint_relation -> out.factors -> WorldDomain::compile`, eliminating
        // `Determined(0)` from `Γ` while preserving `Determined(1)`.
        let mut cert_graph = CredalEGraph::default();
        cert_graph
            .apply_clause_delta(
                clause.clone(),
                vec![
                    reading_edge.clone(),
                    HyperEdge {
                        id: "W-CERT".into(),
                        stratum: Stratum::CorpusDeclaration,
                        kind: HyperEdgeKind::SemanticWall {
                            coords: vec![obs.clone()],
                            predicate: non_neg.clone(),
                            authority: WallAuthority::VenueEnforced {
                                source: "venue:non_negative".into(),
                            },
                        },
                    },
                ],
            )
            .expect("insert certified unary wall");
        let rel = cert_graph
            .lower_joint_relation(&[], &Bindings::new())
            .expect("lower certified unary wall");
        assert_eq!(rel.factors.len(), 1, "narrowing certified unary wall must lower into out.factors");
        let scope_factors: Vec<ScopeFactor> = rel
            .factors
            .iter()
            .map(|f| match &f.allowed {
                Allowed::Rows(rows) => ScopeFactor::Rows {
                    claims: vec![0],
                    rows: rows
                        .iter()
                        .map(|r| {
                            vec![match &r[0] {
                                NormativeOutcome::Cash(q) => Some(Resolution::Determined(q.clone())),
                                NormativeOutcome::Void => Some(Resolution::VoidRefund),
                                NormativeOutcome::Review | NormativeOutcome::Undefined => None,
                            }]
                        })
                        .collect(),
                    observation: f.observation.is_some(),
                },
                Allowed::Function { .. } => panic!("expected row factor"),
            })
            .collect();
        let domain = WorldDomain::compile(vec![claim], &scope_factors, &[])
            .expect("certified wall factor compiles");
        assert!(
            domain.worlds.iter().all(|w| w.resolutions[0] != Resolution::Determined(Q::zero())),
            "certified non_negative wall must exclude impossible 0-payout world from Γ"
        );
        assert!(
            domain.worlds.iter().any(|w| w.resolutions[0] == Resolution::Determined(Q::one())),
            "admissible 1-payout world must remain in Γ"
        );

        // Adversarial control: an Inferred unary wall MUST NEVER lower into `out.factors` (`Γ`);
        // it remains strictly in `out.credal_walls` (`K`).
        let mut inf_graph = CredalEGraph::default();
        inf_graph
            .apply_clause_delta(
                clause,
                vec![
                    reading_edge,
                    HyperEdge {
                        id: "W-INF".into(),
                        stratum: Stratum::NormativeConsequence,
                        kind: HyperEdgeKind::SemanticWall {
                            coords: vec![obs],
                            predicate: non_neg,
                            authority: WallAuthority::Inferred {
                                reader_version: "v1".into(),
                                kind: "inferred".into(),
                                pairs: 100,
                                disagreements: 0,
                            },
                        },
                    },
                ],
            )
            .expect("insert inferred unary wall");
        let inf_rel = inf_graph
            .lower_joint_relation(&[], &Bindings::new())
            .expect("lower inferred unary wall");
        assert!(inf_rel.factors.is_empty(), "inferred unary wall must NEVER enter Γ (out.factors)");
        assert_eq!(inf_rel.credal_walls.len(), 1, "inferred unary wall must stay in out.credal_walls (K)");
    }

    #[test]
    fn multi_factor_voidable_scope_with_binary_wall_defers_void_basis_without_cartesian_oom() {
        // Two 20-claim voidable observation ladders (21 seed rows each; pre-join `add_void_basis`
        // would expand each to 442 rows -> 195k+ Cartesian pairs before pruning!) joined by a
        // binary ordering wall factor (`ladder_a >= ladder_b`, 231 admissible pairs).
        // Deferring unshared void closure until after greedy overlap-first join keeps memory
        // polynomial and finishes in milliseconds while preserving exact `WorldMdd` closure.
        let (scoped, _, _) = crate::outcome::tests::decision::one_take(10);
        let template = scoped.menus[0].domain.claims[0].clone();
        let side = 20usize;
        let total = 2 * side;
        let claims: Vec<ClaimEntry> = (0..total)
            .map(|i| {
                let mut c = template.clone();
                c.listing = (b"polymarket-us market".to_vec(), format!("TOUCH-{i:02}").into_bytes());
                c.admits_void_refund = true;
                c
            })
            .collect();
        let ladder_row = |k: usize| -> Vec<Option<Resolution>> {
            (0..side)
                .map(|j| {
                    Some(Resolution::Determined(if j < k {
                        Q::one()
                    } else {
                        Q::zero()
                    }))
                })
                .collect()
        };
        let rows_a: Vec<Vec<Option<Resolution>>> = (0..=side).map(ladder_row).collect();
        let rows_b: Vec<Vec<Option<Resolution>>> = (0..=side).map(ladder_row).collect();
        let mut wall_rows = Vec::new();
        for ka in 0..=side {
            for kb in 0..=ka {
                let mut r = ladder_row(ka);
                r.extend(ladder_row(kb));
                wall_rows.push(r);
            }
        }
        // Deliberately place the two disjoint ladders BEFORE the coupling binary-wall factor
        // to prove greedy overlap-first join + deferred void closure prevents Cartesian blowup.
        let factors = vec![
            ScopeFactor::Rows {
                claims: (0..side).collect(),
                rows: rows_a,
                observation: true,
            },
            ScopeFactor::Rows {
                claims: (side..total).collect(),
                rows: rows_b,
                observation: true,
            },
            ScopeFactor::Rows {
                claims: (0..total).collect(),
                rows: wall_rows,
                observation: false,
            },
        ];
        let started = std::time::Instant::now();
        let domain = WorldDomain::compile(claims, &factors, &[])
            .expect("multi-factor voidable scope must compile without Cartesian OOM");
        let elapsed = started.elapsed();
        assert!(
            elapsed < std::time::Duration::from_secs(2),
            "40-claim multi-factor voidable join took {elapsed:?} (expected < 2s)"
        );
        // 231 joined seed pairs * (1 + 40 single-claim flips + 1 all-void) = <= 9,702 worlds
        // (vs 442 * 442 = 195,364 intermediate Cartesian rows before this fix!).
        assert!(
            domain.worlds.len() < 12_000,
            "deferred post-join void basis must stay polynomial (< 12,000), got {}",
            domain.worlds.len()
        );
        // Exact ROMDD must forbid every `(a=0, b=1)` world at matching strike `j` while admitting
        // `(a=1, b=0)` and `VoidRefund`.
        let mut bad = vec![Resolution::Determined(Q::zero()); total];
        bad[side] = Resolution::Determined(Q::one());
        let bad_q: Vec<Option<&Resolution>> = bad.iter().map(Some).collect();
        assert!(
            !domain.mdd.admits_resolutions(&bad_q),
            "binary ordering wall must forbid (a_0=0, b_0=1) in exact ROMDD"
        );
        let mut ok_void = vec![Resolution::Determined(Q::zero()); total];
        ok_void[0] = Resolution::VoidRefund;
        ok_void[side] = Resolution::Determined(Q::one());
        let ok_q: Vec<Option<&Resolution>> = ok_void.iter().map(Some).collect();
        assert!(
            domain.mdd.admits_resolutions(&ok_q),
            "exact ROMDD must preserve VoidRefund closure on a_0"
        );
    }

    #[test]
    fn seven_hundred_thirty_claim_304_seed_voidable_event_stays_compact_without_10gb_oom() {
        // Direct live-shaped probe-2 OOM control (`3001e13bb431` 02:58 UTC):
        // `claims=730, seeds=304, voidable=730` previously expanded `add_void_basis` into
        // `304 * 730 = 221,920` full 730-element `WorldPoint`s (~10.4 GB for ONE scope, 33 GB
        // across 4 scopes -> 74 GB OOM-kill!). Linear `O(|seeds| + N * |distinct_outcomes|)` basis
        // keeps `worlds.len() <= 2,000` (~80 MB) while `WorldGrid::mdd` preserves exact 2^730 closure.
        let (scoped, _, _) = crate::outcome::tests::decision::one_take(10);
        let mut template = scoped.menus[0].domain.claims[0].clone();
        template.admits_void_refund = true;
        let n = 730usize;
        let seeds = 304usize;
        let claims = vec![template; n];
        let mut rows = Vec::with_capacity(seeds);
        for s in 0..seeds {
            let cutoff = (s * n) / seeds;
            let r: Vec<Option<Resolution>> = (0..n)
                .map(|j| {
                    Some(Resolution::Determined(if j < cutoff {
                        Q::one()
                    } else {
                        Q::zero()
                    }))
                })
                .collect();
            rows.push(r);
        }
        let factor = ScopeFactor::Rows {
            claims: (0..n).collect(),
            rows,
            observation: true,
        };
        let started = std::time::Instant::now();
        let domain = WorldDomain::compile(claims, &[factor], &[])
            .expect("730-claim 304-seed voidable event must compile without 10 GB OOM");
        let elapsed = started.elapsed();
        assert!(
            elapsed < std::time::Duration::from_secs(2),
            "730-claim 304-seed voidable compile took {elapsed:?} (expected < 2s)"
        );
        // 304 seeds + at most 2 single-void flips per claim (<= 1,460) + 1 all-void <= 1,765 worlds
        // (vs 221,920 worlds / 10.4 GB before!).
        assert!(
            domain.worlds.len() <= 2_000,
            "730-claim voidable basis must stay O(|seeds| + 2*N) (<= 2,000), got {}",
            domain.worlds.len()
        );
        // Simultaneous all-void world must be present (preserves `cover.rs` `refund_bound`).
        assert!(
            domain
                .worlds
                .iter()
                .any(|w| w.resolutions.iter().all(|r| *r == Resolution::VoidRefund)),
            "simultaneous all-void world must remain in domain.worlds"
        );
        // Exact symbolic ROMDD still admits arbitrary multi-claim void subsets across all 730 claims.
        let mut partial_void = vec![Resolution::Determined(Q::zero()); n];
        partial_void[0] = Resolution::VoidRefund;
        partial_void[365] = Resolution::VoidRefund;
        partial_void[729] = Resolution::VoidRefund;
        let pv_q: Vec<Option<&Resolution>> = partial_void.iter().map(Some).collect();
        assert!(
            domain.compact_void_basis,
            "730-claim voidable scope must mark compact_void_basis=true so production solvency runs ROMDD"
        );
        assert!(
            domain.mdd.admits_resolutions(&pv_q),
            "ROMDD must admit arbitrary multi-claim void subsets over all 730 claims"
        );
        // Verify `minimize_linear_sparse` catches an exact partial-void worst case (`c_0=Void,
        // c_1=0`) across all 2^730 worlds in milliseconds without materializing void subsets.
        let mut active_payoffs: BTreeMap<usize, Vec<Q>> = BTreeMap::new();
        let outcomes = domain.mdd.outcomes();
        let q_i64 = |v: i64| -> Q {
            if v < 0 {
                Q::from_u64(v.unsigned_abs()).neg()
            } else {
                Q::from_u64(v.unsigned_abs())
            }
        };
        let table_for = |pay_one: i64, pay_zero: i64, pay_void: i64| -> Vec<Q> {
            outcomes
                .iter()
                .map(|(res, _)| match res {
                    Resolution::Determined(v) if *v == Q::one() => q_i64(pay_one),
                    Resolution::Determined(_) => q_i64(pay_zero),
                    Resolution::VoidRefund => q_i64(pay_void),
                    Resolution::Pending => Q::zero(),
                })
                .collect()
        };
        // Claim 0 pays -10 on VoidRefund, +5 on 1, +2 on 0; Claim 1 pays -10 on 0, +5 on 1, 0 on Void.
        // Every seed row with c_0=1 has c_1=1 (except cutoff=1 where c_0=1, c_1=0); flipping c_0 to
        // VoidRefund while c_1=0 hits -20.
        active_payoffs.insert(0, table_for(5, 2, -10));
        active_payoffs.insert(1, table_for(5, -10, 0));
        let (min_val, witness) = domain
            .mdd
            .minimize_linear_sparse(&active_payoffs)
            .expect("sparse ROMDD minimization must succeed");
        assert!(min_val == q_i64(-20), "sparse ROMDD min must be -20");
        assert!(
            outcomes[witness[0]].0 == Resolution::VoidRefund,
            "witness[0] must be VoidRefund"
        );
        assert!(
            outcomes[witness[1]].0 == Resolution::Determined(Q::zero()),
            "witness[1] must be 0"
        );
    }

    #[test]
    fn with_measured_outcomes_preserves_symbolic_void_closure_on_compact_scope() {
        use exact::certificate::UnderlyingDomain;
        use exact::name::{Agreement, Scoped};
        use exact::num::PosQ;
        use exact::payout::measured::Shape;
        use view::terms::{MeasuredAward, PaysOn};

        let (scoped, _, _) = crate::outcome::tests::decision::one_take(10);
        let template = scoped.menus[0].domain.claims[0].clone();
        let n = 12usize;
        let shape = Shape {
            below_slope: Q::zero(),
            below: Q::zero(),
            at_knot: Q::zero(),
            above: Q::zero(),
            above_slope: Q::one(),
        };
        let award = MeasuredAward {
            pays_on: PaysOn::Determination(Agreement::of(Scoped::of(b"kalshi", b"M0"))),
            domain: UnderlyingDomain::NonNegative,
            upper: Some(Q::from_u64(100)),
            normal: shape.bind(&Q::zero(), &PosQ::one(), &PosQ::one()),
            payment_business_days: None,
            delayed: None,
            determination: None,
            further: Vec::new(),
        };
        let mut claims = Vec::with_capacity(n);
        for i in 0..n {
            let listing = (b"kalshi market".to_vec(), format!("M{i}").into_bytes());
            let mut c = template.clone();
            c.origin = "kalshi".to_owned();
            c.listing = listing.clone();
            c.admits_void_refund = true;
            c.settlement = Arc::new(reading::outcome::Settlement {
                listing,
                origin: "kalshi".to_owned(),
                term_id: format!("kalshi.m{i}"),
                law: reading::outcome::Law::Premium {
                    multiplier: Q::one(),
                    measured: Box::new(award.clone()),
                },
                quotation_multiplier: Some(Q::one()),
                ..(*template.settlement).clone()
            });
            claims.push(c);
        }
        let rows = vec![
            vec![Some(Resolution::Determined(Q::zero())); n],
            vec![Some(Resolution::Determined(Q::from_u64(100))); n],
        ];
        let factor = ScopeFactor::Rows {
            claims: (0..n).collect(),
            rows,
            observation: true,
        };
        let compiled = WorldDomain::compile(claims, &[factor], &[])
            .expect("12-claim sloped voidable scope compiles");
        assert!(compiled.compact_void_basis);
        let mut extra = BTreeMap::new();
        extra.insert(0usize, vec![Q::from_u64(50)]);
        let refined = compiled
            .with_measured_outcomes(&extra)
            .expect("with_measured_outcomes succeeds");
        assert!(refined.compact_void_basis);
        assert!(
            refined.mdd.has_symbolic_voids(),
            "with_measured_outcomes must re-apply mdd.add_void(i) on voidable claims"
        );
        // Check a multi-claim partial-void world on the newly added milestone `50` that is NOT in
        // compact `refined.worlds` (c_0 = 50, c_1 = VoidRefund, c_2 = VoidRefund, others = 50).
        let mut pv = vec![Resolution::Determined(Q::from_u64(50)); n];
        pv[1] = Resolution::VoidRefund;
        pv[2] = Resolution::VoidRefund;
        let pv_q: Vec<Option<&Resolution>> = pv.iter().map(Some).collect();
        assert!(
            refined.mdd.admits_resolutions(&pv_q),
            "refined ROMDD must retain full symbolic 2^N void closure over newly added milestones"
        );
    }

    #[test]
    fn world_mdd_from_rows_602_claim_302_seed_builds_without_orphan_explosion() {
        // Matches live probe-2 S1 `world_closure claims=602 seeds=302` that previously created
        // 181,373 ROMDD nodes via per-row chain + union_nodes. Sorted-slice bottom-up build must
        // produce zero orphan nodes (<= 2,500 nodes) in < 100 ms with exact model count & admits.
        let n_claims = 602usize;
        let n_seeds = 302usize;
        let outcomes = vec![
            (Resolution::Determined(Q::zero()), RuleBasisTag::Nominal),
            (Resolution::Determined(Q::one()), RuleBasisTag::Nominal),
        ];
        let mut rows: Vec<Vec<usize>> = Vec::with_capacity(n_seeds);
        rows.push(vec![0usize; n_claims]);
        for k in 0..(n_seeds - 1) {
            let mut row = vec![0usize; n_claims];
            row[k * 2] = 1;
            rows.push(row);
        }
        let t0 = std::time::Instant::now();
        let mdd = mdd::WorldMdd::from_rows(n_claims, outcomes, &rows);
        let elapsed = t0.elapsed();
        assert_eq!(
            mdd.model_count(),
            Some(u128::try_from(n_seeds).unwrap()),
            "602-claim / 302-seed ROMDD must preserve exact model count"
        );
        assert!(
            mdd.node_count() <= 2_500,
            "sorted-slice ROMDD must produce zero orphan nodes (<= 2,500), got {}",
            mdd.node_count()
        );
        assert!(
            elapsed < std::time::Duration::from_millis(200),
            "602-claim / 302-seed WorldMdd::from_rows took {elapsed:?} (expected < 200 ms)"
        );
        let mut check_row = vec![Resolution::Determined(Q::zero()); n_claims];
        check_row[200] = Resolution::Determined(Q::one());
        let q_yes: Vec<Option<&Resolution>> = check_row.iter().map(Some).collect();
        assert!(mdd.admits_resolutions(&q_yes), "seed row k=100 must be admitted");
        check_row[202] = Resolution::Determined(Q::one());
        let q_no: Vec<Option<&Resolution>> = check_row.iter().map(Some).collect();
        assert!(!mdd.admits_resolutions(&q_no), "two-winner row must be rejected");
    }
}
