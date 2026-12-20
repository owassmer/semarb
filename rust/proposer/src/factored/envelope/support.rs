//! Feasibility depends on evidence rows, not on the number of portfolios.
//! Split the row/scope incidence graph including every joint predicate.
//! One common uniform variate couples the resulting local witnesses without
//! taking their Cartesian product. This produces a feasible starting law
//! only. The optimizer and the checker retain the full joint ambiguity set.
use super::*;
use std::collections::{BTreeMap, HashMap};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::sync::{Arc, Mutex, OnceLock, RwLock};

// classified(measured_machine): bound shared screen/feasible cache cardinality across concurrent Milestone B component lanes
const KEYED_CACHE_MAX: usize = 65_536;

// Concurrent shift-invariant content-keyed cache shared across parallel Milestone B component
// lanes without cross-component stealing or wiping. Readers probe under shared `RwLock::read`
// and workers batch-insert new entries on drop so partial work survives interrupts and every
// sibling component retains its warm cache hits across cuts.
struct KeyedCache<T: 'static> {
    home: &'static RwLock<HashMap<u64, Arc<T>>>,
}

impl<T: 'static> KeyedCache<T> {
    fn take(home: &'static RwLock<HashMap<u64, Arc<T>>>) -> Self {
        Self { home }
    }

    fn get(&self, key: u64) -> Option<Arc<T>> {
        match self.home.read() {
            Ok(map) => map.get(&key).cloned(),
            Err(_) => None,
        }
    }

    fn finish(&mut self) {}

    fn batch(&self) -> KeyedBatch<'_, T> {
        KeyedBatch {
            cache: self,
            added: Vec::new(),
        }
    }
}

struct KeyedBatch<'a, T: 'static> {
    cache: &'a KeyedCache<T>,
    added: Vec<(u64, T)>,
}

impl<T: 'static> KeyedBatch<'_, T> {
    fn touch(&mut self, _key: u64) {}

    fn insert(&mut self, key: u64, value: T) {
        self.added.push((key, value));
    }
}

impl<T: 'static> Drop for KeyedBatch<'_, T> {
    fn drop(&mut self) {
        if self.added.is_empty() {
            return;
        }
        if let Ok(mut map) = self.cache.home.write() {
            if map.len() > KEYED_CACHE_MAX || self.added.len() > KEYED_CACHE_MAX - map.len() {
                map.clear();
            }
            for (k, v) in self.added.drain(..) {
                map.insert(k, Arc::new(v));
            }
        }
    }
}

fn hash_q<H: Hasher>(q: &Q, state: &mut H) {
    match q {
        Q::Zero => false.hash(state),
        Q::Of { sign, size } => {
            true.hash(state);
            matches!(sign, exact::num::Sign::Pos).hash(state);
            for mag in [size.numer().as_mag(), size.denom().as_mag()] {
                mag.limb_len().hash(state);
                for i in 0..mag.limb_len() {
                    mag.limb_at(i).hash(state);
                }
            }
        }
    }
}

fn hash_domain<H: Hasher>(d: &FactoredDomain, state: &mut H) {
    d.columns.hash(state);
    hash_q(&d.free_wealth, state);
    d.bounds.len().hash(state);
    for b in &d.bounds {
        hash_q(b, state);
    }
    d.scopes.len().hash(state);
    for scope in &d.scopes {
        scope.worlds.hash(state);
        scope.base.len().hash(state);
        for v in &scope.base {
            hash_q(v, state);
        }
        scope.continuation.len().hash(state);
        for v in &scope.continuation {
            hash_q(v, state);
        }
        scope.legs.len().hash(state);
        for leg in &scope.legs {
            leg.column.hash(state);
            leg.cash.len().hash(state);
            for c in &leg.cash {
                hash_q(c, state);
            }
        }
        scope.terms.len().hash(state);
        for t in &scope.terms {
            t.row.hash(state);
            t.world.hash(state);
            t.legs.hash(state);
            hash_q(&t.coefficient, state);
        }
    }
    d.atoms.len().hash(state);
    for atom in &d.atoms {
        atom.row.hash(state);
        hash_q(&atom.coefficient, state);
        atom.tests.len().hash(state);
        for test in &atom.tests {
            test.scope.hash(state);
            test.worlds.hash(state);
        }
    }
}

fn screen_key(model: &FactoredDomain, can_buy: &[bool], can_sell: &[bool]) -> u64 {
    let mut h = DefaultHasher::new();
    hash_domain(model, &mut h);
    can_buy.hash(&mut h);
    can_sell.hash(&mut h);
    h.finish()
}

fn feasible_key(model: &FactoredDomain) -> u64 {
    let mut h = DefaultHasher::new();
    hash_domain(model, &mut h);
    h.finish()
}

struct Screen {
    model: FactoredDomain,
    can_buy: Vec<bool>,
    can_sell: Vec<bool>,
    scale: Q,
    witness: Option<Support>,
}
static SCREENS: OnceLock<RwLock<HashMap<u64, Arc<Screen>>>> = OnceLock::new();

struct FeasibleEntry {
    model: FactoredDomain,
    support: Option<Support>,
}
static FEASIBLE: OnceLock<RwLock<HashMap<u64, Arc<FeasibleEntry>>>> = OnceLock::new();

#[derive(Default)]
struct Component {
    scopes: Vec<usize>,
    rows: Vec<usize>,
    atoms: Vec<usize>,
}

pub(super) fn root(parent: &mut [usize], mut i: usize) -> usize {
    while parent[i] != i {
        parent[i] = parent[parent[i]];
        i = parent[i];
    }
    i
}

fn components(d: &FactoredDomain, funding: Option<&SparseMatrix>) -> Vec<Component> {
    let n = d.scopes.len();
    let mut parent: Vec<_> = (0..n + d.bounds.len()).collect();
    let mut join = |scope, row| {
        let s = root(&mut parent, scope);
        let r = root(&mut parent, n + row);
        parent[r] = s;
    };
    for (s, scope) in d.scopes.iter().enumerate() {
        for term in &scope.terms {
            join(s, term.row);
        }
    }
    for atom in &d.atoms {
        for test in &atom.tests {
            join(test.scope, atom.row);
        }
    }
    if let Some(matrix) = funding {
        // Every nonnegative resource row can be relaxed for an upper
        // bound: deleting a purchase only releases capacity. A signed
        // row can finance another trade, so keep its entire incidence.
        let mut owners = vec![None; d.columns];
        for (s, scope) in d.scopes.iter().enumerate() {
            for leg in &scope.legs {
                let first = *owners[leg.column].get_or_insert(s);
                let a = root(&mut parent, first);
                let b = root(&mut parent, s);
                parent[b] = a;
            }
        }
        let mut signed = vec![false; matrix.rows];
        for e in &matrix.coefficients {
            if e.column < d.columns && e.value.is_negative() {
                signed[e.row] = true;
            }
        }
        let mut first = vec![None; matrix.rows];
        for e in &matrix.coefficients {
            if e.column < d.columns && signed[e.row] {
                if let Some(s) = owners[e.column] {
                    let other = *first[e.row].get_or_insert(s);
                    let a = root(&mut parent, other);
                    let b = root(&mut parent, s);
                    parent[b] = a;
                }
            }
        }
    }
    let mut groups = BTreeMap::<usize, Component>::new();
    for r in 0..d.bounds.len() {
        groups
            .entry(root(&mut parent, n + r))
            .or_default()
            .rows
            .push(r);
    }
    // Scopes absent from all evidence rows may retain the initial contact.
    for s in 0..n {
        let id = root(&mut parent, s);
        if funding.is_some() {
            groups.entry(id).or_default().scopes.push(s);
        } else if let Some(group) = groups.get_mut(&id) {
            group.scopes.push(s);
        }
    }
    for (a, atom) in d.atoms.iter().enumerate() {
        groups
            .entry(root(&mut parent, n + atom.row))
            .or_default()
            .atoms
            .push(a);
    }
    groups.into_values().collect()
}

// A feasible marginal on a disconnected component with constant wealth
// bounds the dual contribution there by zero. Setting its prices to zero
// attains that bound. Keep each whole joint predicate and all held risk.
pub(super) fn restrict_prices(d: &FactoredDomain, hold: &[Q], units: &[Q], multipliers: &mut [Q]) {
    for group in components(d, None) {
        let exposed = group.scopes.iter().any(|&s| {
            let scope = &d.scopes[s];
            scope.base.iter().any(|x| !x.is_zero())
                || scope.continuation.iter().any(|x| !x.is_zero())
                || scope.legs.iter().any(|leg| !hold[leg.column].is_zero() || !units[leg.column].is_zero())
        });
        if !exposed {
            for row in group.rows {
                multipliers[row] = Q::zero();
            }
        }
    }
}

// Propose a subset of a discrete trial. The sign-dependent slopes
// charge each loss at the low-wealth endpoint, each gain at the high
// endpoint. These scores never replace joint funding or certification.
pub(super) fn profitable_subset(
    d: &FactoredDomain, held: &[Q], units: &[Q], dual: &FactoredDual, lo: &Q, hi: &Q,
) -> Result<Option<(Vec<Q>, FactoredDual)>> {
    let mut candidate = units.to_vec();
    let mut priced = dual.clone();
    // Join every appearance of a column, even across separate scopes.
    // This trial is projected. The original signed funding rows are
    // checked together on the restored proposal before publication.
    let incidence = SparseMatrix { rows: 0, columns: d.columns, coefficients: Vec::new() };
    for group in components(d, Some(&incidence)) {
        check_deadline()?;
        if !group.scopes.iter().any(|&s| d.scopes[s].legs.iter().any(|leg| {
            units[leg.column] != held[leg.column]
        })) {
            continue;
        }
        let mut local = group.domain(d);
        local.free_wealth = Q::zero();
        for (scope, &s) in local.scopes.iter_mut().zip(&group.scopes) {
            for (leg, origin) in scope.legs.iter_mut().zip(&d.scopes[s].legs) {
                let delta = units[origin.column].sub(&held[origin.column]);
                for cash in &mut leg.cash {
                    let payoff = cash.mul(&delta);
                    *cash = q_div(&payoff, if payoff.is_negative() { lo } else { hi })?;
                }
            }
        }
        let prices: Vec<_> = group.rows.iter().map(|&r| dual.rows[r].clone()).collect();
        let credit = q_dot(&prices, &local.bounds)?;
        let score = exact::factored::secant_minimum(&local, &credit, &Q::one(), &[Q::one()], &prices);
        if !score.is_positive() {
            for s in group.scopes {
                for leg in &d.scopes[s].legs {
                    candidate[leg.column] = held[leg.column].clone();
                }
            }
            for row in group.rows {
                priced.rows[row] = Q::zero();
            }
        }
    }
    Ok((candidate != units && candidate != held).then_some((candidate, priced)))
}

impl Component {
    fn domain(&self, d: &FactoredDomain) -> FactoredDomain {
        let row = |r| {
            self.rows
                .binary_search(&r)
                .expect("component contains the entire row")
        };
        let mut scopes = Vec::new();
        for &s in &self.scopes {
            let mut scope = d.scopes[s].clone();
            // Phase one uses only the original worlds, bits and row coefficients.
            scope.base.fill(Q::zero());
            scope.continuation.fill(Q::zero());
            for leg in &mut scope.legs {
                leg.column = 0;
            }
            for term in &mut scope.terms {
                term.row = row(term.row);
            }
            scopes.push(scope);
        }
        let mut atoms = Vec::new();
        for &i in &self.atoms {
            let mut atom = d.atoms[i].clone();
            atom.row = row(atom.row);
            for test in &mut atom.tests {
                test.scope = self
                    .scopes
                    .binary_search(&test.scope)
                    .expect("joint predicate in component");
            }
            atoms.push(atom);
        }
        FactoredDomain {
            free_wealth: Q::one(),
            columns: 1,
            scopes,
            bounds: self.rows.iter().map(|&r| d.bounds[r].clone()).collect(),
            atoms,
        }
    }
}

#[derive(Clone)]
struct Marginal {
    scopes: Vec<usize>,
    support: Support,
    cursor: usize,
    end: Q,
}

/// The next interval ends at the first cumulative probability boundary
/// in any marginal. Sorting locally is unnecessary: any order is valid.
fn couple(mut point: FactoredPoint, mut parts: Vec<Marginal>) -> Result<Support> {
    let mut start = Q::zero();
    let mut points = Vec::new();
    let mut masses = Vec::new();
    while q_lt(&start, &Q::one()) {
        check_deadline()?;
        let mut end = Q::one();
        for part in &mut parts {
            if part.end == start {
                let atom = part
                    .support
                    .points
                    .get(part.cursor)
                    .ok_or_else(|| invalid("short marginal mass"))?;
                for (i, &s) in part.scopes.iter().enumerate() {
                    point.worlds[s] = atom.worlds[i];
                    point.fills[s].clone_from(&atom.fills[i]);
                }
                part.end = part.end.add(&part.support.masses[part.cursor]);
                part.cursor += 1;
            }
            end = end.min(&part.end);
        }
        if !q_lt(&start, &end) {
            return Err(invalid("nonpositive marginal mass"));
        }
        points.push(point.clone());
        masses.push(end.sub(&start));
        start = end;
    }
    if parts
        .iter()
        .any(|part| part.end != Q::one() || part.cursor != part.support.points.len())
    {
        return Err(invalid("excess marginal mass"));
    }
    Ok(Support { points, masses })
}

/// Find a feasible law with a supporting hyperplane at the incumbent.
/// For H in [L,U], L U cash/H <= max(L cash,U cash). Encode the
/// negative of the right side as a linear activity for each possible
/// change of sign. Infeasibility here leaves the original problem open.
/// The caller verifies the actual gradient over the funding polytope.
#[cfg(test)]
pub(super) fn adverse(d: &FactoredDomain, hold: &[Q], upper: &[Q]) -> Result<Option<Support>> {
    solve(&adverse_domain(d, hold, upper)?)
}

#[cfg(test)]
fn adverse_domain(d: &FactoredDomain, hold: &[Q], upper: &[Q]) -> Result<FactoredDomain> {
    let mut model = d.clone();
    let scale = adverse_scale(d, hold)?;
    add_directions(&mut model, hold, upper, &AdverseCash::new(&scale))?;
    Ok(model)
}

fn adverse_scale(d: &FactoredDomain, hold: &[Q]) -> Result<Q> {
    let (low, high) = wealth_range(d, hold);
    // The adverse inequality E[L * signed_+ + H * signed_-] >= 0 is homogeneous
    // in (L, H). Normalizing by L avoids multiplying every leg coefficient by
    // multi-limb bankroll denominators when L == H, and rounding H/L outward to
    // a small dyadic grid preserves soundness strictly (since signed_- < 0).
    let neg_scale = if low == high {
        Q::one()
    } else {
        let ratio = q_div(&high, &low)?;
        // classified(measured_machine): 2^-4 outward dyadic ceiling keeps adverse-domain screening scale invariant across small fills while remaining strictly sound
        let grid = super::super::two_to(4);
        crate::qmath::q_floor_on_grid(&ratio.neg(), &grid).neg()
    };
    Ok(neg_scale)
}

// Each screen uses one adverse wealth ratio for every scope. Equal cash
// payoffs share a single reduced rational product even across worker batches.
// The canonical limbs only index entries. Full Q equality decides reuse.
#[derive(PartialEq, Eq)]
struct Loss(Q);

impl Hash for Loss {
    fn hash<H: Hasher>(&self, state: &mut H) {
        if let Q::Of { size, .. } = &self.0 {
            for mag in [size.numer().as_mag(), size.denom().as_mag()] {
                mag.limb_len().hash(state);
                for i in 0..mag.limb_len() {
                    mag.limb_at(i).hash(state);
                }
            }
        }
    }
}

struct AdverseCash<'a> {
    scale: &'a Q,
    products: Mutex<HashMap<Loss, Arc<OnceLock<Q>>>>,
    visited: std::sync::atomic::AtomicUsize,
}

impl<'a> AdverseCash<'a> {
    fn new(scale: &'a Q) -> Self {
        Self { scale, products: Mutex::default(), visited: Default::default() }
    }

    fn coefficient(&self, signed: Q) -> Q {
        if !signed.is_negative() || *self.scale == Q::one() {
            return signed;
        }
        self.visited.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let entry = self.products.lock().expect("adverse products")
            .entry(Loss(signed.clone())).or_default().clone();
        entry.get_or_init(|| signed.mul(self.scale)).clone()
    }
}

fn add_directions(model: &mut FactoredDomain, hold: &[Q], upper: &[Q], cash: &AdverseCash<'_>) -> Result<()> {
    use exact::factored::FactoredTerm;
    let mut changes = vec![Vec::new(); model.columns];
    for (j, rows) in changes.iter_mut().enumerate() {
        if q_lt(&hold[j], &upper[j]) {
            rows.push((model.bounds.len(), false));
            model.bounds.push(Q::zero());
        }
        if hold[j].is_positive() {
            rows.push((model.bounds.len(), true));
            model.bounds.push(Q::zero());
        }
    }
    for scope in &mut model.scopes {
        check_deadline()?;
        for (index, leg) in scope.legs.iter().enumerate() {
            for &(row, retire) in &changes[leg.column] {
                for (world, value) in leg.cash.iter().enumerate() {
                    if value.is_zero() {
                        continue;
                    }
                    let signed = if retire { value.clone() } else { value.neg() };
                    #[cfg(test)]
                    let cold = if signed.is_negative() { signed.mul(cash.scale) } else { signed.clone() };
                    let coefficient = cash.coefficient(signed);
                    #[cfg(test)]
                    assert!(coefficient == cold);
                    scope.terms.push(FactoredTerm {
                        row,
                        world,
                        legs: vec![index],
                        coefficient,
                    });
                }
            }
        }
        scope.terms.sort_by_key(|t| (t.world, t.row));
    }
    Ok(())
}

/// Lift a residual LP dual onto the original scopes. Contact already
/// covers components whose rows held without solving a marginal LP.
#[derive(Clone)]
pub(super) struct Screened {
    scale: Q,
    point: FactoredPoint,
    parts: Vec<Marginal>,
}

/// The screen already supplied adverse witnesses on the complementary
/// components. Only price the residual, at the original wealth ratio.
/// The caller still verifies the lifted law and whole-portfolio tangent.
pub(super) fn residual(
    screened: Screened,
    scopes: Vec<usize>,
    mut local: FactoredDomain,
    hold: &[Q],
    upper: &[Q],
) -> Result<Option<Support>> {
    add_directions(&mut local, hold, upper, &AdverseCash::new(&screened.scale))?;
    let Some(law) = solve(&local)? else { return Ok(None) };
    restore(screened, scopes, law).map(Some)
}

pub(super) fn restore(
    screened: Screened,
    scopes: Vec<usize>,
    support: Support,
) -> Result<Support> {
    let Screened { point, mut parts, .. } = screened;
    parts.push(Marginal { scopes, support, cursor: 0, end: Q::zero() });
    couple(point, parts)
}

pub(super) enum Reduction {
    Stationary(Support),
    Active(Vec<bool>, Screened),
}

/// A zero upper bound on a component is witnessed by one feasible
/// marginal law with nonpositive expected signed cash on every column.
/// The wealth-range scaling also bounds its log derivative under any
/// coupling with incumbent wealth. No numerical sign can drop a trade.
pub(super) fn screen(p: &FactoredProblem, hold: &[Q], upper: &[Q]) -> Result<Reduction> {
    let d = &p.domain;
    let scale = adverse_scale(d, hold)?;
    let profile = std::env::var_os("SEMARB_DESK_PROFILE").is_some();
    let began = std::time::Instant::now();
    let rebuilt = std::sync::atomic::AtomicUsize::new(0);
    let mut protected: Vec<_> = hold.iter().map(Q::is_positive).collect();
    for e in &p.portfolio_a.coefficients {
        if e.column < d.columns && e.value.is_negative() {
            protected[e.column] = true;
        }
    }
    let mut active = vec![false; d.scopes.len()];
    // The added rows are single-leg tests bounded below by zero.
    // Contact turns off every leg with a negative coefficient in any
    // world. Every added row therefore holds at contact by construction.
    // The column joins in components already connect every pair of
    // scopes that could share one of those rows.
    let mut point = direction::contact(d);
    for (scope, fills) in d.scopes.iter().zip(&mut point.fills) {
        check_deadline()?;
        for (leg, bit) in scope.legs.iter().zip(fills) {
            let j = leg.column;
            if q_lt(&hold[j], &upper[j]) && leg.cash.iter().any(Q::is_positive)
                || hold[j].is_positive() && leg.cash.iter().any(Q::is_negative)
            {
                *bit = false;
            }
        }
    }
    let activity = evaluate(d, &vec![Q::zero(); d.columns], &point)?.2;
    #[cfg(test)]
    {
        let dense = adverse_domain(d, hold, upper)?;
        assert!(point == direction::contact(&dense));
        let all = evaluate(&dense, &vec![Q::zero(); d.columns], &point)?.2;
        assert!(all[..activity.len()] == activity);
        assert!(all[activity.len()..].iter().all(|a| !a.is_negative()));
    }
    let mut parts = Vec::new();
    let groups = components(d, Some(&p.portfolio_a));
    let count = groups.len();
    let cash = AdverseCash::new(&scale);
    let mut previous = KeyedCache::take(SCREENS.get_or_init(Default::default));
    let hits = std::sync::atomic::AtomicUsize::new(0);
    let screen_group =
        |group: Component, batch: &mut KeyedBatch<'_, Screen>| -> Result<(Vec<usize>, Option<Support>, bool)> {
        check_deadline()?;
        if group.scopes.is_empty() {
            return Ok((group.scopes, None, false));
        }
        let required = group.scopes.iter().any(|&s| {
            d.scopes[s].legs.iter().any(|leg| protected[leg.column])
        });
        if !required {
            if group.rows.iter().all(|&r| !q_lt(&activity[r], &d.bounds[r])) {
                return Ok((group.scopes, None, false));
            }
            // Reconstruct only the residual component. Preserve the
            // global row order and the global incumbent wealth interval.
            let mut local = group.domain(d);
            let mut columns: Vec<_> = group.scopes.iter()
                .flat_map(|&s| d.scopes[s].legs.iter().map(|leg| leg.column)).collect();
            columns.sort_unstable();
            columns.dedup();
            for (scope, &s) in local.scopes.iter_mut().zip(&group.scopes) {
                for (leg, original) in scope.legs.iter_mut().zip(&d.scopes[s].legs) {
                    leg.column = columns.binary_search(&original.column).expect("component column");
                }
            }
            local.columns = columns.len();
            let select = |values: &[Q]| columns.iter().map(|&j| values[j].clone()).collect::<Vec<_>>();
            let held = select(hold);
            let caps = select(upper);
            let can_buy: Vec<bool> = held.iter().zip(&caps).map(|(h, u)| q_lt(h, u)).collect();
            let can_sell: Vec<bool> = held.iter().map(Q::is_positive).collect();
            let fp = screen_key(&local, &can_buy, &can_sell);
            // Monotonicity in `scale`: every adverse constraint is `E[pos + scale * neg] >= 0`
            // with `neg <= 0`. Thus a feasible witness at `old.scale >= scale` stays strictly
            // feasible at `scale`, and infeasibility at `old.scale <= scale` stays strictly
            // infeasible at `scale`. Keying by `(model, can_buy, can_sell)` strips pure depth and
            // cash gauge from `SCREENS`.
            let reusable = |old: &Screen| {
                old.can_buy == can_buy
                    && old.can_sell == can_sell
                    && old.model == local
                    && match &old.witness {
                        Some(_) => !q_lt(&old.scale, &scale),
                        None => !q_lt(&scale, &old.scale),
                    }
            };
            if let Some(saved) = previous.get(fp).filter(|old| reusable(old)) {
                if profile {
                    hits.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                }
                batch.touch(fp);
                return Ok((group.scopes, saved.witness.clone(), saved.witness.is_none()));
            }
            let model = local.clone();
            add_directions(&mut local, &held, &caps, &cash)?;
            local.columns = 1;
            for leg in local.scopes.iter_mut().flat_map(|scope| &mut scope.legs) {
                leg.column = 0;
            }
            if profile {
                rebuilt.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            }
            // The relaxed LP may give inconsistent joint events. Accept
            // the reconstructed dual only after testing all products.
            let ends = match fill_orientations(&local) {
                Some(ends) => ends,
                None => local.scopes.iter().map(|s| vec![false; s.legs.len()]).collect(),
            };
            let witness = linear(&local, &ends, true)?;
            batch.insert(
                fp,
                Screen {
                    model,
                    can_buy,
                    can_sell,
                    scale: scale.clone(),
                    witness: witness.clone(),
                },
            );
            if let Some(support) = witness {
                return Ok((group.scopes, Some(support), false));
            }
        }
        Ok((group.scopes, None, true))
    };
    let threads = worker_threads();
    // classified(measured_machine): parallel thread dispatch threshold avoids spawning overhead on small problems
    let parallel_threshold = 32usize;
    let screened: Vec<(Vec<usize>, Option<Support>, bool)> =
        if threads > 1 && groups.len() >= parallel_threshold {
            let deadline = current_deadline();
            let interrupt = current_interrupt();
            let chunk_size = groups.len().div_ceil(threads);
            let mut indexed: Vec<Vec<Component>> = Vec::new();
            let mut iter = groups.into_iter();
            loop {
                let batch: Vec<Component> = iter.by_ref().take(chunk_size).collect();
                if batch.is_empty() {
                    break;
                }
                indexed.push(batch);
            }
            let results: Vec<Result<Vec<_>>> = std::thread::scope(|s| {
                let mut handles = Vec::with_capacity(indexed.len());
                for chunk in indexed {
                    let run = &screen_group;
                    let cache = &previous;
                    let int_flag = interrupt.clone();
                    handles.push(s.spawn(move || {
                        with_deadline(deadline, || {
                            with_interrupt(int_flag, || {
                                let mut batch = cache.batch();
                                let mut out = Vec::with_capacity(chunk.len());
                                for group in chunk {
                                    out.push(run(group, &mut batch)?);
                                }
                                Ok(out)
                            })
                        })
                    }));
                }
                handles
                    .into_iter()
                    .map(|h| h.join().expect("support screen thread panicked"))
                    .collect()
            });
            let mut flat = Vec::with_capacity(count);
            for batch in results {
                match batch {
                    Ok(items) => flat.extend(items),
                    Err(err) => {
                        if profile {
                            eprintln!(
                                "screen_interrupted components_visited={count} recomputed={} unchanged={} seconds={}",
                                rebuilt.load(std::sync::atomic::Ordering::Relaxed),
                                hits.load(std::sync::atomic::Ordering::Relaxed),
                                began.elapsed().as_secs_f64()
                            );
                        }
                        return Err(err);
                    }
                }
            }
            flat
        } else {
            let mut batch = previous.batch();
            let mut flat = Vec::with_capacity(count);
            for group in groups {
                match screen_group(group, &mut batch) {
                    Ok(item) => flat.push(item),
                    Err(err) => {
                        if profile {
                            eprintln!(
                                "screen_interrupted components_visited={count} recomputed={} unchanged={} seconds={}",
                                rebuilt.load(std::sync::atomic::Ordering::Relaxed),
                                hits.load(std::sync::atomic::Ordering::Relaxed),
                                began.elapsed().as_secs_f64()
                            );
                        }
                        return Err(err);
                    }
                }
            }
            flat
        };
    previous.finish();
    for (scopes, witness, keep) in screened {
        if let Some(support) = witness {
            parts.push(Marginal {
                scopes,
                support,
                cursor: 0,
                end: Q::zero(),
            });
        } else if keep {
            for s in scopes {
                active[s] = true;
            }
        }
    }
    if profile {
        let recomputed = rebuilt.load(std::sync::atomic::Ordering::Relaxed);
        let products = cash.products.lock().expect("adverse products").len();
        let visits = cash.visited.load(std::sync::atomic::Ordering::Relaxed);
        eprintln!("adverse_cash visited={visits} recomputed={products} unchanged={}", visits - products);
        eprintln!("screen components_visited={count} recomputed={recomputed} unchanged={} active_scopes={} seconds={}",
            hits.load(std::sync::atomic::Ordering::Relaxed), active.iter().filter(|v| **v).count(), began.elapsed().as_secs_f64());
    }
    if std::env::var_os("SEMARB_JOINT_PROFILE").is_some() {
        eprintln!("direction components: {count}, active scopes {} of {}", active.iter().filter(|v| **v).count(), active.len());
    }
    if active.iter().any(|v| *v) {
        Ok(Reduction::Active(active, Screened { point, parts, scale }))
    } else {
        couple(point, parts).map(Reduction::Stationary)
    }
}

pub(super) fn feasible(d: &FactoredDomain) -> Result<Support> {
    solve(d)?.ok_or_else(|| invalid("no joint law satisfies the credal rows"))
}

/// Identify every connected credal component `(scopes, rows)` of `d` that admits no joint
/// probability distribution (`phase_one == None`), enabling Meta-Law #3 local fail-closed
/// isolation without halting unrelated healthy components.
pub fn infeasible_components(d: &FactoredDomain) -> Result<Vec<(Vec<usize>, Vec<usize>)>> {
    let contact = direction::contact(d);
    let zero = vec![Q::zero(); d.columns];
    let activity = evaluate(d, &zero, &contact)?.2;
    let groups = components(d, None);
    let mut previous = KeyedCache::take(FEASIBLE.get_or_init(Default::default));
    let mut batch = previous.batch();
    let mut bad = Vec::new();
    for group in groups {
        check_deadline()?;
        if group.rows.iter().all(|&r| !q_lt(&activity[r], &d.bounds[r])) {
            continue;
        }
        if group.scopes.is_empty() {
            bad.push((group.scopes, group.rows));
            continue;
        }
        let mut local = group.domain(d);
        for scope in &mut local.scopes {
            for leg in &mut scope.legs {
                leg.cash.fill(Q::zero());
            }
        }
        let fp = feasible_key(&local);
        let support = if let Some(saved) = previous.get(fp).filter(|old| old.model == local) {
            batch.touch(fp);
            saved.support.clone()
        } else {
            let support = phase_one(&local)?;
            batch.insert(
                fp,
                FeasibleEntry {
                    model: local,
                    support: support.clone(),
                },
            );
            support
        };
        if support.is_none() {
            bad.push((group.scopes, group.rows));
        }
    }
    drop(batch);
    previous.finish();
    Ok(bad)
}

fn solve(d: &FactoredDomain) -> Result<Option<Support>> {
    let profile = std::env::var_os("SEMARB_DESK_PROFILE").is_some();
    let began = std::time::Instant::now();
    let contact = direction::contact(d);
    let zero = vec![Q::zero(); d.columns];
    let activity = evaluate(d, &zero, &contact)?.2;
    let mut parts = Vec::new();
    let groups = components(d, None);
    let count = groups.len();
    let mut previous = KeyedCache::take(FEASIBLE.get_or_init(Default::default));
    let hits = std::sync::atomic::AtomicUsize::new(0);
    let rebuilt = std::sync::atomic::AtomicUsize::new(0);
    let solve_group =
        |group: Component, batch: &mut KeyedBatch<'_, FeasibleEntry>| -> Result<Option<Option<Marginal>>> {
        check_deadline()?;
        if group
            .rows
            .iter()
            .all(|&r| !q_lt(&activity[r], &d.bounds[r]))
        {
            return Ok(Some(None));
        }
        if group.scopes.is_empty() {
            return Ok(None);
        }
        let mut local = group.domain(d);
        // Credal row feasibility (`phase_one`) depends only on worlds, fill bits, terms, and
        // bounds, never on leg cash payoffs; strip cash gauge so price ticks keep FEASIBLE hot.
        for scope in &mut local.scopes {
            for leg in &mut scope.legs {
                leg.cash.fill(Q::zero());
            }
        }
        let fp = feasible_key(&local);
        let support = if let Some(saved) = previous.get(fp).filter(|old| old.model == local) {
            if profile {
                hits.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            }
            batch.touch(fp);
            saved.support.clone()
        } else {
            if profile {
                rebuilt.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            }
            let support = phase_one(&local)?;
            batch.insert(
                fp,
                FeasibleEntry {
                    model: local,
                    support: support.clone(),
                },
            );
            support
        };
        let Some(support) = support else {
            return Ok(None);
        };
        Ok(Some(Some(Marginal {
            scopes: group.scopes,
            support,
            cursor: 0,
            end: Q::zero(),
        })))
    };
    let threads = worker_threads();
    // classified(measured_machine): parallel thread dispatch threshold avoids spawning overhead on small problems
    let parallel_threshold = 32usize;
    if threads > 1 && groups.len() >= parallel_threshold {
        let deadline = current_deadline();
        let interrupt = current_interrupt();
        let chunk_size = groups.len().div_ceil(threads);
        let mut batches: Vec<Vec<Component>> = Vec::new();
        let mut iter = groups.into_iter();
        loop {
            let batch: Vec<Component> = iter.by_ref().take(chunk_size).collect();
            if batch.is_empty() {
                break;
            }
            batches.push(batch);
        }
        let results: Vec<Result<Option<Vec<Marginal>>>> = std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(batches.len());
            for chunk in batches {
                let run = &solve_group;
                let cache = &previous;
                let int_flag = interrupt.clone();
                handles.push(s.spawn(move || {
                    with_deadline(deadline, || {
                        with_interrupt(int_flag, || {
                            let mut batch = cache.batch();
                            let mut out = Vec::new();
                            for group in chunk {
                                let Some(part) = run(group, &mut batch)? else {
                                    return Ok(None);
                                };
                                if let Some(marginal) = part {
                                    out.push(marginal);
                                }
                            }
                            Ok(Some(out))
                        })
                    })
                }));
            }
            handles
                .into_iter()
                .map(|h| h.join().expect("support solve thread panicked"))
                .collect()
        });
        for batch in results {
            let Some(chunk_parts) = batch? else {
                return Ok(None);
            };
            parts.extend(chunk_parts);
        }
    } else {
        let mut batch = previous.batch();
        for group in groups {
            let Some(part) = solve_group(group, &mut batch)? else {
                return Ok(None);
            };
            if let Some(marginal) = part {
                parts.push(marginal);
            }
        }
    }
    previous.finish();
    if profile {
        eprintln!(
            "feasible components_visited={count} recomputed={} unchanged={} seconds={}",
            rebuilt.load(std::sync::atomic::Ordering::Relaxed),
            hits.load(std::sync::atomic::Ordering::Relaxed),
            began.elapsed().as_secs_f64()
        );
    }
    couple(contact, parts).map(Some)
}

/// When all positive conjunctions can share a common end of [0,p)
/// and all negative pairs can take opposite ends, the projection onto
/// world and execution masses is exact. In particular this captures
/// payments conditional on a quote staying unfilled. Mixed-sign cycles
/// and joint world predicates need the full separation problem.
pub(super) fn orientations(d: &FactoredDomain) -> Option<Vec<Vec<bool>>> {
    if !d.atoms.is_empty() {
        return None;
    }
    fill_orientations(d)
}

pub(super) fn fill_orientations(d: &FactoredDomain) -> Option<Vec<Vec<bool>>> {
    let mut polarities = Vec::new();
    for scope in &d.scopes {
        let mut edges = vec![Vec::new(); scope.legs.len()];
        for term in &scope.terms {
            let Some((&first, rest)) = term.legs.split_first() else {
                continue;
            };
            let opposite = term.coefficient.is_negative();
            if opposite && rest.len() > 1 {
                return None;
            }
            for &leg in rest {
                edges[first].push((leg, opposite));
                edges[leg].push((first, opposite));
            }
        }
        let mut suffix = vec![false; edges.len()];
        let mut seen = vec![false; edges.len()];
        let mut stack = Vec::new();
        for i in 0..edges.len() {
            if seen[i] {
                continue;
            }
            stack.push(i);
            seen[i] = true;
            while let Some(j) = stack.pop() {
                for &(leg, opposite) in &edges[j] {
                    let end = suffix[j] ^ opposite;
                    if !seen[leg] {
                        suffix[leg] = end;
                        seen[leg] = true;
                        stack.push(leg);
                    } else if suffix[leg] != end {
                        return None;
                    }
                }
            }
        }
        polarities.push(suffix);
    }
    Some(polarities)
}

fn linear(d: &FactoredDomain, suffix: &[Vec<bool>], screen: bool) -> Result<Option<Support>> {
    // Bound each row price by one. The dual then pays unit cost for any
    // violated mass, and a zero optimum is exact feasibility.
    let mut matrix = Rows::default();
    for r in 0..d.bounds.len() {
        let i = matrix.push(Q::one());
        matrix.add(i, r, Q::one());
    }
    let mut cost = Vec::new();
    let events = direction::price_worlds(&mut matrix, &mut cost, d, None)?;
    let native = cost.len();
    let (a, b, c) = matrix.standard(cost);
    let candidate = if screen {
        crate::sparse_portfolio::numerical::screen_candidate(&a, &b, &c, native)?
    } else {
        crate::sparse_portfolio::numerical::checked_face(&a, &b, &c, native, false)?
    };
    let lp = match candidate {
        Some(face) => face,
        None if screen => {
            // A failed numerical basis cannot justify elimination. Keep
            // that component rather than pivoting a rational tableau.
            return Ok(None);
        }
        None => GrowingMaster::default().solve(&a, &b, &c, native)?,
    };
    if !lp.objective.is_zero() {
        return Ok(None);
    }
    let law = reconstruct(d, &events, &lp.dual, suffix)?;
    if screen && !meets_rows(d, &law)? {
        return Ok(None);
    }
    Ok(Some(law))
}

pub(super) fn reconstruct(
    d: &FactoredDomain,
    events: &[Vec<usize>],
    prices: &[Q],
    suffix: &[Vec<bool>],
) -> Result<Support> {
    let mut parts = Vec::new();
    for (s, worlds) in events.iter().enumerate() {
        check_deadline()?;
        let mut points = Vec::new();
        let mut masses = Vec::new();
        let n = d.scopes[s].legs.len();
        for (world, &event) in worlds.iter().enumerate() {
            let mass = prices[event].neg();
            if mass.is_zero() {
                continue;
            }
            let splits: Vec<_> = prices[event + 1..event + 1 + n]
                .iter()
                .zip(&suffix[s])
                .map(|(price, right)| if *right { mass.add(price) } else { price.neg() })
                .collect();
            let mut start = Q::zero();
            while q_lt(&start, &mass) {
                let mut end = mass.clone();
                let mut bits = Vec::with_capacity(n);
                for (split, right) in splits.iter().zip(&suffix[s]) {
                    let before = q_lt(&start, split);
                    if before {
                        end = end.min(split);
                    }
                    bits.push(before ^ *right);
                }
                points.push(FactoredPoint {
                    worlds: vec![world],
                    fills: vec![bits],
                });
                masses.push(end.sub(&start));
                start = end;
            }
        }
        parts.push(Marginal {
            scopes: vec![s],
            support: Support { points, masses },
            cursor: 0,
            end: Q::zero(),
        });
    }
    couple(seed(d), parts)
}

enum Coupling {
    Infeasible,
    Witness(Support),
    Separate(Support),
}

enum Relaxed {
    Infeasible,
    Witness(Support),
    Seed(Support),
    Unknown,
}

/// Precomputed exact per-scope and per-atom expected row activities for an initial feasible
/// outer-relaxation distribution `μ_0`, enabling `O(|priced_scopes| + |touched_atoms|)` exact
/// expected activity updates when mixing a separating point `p` with `μ_0` on unpriced scopes.
struct BaseActivity {
    base: Arc<Support>,
    total: Vec<Q>,
    scope_contrib: Vec<Vec<(usize, Q)>>,
    atom_contrib: Vec<Q>,
}

impl BaseActivity {
    fn of(d: &FactoredDomain, base: Arc<Support>) -> Result<Self> {
        let mut prefix = Vec::with_capacity(base.masses.len() + 1);
        prefix.push(Q::zero());
        for (i, mass) in base.masses.iter().enumerate() {
            let next = prefix[i].add(mass);
            prefix.push(next);
        }
        let mut total = vec![Q::zero(); d.bounds.len()];
        let mut scope_contrib = Vec::with_capacity(d.scopes.len());
        for (s, scope) in d.scopes.iter().enumerate() {
            check_deadline()?;
            let mut by_row: BTreeMap<usize, Q> = BTreeMap::new();
            let mut start = 0usize;
            while start < base.points.len() {
                let w = base.points[start].worlds[s];
                let fills = &base.points[start].fills[s];
                let mut end = start + 1;
                while end < base.points.len()
                    && base.points[end].worlds[s] == w
                    && base.points[end].fills[s] == *fills
                {
                    end += 1;
                }
                let run_mass = prefix[end].sub(&prefix[start]);
                if !run_mass.is_zero() {
                    for term in &scope.terms {
                        if term.world == w && term.legs.iter().all(|&leg| fills[leg]) {
                            let delta = term.coefficient.mul(&run_mass);
                            let entry = by_row.entry(term.row).or_insert_with(Q::zero);
                            *entry = entry.add(&delta);
                        }
                    }
                }
                start = end;
            }
            let mut contrib = Vec::new();
            for (row, val) in by_row {
                if !val.is_zero() {
                    total[row] = total[row].add(&val);
                    contrib.push((row, val));
                }
            }
            scope_contrib.push(contrib);
        }
        let mut atom_contrib = Vec::with_capacity(d.atoms.len());
        for atom in &d.atoms {
            check_deadline()?;
            let mut matched = Q::zero();
            for (pt, mass) in base.points.iter().zip(&base.masses) {
                if atom
                    .tests
                    .iter()
                    .all(|test| test.worlds.contains(&pt.worlds[test.scope]))
                {
                    matched = matched.add(mass);
                }
            }
            let val = if matched.is_zero() {
                Q::zero()
            } else {
                atom.coefficient.mul(&matched)
            };
            if !val.is_zero() {
                total[atom.row] = total[atom.row].add(&val);
            }
            atom_contrib.push(val);
        }
        Ok(Self {
            base,
            total,
            scope_contrib,
            atom_contrib,
        })
    }

    fn mixed_activity(
        &self,
        d: &FactoredDomain,
        priced_scope: &[bool],
        point: &FactoredPoint,
    ) -> Result<Vec<Q>> {
        let mut act = self.total.clone();
        for (s, &priced) in priced_scope.iter().enumerate() {
            if !priced {
                continue;
            }
            for (row, old) in &self.scope_contrib[s] {
                act[*row] = act[*row].sub(old);
            }
            let w = point.worlds[s];
            let fills = &point.fills[s];
            for term in &d.scopes[s].terms {
                if term.world == w && term.legs.iter().all(|&leg| fills[leg]) {
                    act[term.row] = act[term.row].add(&term.coefficient);
                }
            }
        }
        for (a, atom) in d.atoms.iter().enumerate() {
            if !atom.tests.iter().any(|test| priced_scope[test.scope]) {
                continue;
            }
            check_deadline()?;
            if !self.atom_contrib[a].is_zero() {
                act[atom.row] = act[atom.row].sub(&self.atom_contrib[a]);
            }
            let priced_ok = atom.tests.iter().all(|test| {
                !priced_scope[test.scope] || test.worlds.contains(&point.worlds[test.scope])
            });
            if !priced_ok {
                continue;
            }
            let has_unpriced = atom.tests.iter().any(|test| !priced_scope[test.scope]);
            let matched = if !has_unpriced {
                Q::one()
            } else {
                let mut sum = Q::zero();
                for (pt, mass) in self.base.points.iter().zip(&self.base.masses) {
                    if atom.tests.iter().all(|test| {
                        priced_scope[test.scope] || test.worlds.contains(&pt.worlds[test.scope])
                    }) {
                        sum = sum.add(mass);
                    }
                }
                sum
            };
            if !matched.is_zero() {
                act[atom.row] = act[atom.row].add(&atom.coefficient.mul(&matched));
            }
        }
        Ok(act)
    }
}

enum SeedDist {
    Point(FactoredPoint),
    Mixed {
        base: Arc<Support>,
        overrides: Vec<(usize, usize, Vec<bool>)>,
    },
}

type ProjectedAtomPoint = (Vec<usize>, Vec<Vec<bool>>, Q);

fn project_support_group(base: &Support, comp: &[usize]) -> Vec<ProjectedAtomPoint> {
    let mut merged: BTreeMap<(Vec<usize>, Vec<Vec<bool>>), Q> = BTreeMap::new();
    for (pt, mass) in base.points.iter().zip(&base.masses) {
        if !mass.is_positive() {
            continue;
        }
        let worlds: Vec<usize> = comp.iter().map(|&s| pt.worlds[s]).collect();
        let fills: Vec<Vec<bool>> = comp.iter().map(|&s| pt.fills[s].clone()).collect();
        let entry = merged.entry((worlds, fills)).or_insert_with(Q::zero);
        *entry = entry.add(mass);
    }
    merged
        .into_iter()
        .filter(|(_, m)| m.is_positive())
        .map(|((w, f), m)| (w, f, m))
        .collect()
}

/// Reconstruct an exact feasible `Support` from `phase_one`'s active convex mixture without
/// taking a Cartesian product `|active_cuts| * |μ_0|` across all scopes.
///
/// In `FactoredDomain`, single-scope `scope.terms` depend strictly on 1-scope marginals by
/// linearity of expectation, while `d.atoms` couple only scopes within the same atom-connected
/// component. Projecting the mixture onto each atom-connected component independently and
/// coupling the exact component marginals on `[0, 1]` preserves every row expectation in
/// `d.bounds` with 100% rational equality while collapsing support cardinality from
/// `O(|active_cuts| * |μ_0|)` to `O(1 + sum_g (|supp_g| - 1))`.
fn expand_seed_dists(
    d: &FactoredDomain,
    contact: FactoredPoint,
    dists: Vec<SeedDist>,
    weights: &[Q],
) -> Result<Support> {
    let n_scopes = d.scopes.len();
    if n_scopes == 0 {
        return Ok(Support {
            points: vec![contact],
            masses: vec![Q::one()],
        });
    }
    let mut active: Vec<(SeedDist, Q)> = Vec::new();
    for (dist, price) in dists.into_iter().zip(weights) {
        if price.is_negative() {
            active.push((dist, price.neg()));
        }
    }
    if active.is_empty() {
        return Err(invalid("phase_one produced empty active support"));
    }
    // Partition `0..n_scopes` strictly by `d.atoms` (ignoring linear `scope.terms` row sharing).
    let mut parent: Vec<usize> = (0..n_scopes).collect();
    for atom in &d.atoms {
        if let Some((first, rest)) = atom.tests.split_first() {
            for test in rest {
                let a = root(&mut parent, first.scope);
                let b = root(&mut parent, test.scope);
                parent[b] = a;
            }
        }
    }
    let mut groups: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for s in 0..n_scopes {
        groups.entry(root(&mut parent, s)).or_default().push(s);
    }

    let mut parts: Vec<Marginal> = Vec::with_capacity(groups.len());
    for comp in groups.into_values() {
        check_deadline()?;
        let mut merged: BTreeMap<(Vec<usize>, Vec<Vec<bool>>), Q> = BTreeMap::new();
        let mut untouched_base: Option<(Arc<Support>, Q)> = None;
        let mut cached_proj: Option<(Arc<Support>, Vec<ProjectedAtomPoint>)> = None;

        for (dist, lambda) in &active {
            match dist {
                SeedDist::Point(pt) => {
                    let worlds: Vec<usize> = comp.iter().map(|&s| pt.worlds[s]).collect();
                    let fills: Vec<Vec<bool>> = comp.iter().map(|&s| pt.fills[s].clone()).collect();
                    let entry = merged.entry((worlds, fills)).or_insert_with(Q::zero);
                    *entry = entry.add(lambda);
                }
                SeedDist::Mixed { base, overrides } => {
                    let mut local_ov: Vec<(usize, usize, &Vec<bool>)> = Vec::new();
                    for (s, ow, of) in overrides {
                        if let Ok(pos) = comp.binary_search(s) {
                            local_ov.push((pos, *ow, of));
                        }
                    }
                    if local_ov.is_empty() {
                        match &mut untouched_base {
                            Some((prev_base, acc)) if Arc::ptr_eq(prev_base, base) => {
                                *acc = acc.add(lambda);
                            }
                            Some(_) => {
                                let proj = project_support_group(base, &comp);
                                for (bw, bf, bm) in proj {
                                    let w = lambda.mul(&bm);
                                    if w.is_positive() {
                                        let entry = merged.entry((bw, bf)).or_insert_with(Q::zero);
                                        *entry = entry.add(&w);
                                    }
                                }
                            }
                            None => {
                                untouched_base = Some((Arc::clone(base), lambda.clone()));
                            }
                        }
                    } else if local_ov.len() == comp.len() {
                        let mut worlds = vec![0usize; comp.len()];
                        let mut fills = vec![Vec::new(); comp.len()];
                        for (pos, ow, of) in local_ov {
                            worlds[pos] = ow;
                            fills[pos].clone_from(of);
                        }
                        let entry = merged.entry((worlds, fills)).or_insert_with(Q::zero);
                        *entry = entry.add(lambda);
                    } else {
                        let proj_ref = match &cached_proj {
                            Some((prev_base, _)) if Arc::ptr_eq(prev_base, base) => None,
                            Some(_) | None => Some(project_support_group(base, &comp)),
                        };
                        if let Some(proj) = proj_ref {
                            cached_proj = Some((Arc::clone(base), proj));
                        }
                        let (_, proj) = cached_proj.as_ref().expect("populated above");
                        for (bw, bf, bm) in proj {
                            let w = lambda.mul(bm);
                            if !w.is_positive() {
                                continue;
                            }
                            let mut worlds = bw.clone();
                            let mut fills = bf.clone();
                            for &(pos, ow, of) in &local_ov {
                                worlds[pos] = ow;
                                fills[pos].clone_from(of);
                            }
                            let entry = merged.entry((worlds, fills)).or_insert_with(Q::zero);
                            *entry = entry.add(&w);
                        }
                    }
                }
            }
        }
        if let Some((base, acc)) = untouched_base {
            if acc.is_positive() {
                let proj_ref = match &cached_proj {
                    Some((prev_base, _)) if Arc::ptr_eq(prev_base, &base) => None,
                    Some(_) | None => Some(project_support_group(&base, &comp)),
                };
                if let Some(proj) = proj_ref {
                    cached_proj = Some((base, proj));
                }
                let (_, proj) = cached_proj.as_ref().expect("populated above");
                for (bw, bf, bm) in proj {
                    let w = acc.mul(bm);
                    if w.is_positive() {
                        let entry = merged.entry((bw.clone(), bf.clone())).or_insert_with(Q::zero);
                        *entry = entry.add(&w);
                    }
                }
            }
        }
        let mut points = Vec::with_capacity(merged.len());
        let mut masses = Vec::with_capacity(merged.len());
        for ((worlds, fills), mass) in merged {
            if mass.is_positive() {
                points.push(FactoredPoint { worlds, fills });
                masses.push(mass);
            }
        }
        parts.push(Marginal {
            scopes: comp,
            support: Support { points, masses },
            cursor: 0,
            end: Q::zero(),
        });
    }
    couple(contact, parts)
}

/// Exact outer-relaxation LP including `d.atoms` (Fréchet upper / Boole lower bounds in
/// `direction::price_worlds`), solved numerically with `PivotRule::Direction` and verified
/// in exact rational arithmetic.
/// - Nonzero optimum proves true joint infeasibility (outer relaxation is empty).
/// - Zero optimum whose reconstructed common-uniform coupling passes `meets_rows` is an
///   exact kernel-certified feasible law.
/// - Otherwise returns reconstructed support points to warm-seed cutting-plane separation.
fn linear_relaxed(d: &FactoredDomain) -> Result<Relaxed> {
    let suffix = match fill_orientations(d) {
        Some(ends) => ends,
        None => d.scopes.iter().map(|s| vec![false; s.legs.len()]).collect(),
    };
    let mut matrix = Rows::default();
    for r in 0..d.bounds.len() {
        let i = matrix.push(Q::one());
        matrix.add(i, r, Q::one());
    }
    let mut cost = Vec::new();
    let events = direction::price_worlds(&mut matrix, &mut cost, d, None)?;
    let native = cost.len();
    let (a, b, c) = matrix.standard(cost);
    let Some(lp) = crate::sparse_portfolio::numerical::checked_face(&a, &b, &c, native, false)?
    else {
        return Ok(Relaxed::Unknown);
    };
    if !lp.objective.is_zero() {
        return Ok(Relaxed::Infeasible);
    }
    let law = reconstruct(d, &events, &lp.dual, &suffix)?;
    if meets_rows(d, &law)? {
        Ok(Relaxed::Witness(law))
    } else {
        Ok(Relaxed::Seed(law))
    }
}

/// Try the common-uniform coupling of the local marginals before
/// separating joint predicates. Relax entire rows touched by atoms,
/// including any local terms in those rows. Only a witness satisfying
/// every original row can leave this function.
fn coupled_witness(d: &FactoredDomain) -> Result<Coupling> {
    let mut joint = vec![false; d.bounds.len()];
    let mut local = d.clone();
    for atom in local.atoms.drain(..) {
        joint[atom.row] = true;
        local.bounds[atom.row] = Q::zero();
    }
    for scope in &mut local.scopes {
        scope.terms.retain(|term| !joint[term.row]);
    }
    // Removing a joint row relaxes the feasible set. An empty
    // relaxation rules out the original system, including a proposed
    // adverse law, without enumerating any joint world.
    let Some(candidate) = solve(&local)? else {
        return Ok(Coupling::Infeasible);
    };
    if meets_rows(d, &candidate)? {
        Ok(Coupling::Witness(candidate))
    } else {
        Ok(Coupling::Separate(candidate))
    }
}

fn meets_rows(d: &FactoredDomain, candidate: &Support) -> Result<bool> {
    check_deadline()?;
    // Phase one has unit free wealth, zero base, zero quantity and
    // zero continuation. The kernel checks all rows on the joint law
    // without allocating one dense activity vector per support point.
    let zero = vec![Q::zero(); d.columns];
    let checked = check_factored_upper(d, &zero, &candidate.points, &candidate.masses, 1);
    Ok(matches!(checked, exact::certificate::Verdict::Established { .. }))
}

/// Minimize total row shortfall. Centering each column by its required
/// expectation moves b into the matrix. A row already satisfied at every
/// point in the current hull has optimal price zero; add it on violation.
/// Separation always runs on the original joint domain.
fn phase_one(d: &FactoredDomain) -> Result<Option<Support>> {
    let profile = std::env::var_os("SEMARB_DESK_PROFILE").is_some();
    let began = std::time::Instant::now();
    if std::env::var_os("SEMARB_JOINT_PROFILE").is_some() {
        eprintln!(
            "law: rows={} scopes={} worlds={} legs={} atoms={} products={}",
            d.bounds.len(),
            d.scopes.len(),
            d.scopes.iter().map(|s| s.worlds).sum::<usize>(),
            d.scopes.iter().map(|s| s.legs.len()).sum::<usize>(),
            d.atoms.len(),
            d.scopes
                .iter()
                .flat_map(|s| &s.terms)
                .filter(|t| t.legs.len() > 1)
                .count()
        );
    }
    let mut seed_support: Option<Support> = None;
    if !d.atoms.is_empty() {
        match coupled_witness(d)? {
            Coupling::Infeasible => return Ok(None),
            Coupling::Witness(witness) => return Ok(Some(witness)),
            Coupling::Separate(support) => seed_support = Some(support),
        }
    }
    if let Some(suffix) = orientations(d) {
        return linear(d, &suffix, false);
    }
    match linear_relaxed(d)? {
        Relaxed::Infeasible => {
            if profile {
                eprintln!(
                    "phase_one scopes={} rows={} atoms={} path=linear_relaxed_infeasible seconds={:.3}",
                    d.scopes.len(),
                    d.bounds.len(),
                    d.atoms.len(),
                    began.elapsed().as_secs_f64()
                );
            }
            return Ok(None);
        }
        Relaxed::Witness(witness) => {
            if profile {
                eprintln!(
                    "phase_one scopes={} rows={} atoms={} path=linear_relaxed_witness seconds={:.3}",
                    d.scopes.len(),
                    d.bounds.len(),
                    d.atoms.len(),
                    began.elapsed().as_secs_f64()
                );
            }
            return Ok(Some(witness));
        }
        Relaxed::Seed(support) => seed_support = Some(support),
        Relaxed::Unknown => {}
    }
    let contact = direction::contact(d);
    let zero = [Q::zero()];
    let base_info = match seed_support {
        Some(supp) if !supp.points.is_empty() && supp.points.len() == supp.masses.len() => {
            Some(BaseActivity::of(d, Arc::new(supp))?)
        }
        Some(_) | None => None,
    };
    // Keep the feasible outer-relaxation distribution `μ_0` aggregated as a SINGLE column/cut
    // rather than exploding 500+ coupled points into `values` (which activated 1,000+ unrelated
    // local box-bound rows and forced a 1,590x1,080 dense LP). Every convex combination of valid
    // distributions in `dists` is an exact valid `Support`, and exact Farkas separation over the
    // full domain `Ω_d` guarantees identical feasibility and infeasibility verdicts.
    let (mut dists, mut values) = match &base_info {
        Some(info) => (
            vec![SeedDist::Mixed {
                base: Arc::clone(&info.base),
                overrides: Vec::new(),
            }],
            vec![info.total.clone()],
        ),
        None => (
            vec![SeedDist::Point(contact.clone())],
            vec![evaluate(d, &zero, &contact)?.2],
        ),
    };
    let mut active = Vec::new();
    let mut included = vec![false; d.bounds.len()];
    for activity in &values {
        for (r, (a, b)) in activity.iter().zip(&d.bounds).enumerate() {
            if !included[r] && q_lt(a, b) {
                active.push(r);
                included[r] = true;
            }
        }
    }
    let bounds_f64: Vec<f64> = d
        .bounds
        .iter()
        .map(crate::sparse_portfolio::numerical::q_to_f64)
        .collect();
    let build_f64_row = |activity: &[Q], active_cols: &[usize]| -> Vec<(usize, f64)> {
        let mut row = Vec::new();
        for (j, &r) in active_cols.iter().enumerate() {
            let v = crate::sparse_portfolio::numerical::q_to_f64(&activity[r]) - bounds_f64[r];
            if v != 0.0 && v.is_finite() {
                row.push((j, v));
            }
        }
        row
    };
    let mut f64_cut_rows: Vec<Vec<(usize, f64)>> = values
        .iter()
        .map(|act| build_f64_row(act, &active))
        .collect();
    let mut f64_dict = crate::sparse_portfolio::numerical::Dictionary::default();
    let mut use_f64_sep = true;
    // classified(measured_machine): minimum f64 shortfall to attempt fast f64 cutting-plane separation before final exact kernel verification.
    const F64_SEP_TOL: f64 = 1.0e-7;
    // classified(measured_machine): strict minimum cut progress in f64 before accepting a fast f64 separator cut.
    const F64_CUT_EPS: f64 = 1.0e-9;

    let mut master = GrowingMaster::default();
    let mut iter = 0usize;
    let push_separated_point = |y: &[Q],
                                mut p: FactoredPoint,
                                values: &mut Vec<Vec<Q>>,
                                dists: &mut Vec<SeedDist>|
     -> Result<()> {
        // At zero prices whole sets of simultaneous contacts tie. Retain
        // the initial contacts on every bit absent from the separating
        // objective. Otherwise a new settlement point gratuitously
        // violates all unrelated execution floors.
        for (s, scope) in d.scopes.iter().enumerate() {
            let mut priced = vec![false; scope.legs.len()];
            for term in &scope.terms {
                if term.world == p.worlds[s] && !y[term.row].is_zero() {
                    for &leg in &term.legs {
                        priced[leg] = true;
                    }
                }
            }
            for (i, bound) in priced.into_iter().enumerate() {
                if !bound {
                    p.fills[s][i] = contact.fills[s][i];
                }
            }
        }
        if let Some(info) = &base_info {
            let mut priced_scope = vec![false; d.scopes.len()];
            for (s, scope) in d.scopes.iter().enumerate() {
                if scope.terms.iter().any(|term| !y[term.row].is_zero()) {
                    priced_scope[s] = true;
                }
            }
            for atom in &d.atoms {
                if !y[atom.row].is_zero() {
                    for test in &atom.tests {
                        priced_scope[test.scope] = true;
                    }
                }
            }
            let priced_count = priced_scope.iter().filter(|&&b| b).count();
            if priced_count > 0 && priced_count < d.scopes.len() {
                let mut overrides = Vec::with_capacity(priced_count);
                for (s, &priced) in priced_scope.iter().enumerate() {
                    if priced {
                        overrides.push((s, p.worlds[s], p.fills[s].clone()));
                    }
                }
                let mixed_act = info.mixed_activity(d, &priced_scope, &p)?;
                values.push(mixed_act);
                dists.push(SeedDist::Mixed {
                    base: Arc::clone(&info.base),
                    overrides,
                });
                return Ok(());
            }
        }
        values.push(evaluate(d, &zero, &p)?.2);
        dists.push(SeedDist::Point(p));
        Ok(())
    };

    loop {
        iter += 1;
        check_deadline()?;
        let last = values.last().ok_or_else(|| invalid("empty phase one"))?;
        let mut active_grew = false;
        for (r, (a, b)) in last.iter().zip(&d.bounds).enumerate() {
            if !included[r] && q_lt(a, b) {
                master = GrowingMaster::default();
                active.push(r);
                included[r] = true;
                active_grew = true;
            }
        }
        if active_grew {
            f64_dict = crate::sparse_portfolio::numerical::Dictionary::default();
            f64_cut_rows = values
                .iter()
                .map(|act| build_f64_row(act, &active))
                .collect();
        } else if f64_cut_rows.len() < values.len() {
            for act in &values[f64_cut_rows.len()..] {
                f64_cut_rows.push(build_f64_row(act, &active));
            }
        }

        // Fast pure-f64 separation loop: while f64 sees a positive shortfall and 1-limb dyadic
        // separator `y_q` produces a strictly violating exact cut `p`, advance in sub-millisecond
        // f64 without rebuilding `Q` matrices or invoking exact kernel verification until
        // convergence (where the final exact `rows.minimize` certifies the Support or Farkas ray).
        if use_f64_sep && !active.is_empty() {
            if let Some((y_f64, shortfall_f64)) =
                f64_dict.solve_f64_separator(active.len(), &f64_cut_rows)?
            {
                if shortfall_f64 > F64_SEP_TOL {
                    let mut y_q = vec![Q::zero(); d.bounds.len()];
                    let mut y_q_f64 = vec![0.0; active.len()];
                    let mut any_nz = false;
                    for (j, (&r, &val)) in active.iter().zip(&y_f64).enumerate() {
                        let q = crate::sparse_portfolio::numerical::dyadic_unit(val);
                        if !q.is_zero() {
                            any_nz = true;
                            y_q_f64[j] = crate::sparse_portfolio::numerical::q_to_f64(&q);
                            y_q[r] = q;
                        }
                    }
                    if any_nz {
                        let (least, p) = price(d, &zero, &y_q, &Q::zero(), &Q::zero())?;
                        let new_gap = crate::sparse_portfolio::numerical::q_to_f64(
                            &least.add(&q_dot(&y_q, &d.bounds)?),
                        );
                        let mut existing_min = f64::INFINITY;
                        for row in &f64_cut_rows {
                            let mut dot = 0.0;
                            for &(j, a) in row {
                                dot -= a * y_q_f64[j];
                            }
                            if dot < existing_min {
                                existing_min = dot;
                            }
                        }
                        if new_gap.is_finite()
                            && existing_min.is_finite()
                            && new_gap + F64_CUT_EPS < existing_min
                        {
                            push_separated_point(&y_q, p, &mut values, &mut dists)?;
                            continue;
                        }
                    }
                }
            }
        }

        let mut rows = Rows::default();
        let t = active.len();
        for j in 0..t {
            let i = rows.push(Q::one());
            rows.add(i, j, Q::one());
        }
        for activity in &values {
            let i = rows.push(Q::zero());
            for (j, &r) in active.iter().enumerate() {
                rows.add(i, j, activity[r].sub(&d.bounds[r]));
            }
            rows.add(i, t, Q::one());
            rows.add(i, t + 1, Q::one().neg());
        }
        let mut cost = vec![Q::zero(); t];
        cost.extend([Q::one().neg(), Q::one()]);
        let lp = rows.minimize(cost, &mut master)?;
        let shortfall = lp.objective.neg();
        if std::env::var_os("SEMARB_JOINT_PROFILE").is_some() {
            eprintln!(
                "support: n={} active={t} rows={} pivots={} cuts={}",
                d.columns,
                d.bounds.len(),
                lp.pivots,
                values.len()
            );
        }
        if shortfall.is_zero() {
            let support = expand_seed_dists(d, contact, dists, &lp.dual[t..])?;
            if profile {
                eprintln!(
                    "phase_one scopes={} rows={} atoms={} path=cutting_plane_witness iters={iter} active={t} cuts={} support_points={} seconds={:.3}",
                    d.scopes.len(),
                    d.bounds.len(),
                    d.atoms.len(),
                    values.len(),
                    support.points.len(),
                    began.elapsed().as_secs_f64()
                );
            }
            return Ok(Some(support));
        }
        let mut y = vec![Q::zero(); d.bounds.len()];
        for (&r, price) in active.iter().zip(&lp.primal) {
            y[r] = price.clone();
        }
        let (least, p) = price(d, &zero, &y, &Q::zero(), &Q::zero())?;
        if !q_lt(&least.add(&q_dot(&y, &d.bounds)?), &shortfall) {
            if profile {
                eprintln!(
                    "phase_one scopes={} rows={} atoms={} path=cutting_plane_infeasible iters={iter} active={t} cuts={} seconds={:.3}",
                    d.scopes.len(),
                    d.bounds.len(),
                    d.atoms.len(),
                    values.len(),
                    began.elapsed().as_secs_f64()
                );
            }
            return Ok(None);
        }
        // Once the exact LP is needed for a sub-tolerance or tight cut, finish exact cleanly.
        use_f64_sep = false;
        push_separated_point(&y, p, &mut values, &mut dists)?;
    }
}

#[cfg(test)]
mod phase_one_tests {
    use super::*;
    use exact::factored::joint::{JointAtom, WorldTest};
    use exact::factored::{FactoredLeg, FactoredScope, FactoredTerm};
    use exact::num::Sign;

    fn frac(num: i64, den: u64) -> Q {
        if num == 0 {
            return Q::zero();
        }
        let sign = if num < 0 { Sign::Neg } else { Sign::Pos };
        Q::from_u64_ratio(sign, num.unsigned_abs(), PosMag::from_u64(den).unwrap())
    }

    #[test]
    fn phase_one_160_scope_coupled_atoms_solves_in_milliseconds_without_seed_explosion() {
        // Live-shaped 160-scope / ~1,920-row / 80-atom coupled credal domain where each scope has
        // distinct marginal probability breakpoints (so `couple` yields >300 points) AND a subset
        // of joint atoms forces cutting-plane separation beyond the common-uniform coupling.
        let n_scopes = 160usize;
        let mut bounds = Vec::new();
        let mut scopes = Vec::with_capacity(n_scopes);
        let mut atoms = Vec::new();
        for s in 0..n_scopes {
            let p_lo = frac(200 + i64::try_from(s % 79).unwrap(), 1000);
            let p_hi = frac(750 - i64::try_from(s % 73).unwrap(), 1000);
            let r_lo = bounds.len();
            bounds.push(p_lo);
            let r_hi = bounds.len();
            bounds.push(p_hi.neg());
            let mut terms = vec![
                FactoredTerm {
                    row: r_lo,
                    world: 1,
                    legs: Vec::new(),
                    coefficient: Q::one(),
                },
                FactoredTerm {
                    row: r_hi,
                    world: 1,
                    legs: Vec::new(),
                    coefficient: Q::one().neg(),
                },
            ];
            // Add fill-law bounds per scope to mimic live PMUS row density (~12 rows/scope).
            let mut legs = Vec::new();
            for l in 0..3usize {
                let f_lo = frac(100 + i64::try_from((s + l * 13) % 50).unwrap(), 1000);
                let f_hi = frac(900 - i64::try_from((s + l * 7) % 40).unwrap(), 1000);
                let rf_lo = bounds.len();
                bounds.push(f_lo);
                let rf_hi = bounds.len();
                bounds.push(f_hi.neg());
                for w in 0..2usize {
                    terms.push(FactoredTerm {
                        row: rf_lo,
                        world: w,
                        legs: vec![l],
                        coefficient: Q::one(),
                    });
                    terms.push(FactoredTerm {
                        row: rf_hi,
                        world: w,
                        legs: vec![l],
                        coefficient: Q::one().neg(),
                    });
                }
                legs.push(FactoredLeg {
                    column: 0,
                    cash: vec![Q::zero(), Q::zero()],
                });
            }
            terms.sort_by_key(|t| (t.world, t.row));
            scopes.push(FactoredScope {
                worlds: 2,
                base: vec![Q::zero(), Q::zero()],
                continuation: vec![Q::zero(), Q::zero()],
                legs,
                terms,
            });
        }
        // Add 80 pairwise atoms coupling consecutive scopes (including anti-correlated pairs
        // `P(w_a = 1, w_b = 1) <= 1/20` that the common-uniform coupling violates, forcing exact
        // cutting-plane separation over coupled atoms).
        for k in 0..80usize {
            let a = 2 * k;
            let b = 2 * k + 1;
            let row = bounds.len();
            let upper = if k < 12 {
                frac(50, 1000)
            } else {
                frac(400, 1000)
            };
            bounds.push(upper.neg());
            atoms.push(JointAtom {
                row,
                coefficient: Q::one().neg(),
                tests: vec![
                    WorldTest {
                        scope: a,
                        worlds: vec![1],
                    },
                    WorldTest {
                        scope: b,
                        worlds: vec![1],
                    },
                ],
            });
        }
        let domain = FactoredDomain {
            free_wealth: Q::one(),
            columns: 1,
            scopes,
            bounds,
            atoms,
        };
        assert!(matches!(
            check_domain(&domain, &[Q::zero()]),
            exact::certificate::Verdict::Established { .. }
        ));
        let started = std::time::Instant::now();
        let support = phase_one(&domain)
            .expect("phase_one must not error")
            .expect("coupled domain is feasible");
        let elapsed = started.elapsed();
        assert!(
            elapsed < std::time::Duration::from_secs(2),
            "160-scope coupled phase_one took {elapsed:?} (expected < 2s)"
        );
        assert!(
            support.points.len() <= 800,
            "expanded Support must stay compact (<= 800 points, never cuts*|μ_0| explosion), got {}",
            support.points.len()
        );
        assert!(
            meets_rows(&domain, &support).expect("meets_rows must succeed"),
            "expanded Support must satisfy exact kernel check_factored_upper on all rows"
        );
    }

    #[test]
    fn phase_one_detects_infeasible_coupled_atoms_exactly_with_aggregated_seed() {
        // Two scopes with P(w0=1) >= 3/4 and P(w1=1) >= 3/4, yet joint atom requires
        // P(w0=1, w1=1) <= 1/4 — impossible since P(w0=1, w1=1) >= 3/4 + 3/4 - 1 = 1/2 > 1/4.
        let bounds = vec![frac(3, 4), frac(3, 4), frac(1, 4).neg()];
        let mk_scope = |row: usize| FactoredScope {
            worlds: 2,
            base: vec![Q::zero(), Q::zero()],
            continuation: vec![Q::zero(), Q::zero()],
            legs: Vec::new(),
            terms: vec![FactoredTerm {
                row,
                world: 1,
                legs: Vec::new(),
                coefficient: Q::one(),
            }],
        };
        let domain = FactoredDomain {
            free_wealth: Q::one(),
            columns: 1,
            scopes: vec![mk_scope(0), mk_scope(1)],
            bounds,
            atoms: vec![JointAtom {
                row: 2,
                coefficient: Q::one().neg(),
                tests: vec![
                    WorldTest {
                        scope: 0,
                        worlds: vec![1],
                    },
                    WorldTest {
                        scope: 1,
                        worlds: vec![1],
                    },
                ],
            }],
        };
        let result = phase_one(&domain).expect("phase_one must not error");
        assert!(result.is_none(), "infeasible coupled atom domain must return None");
    }
}
