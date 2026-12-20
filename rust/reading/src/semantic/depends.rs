//! What each claim's meaning rests on, named by keys the events of evidence name too.
//!
//! A holder of a publication cut at one receipt prices from it while later receipts arrive. Each
//! later event names the keys it can move ([`keys_of`], [`tick_keys`]). Every claim of the
//! publication names the keys its meaning rests on ([`Depends`]). The claims an event can move
//! are those whose keys it names, closed over what joins claims in the lowering: one clause, one
//! coordinate class, one declared factor ([`Index::moved`]). The fold restates nothing else for
//! that event, so every other claim publishes the same at the later receipt.
//!
//! How each key follows the fold ([`super::live::SystemOne`]):
//! - a changed declaration of a listing restates it, the members of its family before and after
//!   (the family's tally rewrites them), and every listing it is an ancestor of;
//! - a determination tries every program of its construction (a subset of its family), shifts
//!   its issuer's programs, which every listing read at tick zero reads, and can move the windows
//!   its issuer's ambiguous groups borrow;
//! - a served or withdrawn source restates the listings whose reading binds it;
//! - a venue term restates only listings matching a `ContractSpec` or `TradingClose` scope
//!   ([`scope_keys`]); fee, margin, reward, and order-endpoint terms move no meaning;
//! - a tick moves only the constructions its watch names ([`TickWatch`]): awaited seconds,
//!   lagging endpoints, and — for an unseen series — only settled-trial endpoints at that second
//!   plus active/trialed constructions whose texts or documents mention that series identifier.

use super::egraph::{ClaimKey, ClauseId, CoordSpan, LoweredJointRelation, WallAuthority};
use super::observed::{TickKey, TickWatch};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::hash::{DefaultHasher, Hash, Hasher};
use view::{Event, View};

/// What one claim's meaning rests on, as the fold that lowered it holds it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Depends {
    /// Its family: its issuer pool and the categorical terms its listings share.
    pub family: [u8; 32],
    /// Its issuer pool: the source that constitutes its listing.
    pub pool: String,
    /// The construction whose programs and fixing search read it.
    pub construction: String,
    /// Every agreement it is declared under, declared or inherited.
    pub ancestors: Vec<view::Key>,
    /// Every source whose publication its reading binds.
    pub sources: Vec<(String, String)>,
    /// Whether it reads its issuer's programs at tick zero.
    pub tick_zero: bool,
    /// Whether its group's window is ambiguous, read from its issuer's identified windows.
    pub ambiguous: bool,
}

/// A thing an event of evidence can move.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Key {
    /// One listing, and through it everything its own depends name.
    Listing(ClaimKey),
    Family([u8; 32]),
    Ancestor(view::Key),
    Source((String, String)),
    Construction(String),
    /// One settled/determined listing, withholding pool-wide tick-zero or ambiguous claims
    /// only where this determination can actually shift them.
    Determination {
        claim: ClaimKey,
        family: Option<[u8; 32]>,
        pool: Option<String>,
    },
    /// Every listing of an issuer pool read at tick zero (invalidated when `pool_programs` shifts).
    TickZero(String),
    /// Tick-zero listings whose issuer pool has not yet recorded its first settled tick-zero
    /// listing (`basis == None`, which `SystemOne` restates once on `pairs: 0 -> 1`).
    TickZeroUnmeasured(String),
    /// Every listing of an issuer pool whose group's window is ambiguous.
    Ambiguous(String),
}

fn scoped(id: &exact::name::Scoped) -> Option<(String, String)> {
    match (std::str::from_utf8(id.registry()), std::str::from_utf8(id.code())) {
        (Ok(registry), Ok(code)) => Some((registry.to_owned(), code.to_owned())),
        (Err(_), _) | (_, Err(_)) => None,
    }
}

fn name_bytes(id: &exact::name::Scoped) -> view::Key {
    (id.registry().to_vec(), id.code().to_vec())
}

/// The listing and family keys matched by any `(origin, scope)` pair in `scopes` against `view`.
/// Uses `view.listed_entities()` to skip non-matching origins and skips full context resolution
/// on venue-wide (`when.is_empty()`) scopes, matching [`super::live::SystemOne`]'s `ScopeIndex`.
pub fn scope_keys(view: &View, scopes: &[(String, view::TermScope)], out: &mut Vec<Key>) {
    let active: Vec<(&str, &view::TermScope)> = scopes
        .iter()
        .filter(|(_, scope)| scope.role.is_none())
        .map(|(origin, scope)| (origin.as_str(), scope))
        .collect();
    if active.is_empty() {
        return;
    }
    let mut resolver = view.listing_resolver();
    let mut matched_scopes: Vec<&view::TermScope> = Vec::new();
    for entity in view.listed_entities() {
        let Some(encoded) = entity.get(1..) else { continue };
        let Ok(id) = view::encoding::decode_all::<exact::name::Scoped>(encoded) else { continue };
        matched_scopes.clear();
        let mut wildcard = false;
        for &(origin, scope) in &active {
            if view::Listing::registry_belongs_to(id.registry(), origin) {
                if scope.when.is_empty() {
                    wildcard = true;
                    break;
                }
                matched_scopes.push(scope);
            }
        }
        if !wildcard && matched_scopes.is_empty() {
            continue;
        }
        let agreement = exact::name::Agreement::of(id);
        let Some((registry, code)) = scoped(agreement.id()) else {
            continue;
        };
        let hits = if wildcard {
            true
        } else {
            let Some((listing, _)) = resolver.listing_with_lineage(&agreement) else { continue };
            let ctx = view::terms::build_term_context(&code, Some(&listing), &[]);
            matched_scopes
                .iter()
                .any(|scope| view::terms::scope_specificity(scope, None, &ctx).is_some())
        };
        if hits {
            out.push(Key::Listing(ClaimKey { registry, code }));
            if let Some((family, _)) = super::live::family_of(view, &agreement) {
                out.push(Key::Family(family));
            }
        }
    }
}

/// The keys `event`, folded into `view` as the receipt before `cut` (`view.cut_u64() == cut`),
/// can move. An event the fold reads no meaning from names none.
pub fn keys_of(view: &View, cut: u64, event: &Event, out: &mut Vec<Key>) {
    if let Event::ListingDeclared { listing: target, .. } | Event::AgreementTerms { agreement: target, .. } = event {
        if !view.declaration_changed_at(event, cut) {
            return;
        }
        out.push(Key::Ancestor(name_bytes(target.id())));
        let Some((registry, code)) = scoped(target.id()) else {
            return;
        };
        let claim = ClaimKey { registry, code };
        if view.payout_fix(target).is_some() {
            // Redeclaring an already-determined listing can retract its trial in `SystemOne`/`Observed`.
            let (family, pool) = match super::live::family_of(view, target) {
                Some((f, p)) => (Some(f), Some(p)),
                None => (None, None),
            };
            out.push(Key::Determination { claim, family, pool });
        } else {
            out.push(Key::Listing(claim));
            if let Some((family, _)) = super::live::family_of(view, target) {
                out.push(Key::Family(family));
            }
        }
    } else if let Event::Determination { listing, .. } | Event::SettlementFinalized { listing } = event {
        let Some((registry, code)) = scoped(listing.id()) else {
            return;
        };
        let (family, pool) = match super::live::family_of(view, listing) {
            Some((f, p)) => (Some(f), Some(p)),
            None => (None, None),
        };
        out.push(Key::Determination {
            claim: ClaimKey { registry, code },
            family,
            pool,
        });
    } else if let Event::SourceServed { source, .. } | Event::SourceUnavailable { source, .. } = event {
        if let Some(key) = scoped(source.id()) {
            out.push(Key::Source(key));
        }
    } else if let Event::VenueTermDeclared(term) = event {
        if matches!(
            term.rule,
            view::terms::VenueTermRule::ContractSpec(_)
                | view::terms::VenueTermRule::TradingClose { .. }
        ) {
            scope_keys(view, &[(term.origin.clone(), term.scope.clone())], out);
        }
    }
}

/// The keys a publisher tick can move, read against the watch of the publication held: none
/// where the watch says it moves nothing; for an unseen series, only groups whose settled trials
/// end at that second or whose active/trialed claims mention the series identifier.
pub fn tick_keys(watch: &TickWatch, tick: &TickKey, out: &mut Vec<Key>) {
    let (publisher, id, ms) = tick;
    for label in watch.waits.get(tick).into_iter().flatten().chain(watch.lagging.get(ms).into_iter().flatten()) {
        out.push(Key::Construction(label.as_ref().clone()));
    }
    if !watch.known.contains(&(publisher.clone(), id.clone())) {
        for label in watch.endpoints.get(ms).into_iter().flatten().chain(watch.mentioned_constructions(id)) {
            out.push(Key::Construction(label.as_ref().clone()));
        }
    }
}

fn hashed(key: &Key) -> u64 {
    let mut hasher = DefaultHasher::new();
    key.hash(&mut hasher);
    hasher.finish()
}

/// The claims of one lowering by the keys their meaning rests on, and what joins them.
/// A key is held by its hash: a collision only joins more claims, never fewer.
#[derive(Default)]
pub struct Index {
    /// Each claim row: its claim, its clause and what it rests on.
    rows: Vec<(ClaimKey, ClauseId, Depends)>,
    /// True when this claim belongs to an induced non-tick-zero construction (`construction.is_some()`)
    /// carrying a program not shared by any other induced construction in `d.pool` (so removing
    /// the construction or refuting its program can shift `pool_programs`).
    unique_pool_program: Vec<bool>,
    /// True when `unique_pool_program` holds AND altering this single listing can empty or
    /// dirty its construction's `source_owner` (`construction_members <= 1 || !d.sources.is_empty()`).
    unique_pool_program_listing: Vec<bool>,
    /// True when `unique_pool_program` holds AND re-aligning this single family can empty or
    /// dirty its construction's `source_owner` (`construction_families <= 1 || !d.sources.is_empty()`).
    unique_pool_program_family: Vec<bool>,
    /// True when this induced non-tick-zero claim currently carries multiple candidate programs
    /// (narrowing on settlement can shift `pool_programs`).
    multi_program: Vec<bool>,
    /// True when this claim's observation fixing is already `WallAuthority::Compiled` (its group
    /// is already uniquely identified in `observed.identified[pool]`).
    compiled_obs: Vec<bool>,
    by_key: HashMap<u64, Vec<usize>>,
    by_claim: HashMap<ClaimKey, Vec<usize>>,
    /// Each row's joins: the rows of its clause, its coordinate class and its declared factors.
    joins: Vec<Vec<usize>>,
    groups: Vec<Vec<usize>>,
}

impl Index {
    /// Index every claim row of `relation`.
    pub fn of(relation: &LoweredJointRelation) -> Index {
        let mut index = Index::default();
        let mut groups: Vec<Vec<usize>> = Vec::new();
        let mut joins: Vec<Vec<usize>> = vec![Vec::new(); relation.claims.len()];
        let mut join = |members: Vec<usize>, joins: &mut Vec<Vec<usize>>| {
            if members.len() > 1 {
                for &m in &members {
                    joins[m].push(groups.len());
                }
                groups.push(members);
            }
        };
        // Count how many distinct *induced* non-tick-zero constructions (`row.construction.is_some()`)
        // in each pool hold each program (`pool_programs` never contains declared claims with
        // `construction == None`), and how many claims belong to each construction.
        let mut program_constructions: HashMap<(&str, [u8; 32]), BTreeSet<&str>> =
            HashMap::new();
        let mut construction_members: HashMap<(&str, &str), usize> = HashMap::new();
        let mut construction_families: HashMap<(&str, &str), BTreeSet<[u8; 32]>> = HashMap::new();
        for row in &relation.claims {
            if row.construction.is_some() && !row.depends.tick_zero {
                *construction_members
                    .entry((row.depends.pool.as_str(), row.depends.construction.as_str()))
                    .or_default() += 1;
                construction_families
                    .entry((row.depends.pool.as_str(), row.depends.construction.as_str()))
                    .or_default()
                    .insert(row.depends.family);
                for prog in &row.programs {
                    program_constructions
                        .entry((row.depends.pool.as_str(), *prog.id()))
                        .or_default()
                        .insert(row.depends.construction.as_str());
                }
            }
        }
        let mut class_of: HashMap<&CoordSpan, usize> = HashMap::new();
        for (n, members) in relation.coordinate_classes.values().enumerate() {
            for span in members {
                class_of.insert(span, n);
            }
        }
        let mut by_clause: BTreeMap<&ClauseId, Vec<usize>> = BTreeMap::new();
        let mut by_class: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        let mut by_observation: BTreeMap<&CoordSpan, Vec<usize>> = BTreeMap::new();
        for (slot, row) in relation.claims.iter().enumerate() {
            let d = &row.depends;
            let mut keys = vec![Key::Family(d.family), Key::Construction(d.construction.clone())];
            keys.extend(d.ancestors.iter().cloned().map(Key::Ancestor));
            keys.extend(d.sources.iter().cloned().map(Key::Source));
            if d.tick_zero {
                keys.push(Key::TickZero(d.pool.clone()));
                if row.basis.is_none() {
                    keys.push(Key::TickZeroUnmeasured(d.pool.clone()));
                }
            }
            if d.ambiguous {
                keys.push(Key::Ambiguous(d.pool.clone()));
            }
            for key in &keys {
                index.by_key.entry(hashed(key)).or_default().push(slot);
            }
            index.by_claim.entry(row.claim.clone()).or_default().push(slot);
            by_clause.entry(&row.clause).or_default().push(slot);
            // A claim's observation is its class's representative (the lowering finds it), so
            // claims of one class share it; a member stated as itself is joined the same way.
            if let Some(&class) = class_of.get(&row.observation) {
                by_class.entry(class).or_default().push(slot);
            }
            by_observation.entry(&row.observation).or_default().push(slot);
            let induced = row.construction.is_some() && !d.tick_zero;
            let unique_prog = induced
                && row.programs.iter().any(|prog| {
                    program_constructions
                        .get(&(d.pool.as_str(), *prog.id()))
                        .is_none_or(|cs| cs.len() <= 1)
                });
            let sole_member_or_sourced = construction_members
                .get(&(d.pool.as_str(), d.construction.as_str()))
                .is_none_or(|&n| n <= 1)
                || !d.sources.is_empty();
            let sole_family_or_sourced = construction_families
                .get(&(d.pool.as_str(), d.construction.as_str()))
                .is_none_or(|fs| fs.len() <= 1)
                || !d.sources.is_empty();
            let multi_prog = induced && row.programs.len() > 1;
            let compiled = row
                .observation_term
                .as_ref()
                .is_some_and(|obs| obs.basis.as_ref().is_some_and(WallAuthority::certified));
            index.unique_pool_program.push(unique_prog);
            index
                .unique_pool_program_listing
                .push(unique_prog && sole_member_or_sourced);
            index
                .unique_pool_program_family
                .push(unique_prog && sole_family_or_sourced);
            index.multi_program.push(multi_prog);
            index.compiled_obs.push(compiled);
            index.rows.push((row.claim.clone(), row.clause.clone(), d.clone()));
        }
        // A declared factor and every claim of its declaring clause: withholding a leg withholds
        // the clause that states the factor.
        for factor in relation.factors.iter().chain(&relation.credal_factors) {
            let Some(clause) = &factor.declared_by else { continue };
            let mut members: Vec<usize> = factor.claims.iter()
                .flat_map(|claim| index.by_claim.get(claim).into_iter().flatten().copied())
                .chain(by_clause.get(clause).into_iter().flatten().copied())
                .collect();
            members.sort_unstable();
            members.dedup();
            join(members, &mut joins);
        }
        for members in by_clause.into_values().chain(by_class.into_values()).chain(by_observation.into_values()) {
            join(members, &mut joins);
        }
        index.joins = joins;
        index.groups = groups;
        index
    }

    /// Every claim `keys` can move, with every claim joined to one of them, and the clauses
    /// that state them.
    pub fn moved<'a>(&self, keys: impl IntoIterator<Item = &'a Key>) -> (BTreeSet<ClaimKey>, BTreeSet<ClauseId>) {
        let rows = &self.rows;
        let mut marked = vec![false; rows.len()];
        let mut pending: Vec<usize> = Vec::new();
        let mut expanded: BTreeSet<u64> = BTreeSet::new();
        let mut keys: Vec<Key> = keys.into_iter().cloned().collect();
        let mark = |slot: usize, marked: &mut Vec<bool>, pending: &mut Vec<usize>| {
            if let Some(m) = marked.get_mut(slot) {
                if !*m {
                    *m = true;
                    pending.push(slot);
                }
            }
        };
        while let Some(key) = keys.pop() {
            if !expanded.insert(hashed(&key)) {
                continue;
            }
            match &key {
                Key::Listing(claim) => {
                    for &slot in self.by_claim.get(claim).into_iter().flatten() {
                        mark(slot, &mut marked, &mut pending);
                        let d = &rows[slot].2;
                        keys.push(Key::Family(d.family));
                        keys.push(Key::Construction(d.construction.clone()));
                        if self.unique_pool_program_listing[slot] {
                            keys.push(Key::TickZero(d.pool.clone()));
                        }
                    }
                }
                Key::Ancestor(_) => {
                    for &slot in self.by_key.get(&hashed(&key)).into_iter().flatten() {
                        mark(slot, &mut marked, &mut pending);
                        let d = &rows[slot].2;
                        keys.push(Key::Family(d.family));
                        keys.push(Key::Construction(d.construction.clone()));
                        if self.unique_pool_program[slot] {
                            keys.push(Key::TickZero(d.pool.clone()));
                        }
                    }
                }
                Key::Family(_) => {
                    for &slot in self.by_key.get(&hashed(&key)).into_iter().flatten() {
                        mark(slot, &mut marked, &mut pending);
                        if self.unique_pool_program_family[slot] {
                            keys.push(Key::TickZero(rows[slot].2.pool.clone()));
                        }
                    }
                }
                Key::Construction(_) => {
                    for &slot in self.by_key.get(&hashed(&key)).into_iter().flatten() {
                        mark(slot, &mut marked, &mut pending);
                        // Non-determination listing/construction changes can only raise
                        // `observed.identified[pool]` (revisiting `self.ambiguous[pool]`) when
                        // this construction's group is itself ambiguous (`survivors.len() > 1`,
                        // e.g. a governing document narrowing its candidate windows).
                        let d = &rows[slot].2;
                        if d.ambiguous {
                            keys.push(Key::Ambiguous(d.pool.clone()));
                        }
                    }
                }
                Key::Determination { claim, family, pool } => {
                    if let Some(f) = family {
                        keys.push(Key::Family(*f));
                    }
                    if let Some(slots) = self.by_claim.get(claim) {
                        for &slot in slots {
                            mark(slot, &mut marked, &mut pending);
                            let d = &rows[slot].2;
                            keys.push(Key::Family(d.family));
                            keys.push(Key::Construction(d.construction.clone()));
                            if self.multi_program[slot] || self.unique_pool_program[slot] {
                                keys.push(Key::TickZero(d.pool.clone()));
                            } else if d.tick_zero {
                                // `SystemOne` (`live.rs:4532`) only restates open tick-zero
                                // clauses on the pool's first settled tick-zero listing
                                // (`basis: None -> Some`); subsequent counts flow via
                                // `FactorsSince` patch counts without withholding open claims.
                                keys.push(Key::TickZeroUnmeasured(d.pool.clone()));
                            }
                            if d.ambiguous || !self.compiled_obs[slot] {
                                keys.push(Key::Ambiguous(d.pool.clone()));
                            }
                        }
                    } else if let Some(p) = pool {
                        // A determination on a listing absent from this publication (e.g.
                        // newly declared post-cut or purged by `evict_ended`) can only
                        // transition unmeasured tick-zero claims (`basis: None -> Some`);
                        // measured open claims keep `publication.cut`'s conservative counts
                        // until `FactorsSince` publishes an explicit update.
                        keys.push(Key::TickZeroUnmeasured(p.clone()));
                        keys.push(Key::Ambiguous(p.clone()));
                    }
                }
                Key::Source(_) | Key::TickZero(_) | Key::TickZeroUnmeasured(_) | Key::Ambiguous(_) => {
                    for &slot in self.by_key.get(&hashed(&key)).into_iter().flatten() {
                        mark(slot, &mut marked, &mut pending);
                    }
                }
            }
        }
        while let Some(slot) = pending.pop() {
            for &group in &self.joins[slot] {
                for &member in &self.groups[group] {
                    mark(member, &mut marked, &mut pending);
                }
            }
        }
        let mut claims = BTreeSet::new();
        let mut clauses = BTreeSet::new();
        for ((claim, clause, _), _) in rows.iter().zip(&marked).filter(|(_, m)| **m) {
            claims.insert(claim.clone());
            clauses.insert(clause.clone());
        }
        (claims, clauses)
    }
}

/// `relation` without what `withheld` states: their claims, the factors naming one of those
/// claims or declared by one of them, their walls and programs, the observations of their
/// layers, and every coordinate class one of their layers is in. Exactly what
/// [`super::publication::Publication`] drops for a scope it replaces with nothing.
pub fn without(relation: &LoweredJointRelation, withheld: &BTreeSet<ClauseId>) -> LoweredJointRelation {
    let layers: BTreeSet<&str> = withheld.iter().map(|c| c.layer.as_str()).collect();
    let claims: BTreeSet<&ClaimKey> = relation.claims.iter()
        .filter(|c| withheld.contains(&c.clause))
        .map(|c| &c.claim)
        .collect();
    let kept_factor = |f: &&super::egraph::JointFactor| match &f.declared_by {
        Some(clause) => !withheld.contains(clause),
        None => !f.claims.iter().any(|c| claims.contains(c)),
    };
    LoweredJointRelation {
        coordinate_classes: relation.coordinate_classes.iter()
            .filter(|(_, members)| !members.iter().any(|span| layers.contains(span.layer.as_str())))
            .map(|(root, members)| (root.clone(), members.clone()))
            .collect(),
        claims: relation.claims.iter().filter(|c| !withheld.contains(&c.clause)).cloned().collect(),
        factors: relation.factors.iter().filter(kept_factor).cloned().collect(),
        credal_factors: relation.credal_factors.iter().filter(kept_factor).cloned().collect(),
        walls: relation.walls.iter().filter(|w| !withheld.contains(&w.clause)).cloned().collect(),
        credal_walls: relation.credal_walls.iter().filter(|w| !withheld.contains(&w.clause)).cloned().collect(),
        normative_programs: relation.normative_programs.iter()
            .filter(|(id, _, _)| !withheld.contains(id)).cloned().collect(),
        unlowered: relation.unlowered.iter()
            .filter(|(span, _)| !layers.contains(span.layer.as_str())).cloned().collect(),
    }
}

fn sha256_nonzero_u64(digest: &[u8; 32]) -> u64 {
    const PREFIX_BYTES: usize = std::mem::size_of::<u64>();
    let mut prefix = [0u8; PREFIX_BYTES];
    prefix.copy_from_slice(&digest[..PREFIX_BYTES]);
    let value = u64::from_le_bytes(prefix);
    if value == 0 {
        1
    } else {
        value
    }
}

/// Deterministic 64-bit `SemGen` slot key hash for a claim (`(registry, code)`).
/// Identical across `catalog`, `decide`, `capture`, warm restarts, and cold replay.
pub fn semgen_key_hash(registry: &str, code: &str) -> u64 {
    use sha2::{Digest, Sha256};
    let mut hasher = Sha256::new();
    hasher.update(b"semarb/semgen/key/v1");
    hasher.update((u64::try_from(registry.len()).expect("len fits u64")).to_le_bytes());
    hasher.update(registry.as_bytes());
    hasher.update((u64::try_from(code.len()).expect("len fits u64")).to_le_bytes());
    hasher.update(code.as_bytes());
    let digest: [u8; 32] = hasher.finalize().into();
    sha256_nonzero_u64(&digest)
}

/// Compute content-derived `(key_hash, state_digest)` pairs for every claim in `relation` (or
/// restricted to `filter` when `Some`), hashing each claim row together with all factors naming
/// it and all walls on its clause.
///
/// Pure deterministic function of `LoweredJointRelation`: produces identical digests whether run
/// on the full lowering or on a connected `expand_scope` projection, and whether run live in
/// `catalog`/`decide` or offline in `decide replay`.
pub fn semgen_for_claims(
    relation: &LoweredJointRelation,
    filter: Option<&BTreeSet<ClaimKey>>,
) -> BTreeMap<ClaimKey, (u64, u64)> {
    use sha2::{Digest, Sha256};
    use view::encoding::Encoded as _;

    let mut factors_by_claim: HashMap<&ClaimKey, Vec<(bool, usize)>> = HashMap::new();
    for (idx, factor) in relation.factors.iter().enumerate() {
        for claim in &factor.claims {
            if filter.is_some_and(|wanted| !wanted.contains(claim)) {
                continue;
            }
            factors_by_claim.entry(claim).or_default().push((false, idx));
        }
    }
    for (idx, factor) in relation.credal_factors.iter().enumerate() {
        for claim in &factor.claims {
            if filter.is_some_and(|wanted| !wanted.contains(claim)) {
                continue;
            }
            factors_by_claim.entry(claim).or_default().push((true, idx));
        }
    }
    let mut walls_by_clause: HashMap<&ClauseId, Vec<(bool, usize)>> = HashMap::new();
    for (idx, wall) in relation.walls.iter().enumerate() {
        walls_by_clause.entry(&wall.clause).or_default().push((false, idx));
    }
    for (idx, wall) in relation.credal_walls.iter().enumerate() {
        walls_by_clause.entry(&wall.clause).or_default().push((true, idx));
    }

    let mut certified_factor_digests: Vec<Option<[u8; 32]>> = vec![None; relation.factors.len()];
    let mut credal_factor_digests: Vec<Option<[u8; 32]>> = vec![None; relation.credal_factors.len()];
    let mut certified_wall_digests: Vec<Option<[u8; 32]>> = vec![None; relation.walls.len()];
    let mut credal_wall_digests: Vec<Option<[u8; 32]>> = vec![None; relation.credal_walls.len()];

    let mut out = BTreeMap::new();
    let mut scratch = Vec::new();
    for row in &relation.claims {
        if filter.is_some_and(|wanted| !wanted.contains(&row.claim)) {
            continue;
        }
        let mut hasher = Sha256::new();
        hasher.update(b"semarb/semgen/state/v1");
        scratch.clear();
        row.encode(&mut scratch);
        hasher.update((u64::try_from(scratch.len()).expect("claim bytes fit u64")).to_le_bytes());
        hasher.update(&scratch);

        let mut factor_digests: Vec<[u8; 32]> = Vec::new();
        if let Some(entries) = factors_by_claim.get(&row.claim) {
            for &(credal, idx) in entries {
                let slot = if credal {
                    &mut credal_factor_digests[idx]
                } else {
                    &mut certified_factor_digests[idx]
                };
                let digest = match *slot {
                    Some(cached) => cached,
                    None => {
                        scratch.clear();
                        scratch.push(u8::from(credal));
                        let factor = if credal {
                            &relation.credal_factors[idx]
                        } else {
                            &relation.factors[idx]
                        };
                        factor.encode(&mut scratch);
                        let computed: [u8; 32] = Sha256::digest(&scratch).into();
                        *slot = Some(computed);
                        computed
                    }
                };
                factor_digests.push(digest);
            }
        }
        factor_digests.sort_unstable();
        factor_digests.dedup();
        hasher.update((u64::try_from(factor_digests.len()).expect("factor count fits u64")).to_le_bytes());
        for fd in &factor_digests {
            hasher.update(fd);
        }

        let mut wall_digests: Vec<[u8; 32]> = Vec::new();
        if let Some(entries) = walls_by_clause.get(&row.clause) {
            for &(credal, idx) in entries {
                let slot = if credal {
                    &mut credal_wall_digests[idx]
                } else {
                    &mut certified_wall_digests[idx]
                };
                let digest = match *slot {
                    Some(cached) => cached,
                    None => {
                        scratch.clear();
                        scratch.push(u8::from(credal));
                        let wall = if credal {
                            &relation.credal_walls[idx]
                        } else {
                            &relation.walls[idx]
                        };
                        wall.encode(&mut scratch);
                        let computed: [u8; 32] = Sha256::digest(&scratch).into();
                        *slot = Some(computed);
                        computed
                    }
                };
                wall_digests.push(digest);
            }
        }
        wall_digests.sort_unstable();
        wall_digests.dedup();
        hasher.update((u64::try_from(wall_digests.len()).expect("wall count fits u64")).to_le_bytes());
        for wd in &wall_digests {
            hasher.update(wd);
        }

        let digest: [u8; 32] = hasher.finalize().into();
        let key_hash = semgen_key_hash(&row.claim.registry, &row.claim.code);
        let state_digest = sha256_nonzero_u64(&digest);
        out.insert(row.claim.clone(), (key_hash, state_digest));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formula::{Bindings, Clock, Flow, FlowKey, Graph, Program};
    use crate::semantic::egraph::{Layer, LoweredClaim, LoweredReading};
    use crate::semantic::graph::ByteSpan;
    use crate::semantic::observed::ReadFixing;

    fn sample_program(val: u64) -> Program {
        let one = exact::amount::ScalarExpr::Const { value: exact::num::Q::one() };
        let amt = exact::amount::ScalarExpr::Const { value: exact::num::Q::from_u64(val) };
        Program::new(Graph {
            requirements: Vec::new(),
            flows: vec![Flow {
                key: FlowKey {
                    obligation: format!("ob-{val}"),
                    asset: (b"asset".to_vec(), b"USD".to_vec()),
                    observation: Clock::Event("settle".into()),
                    due: Clock::Event("settle".into()),
                },
                when: one,
                amount: amt,
                evidence: Vec::new(),
            }],
        })
    }

    fn sample_fixing(certified: bool) -> ReadFixing {
        use view::terms::{Fixing, PublishedSeries};
        ReadFixing {
            fixing: Fixing {
                series: PublishedSeries {
                    publisher: (b"publisher".to_vec(), b"cf".to_vec()),
                    id: "BRTI".into(),
                },
                operators: Vec::new(),
            },
            basis: Some(if certified {
                WallAuthority::Compiled {
                    compiler: "test".into(),
                    evidence: vec!["ev".into()],
                }
            } else {
                WallAuthority::Inferred {
                    reader_version: "v1".into(),
                    kind: "k".into(),
                    pairs: 1,
                    disagreements: 0,
                }
            }),
        }
    }

    #[test]
    fn normal_listing_and_compiled_determination_do_not_blast_pool_tick_zero_while_tick_zero_does() {
        let shared = sample_program(1);
        let unique = sample_program(2);
        let make = |code: &str,
                    fam: u8,
                    constr: &str,
                    progs: Vec<Program>,
                    tz: bool,
                    amb: bool,
                    basis: Option<WallAuthority>,
                    obs: Option<ReadFixing>| {
            let layer_name = format!("L-{code}");
            let layer = Layer::new(&layer_name);
            let span = ByteSpan::new(0, 4).unwrap();
            LoweredClaim {
                claim: ClaimKey { registry: "kalshi market".into(), code: code.into() },
                clause: ClauseId::new(layer.clone(), span).unwrap(),
                edge: format!("E-{code}"),
                construction: Some(constr.into()),
                basis,
                observation: CoordSpan::new(layer, span).unwrap(),
                fixed: Bindings::new(),
                slots: 0,
                programs: progs.clone(),
                reading: LoweredReading::Collapsed { program: progs[0].clone() },
                observation_term: obs,
                depends: Depends {
                    family: [fam; 32],
                    pool: "kalshi".into(),
                    construction: constr.into(),
                    ancestors: Vec::new(),
                    sources: Vec::new(),
                    tick_zero: tz,
                    ambiguous: amb,
                },
            }
        };
        let measured_tz = Some(WallAuthority::Inferred {
            reader_version: "v1".into(),
            kind: "tick_zero:kalshi".into(),
            pairs: 10,
            disagreements: 0,
        });
        let relation = LoweredJointRelation {
            claims: vec![
                // Two separate constructions share `shared` program (multiplicity = 2).
                make("COMMON-A", 1, "c-common-a", vec![shared.clone()], false, false, None, Some(sample_fixing(true))),
                make("COMMON-B", 2, "c-common-b", vec![shared.clone()], false, false, None, Some(sample_fixing(true))),
                // One unique-program construction (multiplicity = 1 in pool).
                make("UNIQUE-C", 3, "c-unique", vec![unique.clone()], false, false, None, Some(sample_fixing(true))),
                // Unmeasured tick-zero claim (`basis == None`, pairs == 0) + two measured
                // tick-zero claims carrying multiple borrowed `pool_programs`.
                make("TZ-UNMEASURED", 4, "c-tz-unmeasured", vec![shared.clone(), unique.clone()], true, false, None, None),
                make("TZ-MEASURED-1", 6, "c-tz-m1", vec![shared.clone(), unique.clone()], true, false, measured_tz.clone(), None),
                make("TZ-MEASURED-2", 7, "c-tz-m2", vec![shared.clone(), unique], true, false, measured_tz, None),
                make("AMB-1", 5, "c-amb-1", vec![shared], false, true, None, Some(sample_fixing(false))),
            ],
            ..LoweredJointRelation::default()
        };
        let index = Index::of(&relation);
        let ck = |code: &str| ClaimKey { registry: "kalshi market".into(), code: code.into() };

        // 1. Open ListingDeclared on COMMON-A must withhold ONLY COMMON-A (never TZ or AMB-1).
        let (moved_list, _) = index.moved(&[Key::Listing(ck("COMMON-A"))]);
        assert!(moved_list.contains(&ck("COMMON-A")));
        assert!(!moved_list.contains(&ck("TZ-UNMEASURED")), "normal listing must not withhold pool tick-zero");
        assert!(!moved_list.contains(&ck("TZ-MEASURED-1")), "normal listing must not withhold measured tick-zero");
        assert!(!moved_list.contains(&ck("AMB-1")), "normal listing must not withhold pool ambiguous");

        // 2. Determination on compiled single-program COMMON-A must withhold ONLY COMMON-A.
        let (moved_det, _) = index.moved(&[Key::Determination {
            claim: ck("COMMON-A"),
            family: Some([1; 32]),
            pool: Some("kalshi".into()),
        }]);
        assert!(moved_det.contains(&ck("COMMON-A")));
        assert!(!moved_det.contains(&ck("TZ-UNMEASURED")), "compiled common determination must not withhold pool tick-zero");
        assert!(!moved_det.contains(&ck("TZ-MEASURED-1")), "compiled common determination must not withhold measured tick-zero");
        assert!(!moved_det.contains(&ck("AMB-1")), "compiled common determination must not withhold pool ambiguous");

        // 3. Determination on a measured tick-zero claim (even with >1 borrowed pool_programs)
        //    must withhold itself, unmeasured (`basis == None`) tick-zero claims, and ambiguous
        //    pool claims, while NEVER blasting unrelated measured open tick-zero claims!
        let (moved_tz, _) = index.moved(&[Key::Determination {
            claim: ck("TZ-MEASURED-1"),
            family: Some([6; 32]),
            pool: Some("kalshi".into()),
        }]);
        assert!(moved_tz.contains(&ck("TZ-MEASURED-1")));
        assert!(moved_tz.contains(&ck("TZ-UNMEASURED")), "first-settlement unmeasured tick-zero must still withhold");
        assert!(!moved_tz.contains(&ck("TZ-MEASURED-2")), "unrelated measured tick-zero claim must NOT be blasted");
        assert!(moved_tz.contains(&ck("AMB-1")), "uncompiled TZ determination must withhold ambiguous pool");

        // 4. Determination on a post-cut / purged listing absent from `by_claim` must NOT blast
        //    measured open tick-zero claims (only unmeasured `basis == None` & ambiguous).
        let (moved_unknown, _) = index.moved(&[Key::Determination {
            claim: ck("POST-CUT-99"),
            family: Some([99; 32]),
            pool: Some("kalshi".into()),
        }]);
        assert!(moved_unknown.contains(&ck("TZ-UNMEASURED")), "post-cut determination must still withhold unmeasured tick-zero");
        assert!(!moved_unknown.contains(&ck("TZ-MEASURED-1")), "post-cut determination must NOT blast measured tick-zero");
        assert!(!moved_unknown.contains(&ck("TZ-MEASURED-2")), "post-cut determination must NOT blast measured tick-zero");
        assert!(moved_unknown.contains(&ck("AMB-1")), "post-cut determination must withhold ambiguous pool");

        // 5. Adversarial soundness: ListingDeclared on UNIQUE-C MUST still withhold ALL pool
        //    tick-zero claims because altering the sole member of a unique-program construction shifts `pool_programs`.
        let (moved_uniq, _) = index.moved(&[Key::Listing(ck("UNIQUE-C"))]);
        assert!(moved_uniq.contains(&ck("UNIQUE-C")));
        assert!(moved_uniq.contains(&ck("TZ-UNMEASURED")), "sole pool program change must withhold unmeasured tick-zero");
        assert!(moved_uniq.contains(&ck("TZ-MEASURED-1")), "sole pool program change must withhold measured tick-zero");
        assert!(moved_uniq.contains(&ck("TZ-MEASURED-2")), "sole pool program change must withhold measured tick-zero");
    }

    #[test]
    fn declared_claims_multi_member_constructions_and_non_observed_listings_do_not_blast_pool() {
        let shared = sample_program(1);
        let declared_unique = sample_program(2);
        let multi_unique = sample_program(3);
        let make = |code: &str,
                    fam: u8,
                    constr: Option<&str>,
                    dep_constr: &str,
                    progs: Vec<Program>,
                    tz: bool,
                    amb: bool,
                    obs: Option<ReadFixing>| {
            let layer_name = format!("L-{code}");
            let layer = Layer::new(&layer_name);
            let span = ByteSpan::new(0, 4).unwrap();
            LoweredClaim {
                claim: ClaimKey { registry: "kalshi market".into(), code: code.into() },
                clause: ClauseId::new(layer.clone(), span).unwrap(),
                edge: format!("E-{code}"),
                construction: constr.map(str::to_owned),
                basis: Some(WallAuthority::Inferred {
                    reader_version: "v1".into(),
                    kind: "k".into(),
                    pairs: 5,
                    disagreements: 0,
                }),
                observation: CoordSpan::new(layer, span).unwrap(),
                fixed: Bindings::new(),
                slots: 0,
                programs: progs.clone(),
                reading: LoweredReading::Collapsed { program: progs[0].clone() },
                observation_term: obs,
                depends: Depends {
                    family: [fam; 32],
                    pool: "kalshi".into(),
                    construction: dep_constr.into(),
                    ancestors: Vec::new(),
                    sources: Vec::new(),
                    tick_zero: tz,
                    ambiguous: amb,
                },
            }
        };
        let relation = LoweredJointRelation {
            claims: vec![
                // Declared claim (`construction: None`) with a unique program & no observation.
                make("DECL-UNIQUE", 1, None, "c-decl", vec![declared_unique], false, false, None),
                // Multi-member induced unique-program construction (2 members, no external sources, no obs).
                make("MULTI-1", 2, Some("c-multi"), "c-multi", vec![multi_unique.clone()], false, false, None),
                make("MULTI-2", 3, Some("c-multi"), "c-multi", vec![multi_unique], false, false, None),
                // Measured tick-zero and ambiguous pool targets that must NOT be blasted.
                make("TZ-OPEN", 4, Some("c-tz"), "c-tz", vec![shared.clone()], true, false, None),
                make("AMB-OPEN", 5, Some("c-amb"), "c-amb", vec![shared], false, true, Some(sample_fixing(false))),
            ],
            ..LoweredJointRelation::default()
        };
        let index = Index::of(&relation);
        let ck = |code: &str| ClaimKey { registry: "kalshi market".into(), code: code.into() };

        // 1. Declared claim (`construction: None`) never enters `pool_programs` and has no observed group.
        let (m_decl, _) = index.moved(&[Key::Listing(ck("DECL-UNIQUE"))]);
        assert!(m_decl.contains(&ck("DECL-UNIQUE")));
        assert!(!m_decl.contains(&ck("TZ-OPEN")), "declared claim must not blast pool tick-zero");
        assert!(!m_decl.contains(&ck("AMB-OPEN")), "non-observed declared claim must not blast pool ambiguous");

        // 2. Listing event on one member of a 2-member unique-program construction cannot empty it
        //    and has no observed group -> must withhold only its construction, never TZ-OPEN or AMB-OPEN.
        let (m_multi, _) = index.moved(&[Key::Listing(ck("MULTI-1"))]);
        assert!(m_multi.contains(&ck("MULTI-1")));
        assert!(m_multi.contains(&ck("MULTI-2")));
        assert!(!m_multi.contains(&ck("TZ-OPEN")), "multi-member listing must not blast pool tick-zero");
        assert!(!m_multi.contains(&ck("AMB-OPEN")), "non-observed construction must not blast pool ambiguous");

        // 3. Adversarial soundness: a Determination on MULTI-1 CAN refute `c-multi`'s unique induced
        //    program -> MUST still withhold TZ-OPEN!
        let (m_multi_det, _) = index.moved(&[Key::Determination {
            claim: ck("MULTI-1"),
            family: Some([2; 32]),
            pool: Some("kalshi".into()),
        }]);
        assert!(m_multi_det.contains(&ck("TZ-OPEN")), "determination on unique induced construction must withhold pool tick-zero");
    }

    #[test]
    fn semgen_for_claims_caches_factor_and_wall_digests_once_with_exact_parity() {
        use crate::semantic::egraph::{Allowed, JointFactor, LoweredWall, NormativeOutcome};
        use exact::amount::ScalarExpr as E;
        use exact::num::Q;
        use std::time::Instant;

        let n_claims = 80usize;
        let n_rows = 400usize;
        let prog = sample_program(1);
        let shared_layer = Layer::new("L-SHARED-EVENT");
        let shared_span = ByteSpan::new(0, 8).unwrap();
        let shared_clause = ClauseId::new(shared_layer.clone(), shared_span).unwrap();
        let shared_coord = CoordSpan::new(shared_layer, shared_span).unwrap();

        let mut claims = Vec::with_capacity(n_claims);
        let mut factor_claims = Vec::with_capacity(n_claims);
        for i in 0..n_claims {
            let ck = ClaimKey { registry: "kalshi market".into(), code: format!("KXTEST-{i:03}") };
            factor_claims.push(ck.clone());
            claims.push(LoweredClaim {
                claim: ck,
                clause: shared_clause.clone(),
                edge: format!("E-{i}"),
                construction: Some("c-shared".into()),
                basis: Some(WallAuthority::Compiled { compiler: "test".into(), evidence: vec!["ev".into()] }),
                observation: shared_coord.clone(),
                fixed: Bindings::new(),
                slots: 0,
                programs: vec![prog.clone()],
                reading: LoweredReading::Collapsed { program: prog.clone() },
                observation_term: None,
                depends: Depends {
                    family: [1; 32],
                    pool: "kalshi".into(),
                    construction: "c-shared".into(),
                    ancestors: Vec::new(),
                    sources: Vec::new(),
                    tick_zero: false,
                    ambiguous: false,
                },
            });
        }
        let rows: Vec<Vec<NormativeOutcome>> = (0..n_rows)
            .map(|r| {
                (0..n_claims)
                    .map(|c| {
                        if (r + c) % 7 == 0 {
                            NormativeOutcome::Cash(Q::one())
                        } else {
                            NormativeOutcome::Cash(Q::zero())
                        }
                    })
                    .collect()
            })
            .collect();
        let relation = LoweredJointRelation {
            claims,
            factors: vec![JointFactor {
                declared_by: None,
                claims: factor_claims.clone(),
                observation: Some(shared_coord.clone()),
                allowed: Allowed::Rows(rows),
                authorities: vec![WallAuthority::Compiled { compiler: "test".into(), evidence: vec!["ev".into()] }],
            }],
            walls: vec![LoweredWall {
                clause: shared_clause,
                edge: "W-0".into(),
                coords: vec![shared_coord],
                predicate: E::Const { value: Q::one() },
                authority: WallAuthority::VenueEnforced { source: "kalshi:excl".into() },
            }],
            ..LoweredJointRelation::default()
        };

        let started = Instant::now();
        let all = semgen_for_claims(&relation, None);
        let elapsed = started.elapsed();
        assert_eq!(all.len(), n_claims);
        assert!(
            elapsed.as_secs_f64() < 1.0,
            "80-claim x 400-row semgen_for_claims should hash each factor once (< 1 s), took {:.3} s",
            elapsed.as_secs_f64()
        );
        // Exact parity check: filtering to 1 claim must produce the identical `(key_hash, state_digest)`.
        for idx in [0usize, 37, n_claims - 1] {
            let single_key = factor_claims[idx].clone();
            let filter = BTreeSet::from([single_key.clone()]);
            let one = semgen_for_claims(&relation, Some(&filter));
            assert_eq!(one.get(&single_key), all.get(&single_key));
        }
    }
}
