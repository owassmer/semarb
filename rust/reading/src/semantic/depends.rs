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

use super::egraph::{ClaimKey, ClauseId, CoordSpan, LoweredJointRelation};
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
    /// Every listing of an issuer pool read at tick zero.
    TickZero(String),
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
        out.push(Key::Listing(ClaimKey { registry, code }));
        if let Some((family, _)) = super::live::family_of(view, target) {
            out.push(Key::Family(family));
        }
    } else if let Event::Determination { listing, .. } | Event::SettlementFinalized { listing } = event {
        let Some((registry, code)) = scoped(listing.id()) else {
            return;
        };
        out.push(Key::Listing(ClaimKey { registry, code }));
        if let Some((family, pool)) = super::live::family_of(view, listing) {
            out.push(Key::Family(family));
            out.push(Key::TickZero(pool.clone()));
            out.push(Key::Ambiguous(pool));
        }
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
                        keys.push(Key::TickZero(d.pool.clone()));
                        keys.push(Key::Ambiguous(d.pool.clone()));
                    }
                }
                Key::Ancestor(_) => {
                    for &slot in self.by_key.get(&hashed(&key)).into_iter().flatten() {
                        mark(slot, &mut marked, &mut pending);
                        let d = &rows[slot].2;
                        keys.push(Key::Family(d.family));
                        keys.push(Key::Construction(d.construction.clone()));
                        keys.push(Key::TickZero(d.pool.clone()));
                        keys.push(Key::Ambiguous(d.pool.clone()));
                    }
                }
                Key::Family(_) | Key::Construction(_) => {
                    for &slot in self.by_key.get(&hashed(&key)).into_iter().flatten() {
                        mark(slot, &mut marked, &mut pending);
                        let pool = &rows[slot].2.pool;
                        keys.push(Key::TickZero(pool.clone()));
                        keys.push(Key::Ambiguous(pool.clone()));
                    }
                }
                Key::Source(_) | Key::TickZero(_) | Key::Ambiguous(_) => {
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
