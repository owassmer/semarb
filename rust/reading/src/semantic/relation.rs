//! The settlement relation the reader states at a cut (`ACCEPTANCE.md` D3, `docs/SYSTEM_ONE.md`
//! §2): for every listing whose texts the view holds, determined or not, one credal hyperedge
//! whose alternatives are the payout programs its texts can mean, each weighted by the reader;
//! the values its texts write in each slot, as the factual record; and the observation it pays on,
//! unified with every other listing's that provably reads the same one.
//!
//! A listing's candidates are the programs its issuer sources' constructions hold (the version
//! spaces their determinations left, [`crate::semantic::determination`]), each read over this
//! listing's own texts: a program's slot coordinates bind to the bytes this listing's slots
//! write, and a program that reads a coordinate this listing does not write is no reading of it.
//! A listing whose construction has never been determined is read the same way, which is what
//! makes the reading tick-zero: a new listing's payout is the reader's distribution over the
//! programs its issuer already pays by.
//!
//! Two listings read one observation when:
//! - **their texts say so, verbatim** (certified): they are of one construction, declared under
//!   the same parents, and their texts differ only in the slots every one of their programs reads
//!   as a strike. Their texts are then the same words about the same thing with different
//!   strikes, so this can split a class that is one observation, never merge two that are not.
//! - **their issuer's settled history says so** (credal): they are declared under one parent of a
//!   kind under which, for this issuer, every pair of listings both determined stated one value.
//!   That is an inference, counted on the settled pairs that support it, and it enters `K` only;
//!   a kind refuted by one settled pair is no unification at all.
//!
//! No coordinate is ever shared because of how a parent is named: a series is a parent too, and
//! the days of a series are different observations.
//!
//! The reader's softmax is read back as `f32` and enters as the exact dyadic rationals those
//! floats are, normalized to sum to exactly one ([`exact_credal_weights`]).

use std::collections::{BTreeMap, BTreeSet};

use exact::num::Q;

use crate::formula::Program;
use crate::quantity::quantity;
use crate::semantic::determination::{
    edges_of, layout_of, number_text, pool_of_sources, ports, ConstructionPrograms, Governing,
    Port,
};
use crate::semantic::egraph::{
    exact_credal_weights, Allowed, ClaimKey, ClauseId, CoordSpan, CredalAlternative,
    CredalEGraph, HyperEdge, HyperEdgeKind, JointFactor, LoweredJointRelation, NormativeOutcome,
    Stratum, WallAuthority,
};
use crate::semantic::graph::{ByteSpan, TypedEdge};
use crate::semantic::shard::{BodyRecord, CaseRecord, Name, SlotSite, TextRecord};

/// What the reader can read one listing as.
#[derive(Clone)]
pub struct ListingCandidates {
    pub listing: Name,
    /// The listing's first page, whole: the clause its statements live in, and the coordinate
    /// its determination rests on.
    pub clause: ClauseId,
    /// The shape the listing's texts have: their parameters and each page's templates and slot
    /// kinds.
    pub shape: String,
    /// The construction of that shape whose determinations compiled its programs, and how many
    /// determinations they reproduce, where there is one: the listing reads that construction's
    /// version space, not its issuer's other programs.
    pub compiled: Option<(String, usize)>,
    /// The issuer sources whose programs are its candidates.
    pub pool: String,
    pub slots: Vec<CoordSpan>,
    /// What its texts write in each slot, verbatim, and its exact value where it is a number.
    pub writes: Vec<(String, Option<Q>)>,
    /// The agreements the listing is declared under: its event, its series.
    pub parents: Vec<Name>,
    pub programs: Vec<Program>,
    /// Each program's edges over the listing's texts, in `programs`' order.
    pub alternatives: Vec<Vec<TypedEdge>>,
}

impl ListingCandidates {
    pub fn underlying(&self) -> CoordSpan {
        CoordSpan {
            layer: self.clause.layer.clone(),
            bytes: self.clause.bytes,
        }
    }

    pub fn claim(&self) -> ClaimKey {
        ClaimKey {
            registry: self.listing.registry.clone(),
            code: self.listing.code.clone(),
        }
    }

    /// The slots any of the listing's programs reads: its strikes, the payout's parameters. Its
    /// determinations can leave programs that read different ones (a bucket whose upper strike is
    /// always one above its lower is paid by a program of either), so each counts. Any other slot
    /// names what is observed, or nothing, and keeps the listing apart from one that writes it
    /// differently.
    pub fn strikes(&self) -> BTreeSet<usize> {
        let table = ports(self.slots.len());
        let mut strikes = BTreeSet::new();
        for g in &self.programs {
            for name in g.ports() {
                match table.get(name) {
                    Some(Port::Slot(k) | Port::LessSlot(k) | Port::IsSlot(k)) => {
                        strikes.insert(*k);
                    }
                    Some(Port::Stated) | None => {}
                }
            }
        }
        strikes
    }

    /// What identifies the observation from the texts alone: the construction, the parents, and
    /// everything the texts write outside the strikes.
    fn verbatim_observation(&self) -> (String, Vec<Name>, Vec<(usize, String)>) {
        let strikes = self.strikes();
        let mut parents = self.parents.clone();
        parents.sort();
        let others = self
            .writes
            .iter()
            .enumerate()
            .filter(|(k, _)| !strikes.contains(k))
            .map(|(k, (quote, _))| (k, quote.clone()))
            .collect();
        (self.shape.clone(), parents, others)
    }
}

/// How the listings of a view stood for reading, by why.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RelationCensus {
    pub listings: usize,
    /// Listings whose texts state no issuer source, so no construction's programs are theirs.
    pub without_source: usize,
    /// Listings with a source whose constructions hold no program that reads their texts.
    pub without_candidates: usize,
    /// Listings with exactly one program that reads their texts.
    pub single: usize,
    /// Listings with two or more, for the reader to weigh.
    pub competing: usize,
    /// Listings that read governing pages beside their own texts.
    pub with_governing_pages: usize,
}

/// Every listing of a view and the programs that can be its reading. A listing's texts are the
/// latest edition of each of its parameters, by each source, usable at the view's cut.
pub fn candidates(
    texts: &BTreeMap<String, TextRecord>,
    bodies: &BTreeMap<String, BodyRecord>,
    slot_sites: &BTreeMap<String, Vec<SlotSite>>,
    governing: &Governing<'_>,
    constructions: &[ConstructionPrograms],
) -> Result<(Vec<ListingCandidates>, RelationCensus), String> {
    let mut census = RelationCensus::default();
    let mut by_pool: BTreeMap<&str, Vec<&Program>> = BTreeMap::new();
    let mut by_shape: BTreeMap<(&str, &str), Vec<&ConstructionPrograms>> = BTreeMap::new();
    for c in constructions {
        if c.unexplained.is_none() {
            by_pool
                .entry(c.pool.as_str())
                .or_default()
                .extend(c.programs.iter());
            by_shape
                .entry((c.pool.as_str(), c.shape.as_str()))
                .or_default()
                .push(c);
        }
    }
    // The text in force of each (listing, parameter, source): the latest usable edition.
    let mut in_force: BTreeMap<(&Name, &Name, &str, &str), &TextRecord> = BTreeMap::new();
    for t in texts.values() {
        let key = (
            &t.subject_agreement,
            &t.subject_parameter,
            t.stated_by.origin.as_str(),
            t.stated_by.grammar.as_str(),
        );
        match in_force.get(&key) {
            Some(prev)
                if (prev.usable_from.cut_ns, &prev.usable_from.tape, prev.usable_from.seq)
                    >= (t.usable_from.cut_ns, &t.usable_from.tape, t.usable_from.seq) => {}
            Some(_) | None => {
                in_force.insert(key, t);
            }
        }
    }
    let mut by_listing: BTreeMap<&Name, Vec<&TextRecord>> = BTreeMap::new();
    for ((listing, ..), t) in in_force {
        by_listing.entry(listing).or_default().push(t);
    }
    let mut out = Vec::new();
    for (listing, mut listing_texts) in by_listing {
        census.listings += 1;
        listing_texts.sort_by(|a, b| a.id.cmp(&b.id));
        let sources: BTreeSet<&Name> = listing_texts
            .iter()
            .filter_map(|t| t.constituting_source.as_ref())
            .collect();
        let Some(pool) = pool_of_sources(sources.iter().copied()) else {
            census.without_source += 1;
            continue;
        };
        let Some((layout, shape, _)) = layout_of(&listing_texts, slot_sites) else {
            census.without_candidates += 1;
            continue;
        };
        let source_list: Vec<&Name> = sources.iter().copied().collect();
        let parents: BTreeSet<&Name> = listing_texts.iter().flat_map(|t| t.parents.iter()).collect();
        let parent_list: Vec<&Name> = parents.iter().copied().collect();
        let layout = layout.with_governing(governing.pages_for(&source_list, &parent_list)?);
        if !layout.governing().is_empty() {
            census.with_governing_pages += 1;
        }
        let shape = shape.join("|");
        // A listing of a shape one explained construction has compiled reads that construction's
        // programs; any other reads its issuer's programs at tick zero.
        let own = match by_shape.get(&(pool.as_str(), shape.as_str())).map(Vec::as_slice) {
            Some([one]) => Some(*one),
            Some(_) | None => None,
        };
        let pooled: Vec<&Program> = match own {
            Some(c) => c.programs.iter().collect(),
            None => by_pool.get(pool.as_str()).into_iter().flatten().copied().collect(),
        };
        let mut programs = Vec::new();
        let mut alternatives: Vec<Vec<TypedEdge>> = Vec::new();
        for g in pooled {
            let Ok(edges) = edges_of(g, &layout, bodies) else {
                continue;
            };
            if alternatives.contains(&edges) {
                continue;
            }
            alternatives.push(edges);
            programs.push((*g).clone());
        }
        match programs.len() {
            0 => {
                census.without_candidates += 1;
                continue;
            }
            1 => census.single += 1,
            _ => census.competing += 1,
        }
        let first = layout.pages().first().ok_or("a layout with no page")?;
        let body = bodies
            .get(*first)
            .ok_or_else(|| format!("a listing's page `{first}` has no body"))?;
        let clause = ClauseId::new((*first).to_owned(), ByteSpan::new(0, body.text.len())?)?;
        let mut slots = Vec::new();
        let mut writes = Vec::new();
        for (layer, bytes) in layout.slot_spans() {
            let page = bodies
                .get(layer)
                .ok_or_else(|| format!("a slot on a page `{layer}` with no body"))?;
            let quote = page
                .text
                .get(bytes.clone())
                .ok_or("a slot outside its page")?
                .to_owned();
            writes.push((quote.clone(), quantity(&quote)));
            slots.push(CoordSpan::new(
                layer.to_owned(),
                ByteSpan::new(bytes.start, bytes.end)?,
            )?);
        }
        out.push(ListingCandidates {
            listing: listing.clone(),
            clause,
            compiled: own.map(|c| (c.construction.clone(), c.cases)),
            shape,
            pool,
            slots,
            writes,
            parents: parents.into_iter().cloned().collect(),
            programs,
            alternatives,
        });
    }
    Ok((out, census))
}

/// How often, for one issuer, listings declared under one parent of a kind stated one value when
/// both were determined: the settled pairs, and how many of them disagreed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PairCounts {
    pub pairs: u64,
    pub disagreements: u64,
}

/// For each issuer pool and each kind of parent (its registry), whether its listings under one
/// parent read one observation, counted on every pair of them both determined: one pair stating
/// two values refutes the kind for the pool.
pub fn observation_counts(
    cases: &[CaseRecord],
    texts: &BTreeMap<String, TextRecord>,
) -> Result<BTreeMap<(String, String), PairCounts>, String> {
    // Each determined listing's stated value (exact where it is a number), its pool and parents.
    let mut stated: BTreeMap<&Name, (String, String, BTreeSet<&Name>)> = BTreeMap::new();
    for case in cases {
        let Some(text) = case.stated_underlying_text.as_ref() else {
            continue;
        };
        let Some(pool) = pool_of_sources(&case.families.sources) else {
            continue;
        };
        let value = match &case.stated_underlying_exact {
            Some(exact) => match quantity(exact) {
                Some(q) => number_text(&q),
                None => text.clone(),
            },
            None => text.clone(),
        };
        let mut parents: BTreeSet<&Name> = case.families.parents.iter().collect();
        for id in &case.texts {
            if let Some(t) = texts.get(id) {
                parents.extend(t.parents.iter());
            }
        }
        stated.insert(&case.listing, (pool, value, parents));
    }
    let mut under: BTreeMap<(&str, &Name), Vec<&str>> = BTreeMap::new();
    for (pool, value, parents) in stated.values() {
        for parent in parents {
            under
                .entry((pool.as_str(), *parent))
                .or_default()
                .push(value.as_str());
        }
    }
    let mut out: BTreeMap<(String, String), PairCounts> = BTreeMap::new();
    for ((pool, parent), values) in under {
        let counts = out
            .entry((pool.to_owned(), parent.registry.clone()))
            .or_default();
        for (i, a) in values.iter().enumerate() {
            for b in values.iter().skip(i + 1) {
                counts.pairs = counts.pairs.checked_add(1).ok_or("pair count overflow")?;
                if a != b {
                    counts.disagreements = counts
                        .disagreements
                        .checked_add(1)
                        .ok_or("disagreement count overflow")?;
                }
            }
        }
    }
    Ok(out)
}

/// The kind of inferred wall a parent of registry `registry` states, for the reader's counts.
fn parent_kind(registry: &str) -> String {
    format!("listings under one {registry} read one observation")
}

/// The credal hypergraph of a view's readings. One clause per listing's first page holds, for
/// each listing it carries: its reading with the reader's weights over its programs, what its
/// texts write in each numeric slot, its verbatim unification with the first listing that reads
/// the same observation by its texts, and, where its issuer's settled history supports it, its
/// inferred unification with the first listing under the same parent. `weights[i]` are the
/// reader's probabilities over `listings[i].programs`; `version` names the reader and compiler
/// that stated all of it; `counts` are [`observation_counts`] over the view's determinations.
pub fn relation(
    listings: &[ListingCandidates],
    weights: &[Vec<f32>],
    version: &str,
    counts: &BTreeMap<(String, String), PairCounts>,
) -> Result<CredalEGraph, String> {
    if listings.len() != weights.len() {
        return Err("one weight vector per listing".into());
    }
    if version.is_empty() {
        return Err("a relation stated by no reader version".into());
    }
    // The first listing, by clause, of each verbatim observation and of each parent.
    type Verbatim = (String, Vec<Name>, Vec<(usize, String)>);
    let mut verbatim: BTreeMap<Verbatim, &ListingCandidates> = BTreeMap::new();
    let mut anchors: BTreeMap<(&str, &Name), &ListingCandidates> = BTreeMap::new();
    for l in listings {
        match verbatim.get(&l.verbatim_observation()) {
            Some(prev) if prev.clause <= l.clause => {}
            Some(_) | None => {
                verbatim.insert(l.verbatim_observation(), l);
            }
        }
        for p in &l.parents {
            match anchors.get(&(l.pool.as_str(), p)) {
                Some(prev) if prev.clause <= l.clause => {}
                Some(_) | None => {
                    anchors.insert((l.pool.as_str(), p), l);
                }
            }
        }
    }
    // Listings whose first pages are byte-identical share the clause (one text, one coordinate);
    // each states its own reading under its own name.
    let mut by_clause: BTreeMap<ClauseId, Vec<HyperEdge>> = BTreeMap::new();
    for (l, w) in listings.iter().zip(weights) {
        if w.len() != l.programs.len() {
            return Err(format!(
                "{} weights for {} programs of `{} {}`",
                w.len(),
                l.programs.len(),
                l.listing.registry,
                l.listing.code
            ));
        }
        let exact = exact_credal_weights(w)?;
        let mut coords = vec![l.underlying()];
        coords.extend(l.slots.iter().cloned());
        let edges = by_clause.entry(l.clause.clone()).or_default();
        let id = |what: &str| format!("{what} {} {}", l.listing.registry, l.listing.code);
        edges.push(HyperEdge {
            id: id("reading"),
            stratum: Stratum::NormativeConsequence,
            kind: HyperEdgeKind::NormativeReading {
                claim: l.claim(),
                construction: l.compiled.as_ref().map(|(c, _)| c.clone()),
                basis: match &l.compiled {
                    Some((c, cases)) => Some(WallAuthority::Inferred {
                        reader_version: version.to_owned(),
                        kind: format!("programs induced from the settled determinations of {c}"),
                        pairs: u64::try_from(*cases).map_err(|_| "a case count")?,
                        disagreements: 0,
                    }),
                    None => None,
                },
                coords,
                alternatives: l
                    .programs
                    .iter()
                    .zip(exact)
                    .enumerate()
                    .map(|(i, (program, weight))| CredalAlternative {
                        label: format!("{version} program {i}"),
                        weight,
                        program: program.clone(),
                    })
                    .collect(),
            },
        });
        for (k, (span, (_, value))) in l.slots.iter().zip(&l.writes).enumerate() {
            let Some(value) = value else {
                continue;
            };
            let edge_id = format!("writes slot{k} {}", span.layer);
            if edges.iter().any(|e| e.id == edge_id) {
                continue;
            }
            edges.push(HyperEdge {
                id: edge_id,
                stratum: Stratum::FactualRecord,
                kind: HyperEdgeKind::FactualObservation {
                    coord: span.clone(),
                    value: value.clone(),
                },
            });
        }
        let anchor = verbatim
            .get(&l.verbatim_observation())
            .ok_or("a verbatim observation with no first listing")?;
        if anchor.clause != l.clause {
            edges.push(HyperEdge {
                id: id("verbatim observation"),
                stratum: Stratum::DefinitionalEquality,
                kind: HyperEdgeKind::CoordinateUnify {
                    left: anchor.underlying(),
                    right: l.underlying(),
                    authority: WallAuthority::Compiled {
                        compiler: version.to_owned(),
                        evidence: vec![String::from(&anchor.clause.layer), String::from(&l.clause.layer)],
                    },
                },
            });
        }
        for p in &l.parents {
            let Some(c) = counts.get(&(l.pool.clone(), p.registry.clone())) else {
                continue;
            };
            if c.pairs == 0 || c.disagreements > 0 {
                continue;
            }
            let anchor = anchors
                .get(&(l.pool.as_str(), p))
                .ok_or("a parent with no first listing")?;
            let edge_id = format!("observation under {} {}", p.registry, p.code);
            if anchor.clause == l.clause || edges.iter().any(|e| e.id == edge_id) {
                continue;
            }
            edges.push(HyperEdge {
                id: edge_id,
                stratum: Stratum::NormativeConsequence,
                kind: HyperEdgeKind::CoordinateUnify {
                    left: anchor.underlying(),
                    right: l.underlying(),
                    authority: WallAuthority::Inferred {
                        reader_version: version.to_owned(),
                        kind: parent_kind(&p.registry),
                        pairs: c.pairs,
                        disagreements: c.disagreements,
                    },
                },
            });
        }
    }
    let mut graph = CredalEGraph::default();
    for (clause, edges) in by_clause {
        graph.apply_clause_delta(clause, edges)?;
    }
    Ok(graph)
}

/// What the recorded settlements say of a set of factors: how many factors had every claim
/// determined, and each one whose realized resolution its rows do not allow, with that row.
#[derive(Clone, Default)]
pub struct FactorCheck {
    pub checked: usize,
    pub violations: Vec<(Vec<ClaimKey>, Vec<Q>)>,
}

/// Hold every factor whose claims have all been determined to its rows: the row the issuer's
/// determinations realized must be one the factor allows (`ACCEPTANCE.md` D4). `paid` is what one
/// contract of each determined claim paid.
pub fn check_factors(factors: &[JointFactor], paid: &BTreeMap<ClaimKey, Q>) -> FactorCheck {
    let mut check = FactorCheck::default();
    for f in factors {
        let realized: Option<Vec<Q>> = f.claims.iter().map(|c| paid.get(c).cloned()).collect();
        let Some(realized) = realized else {
            continue;
        };
        check.checked += 1;
        let held = match &f.allowed {
            Allowed::Rows(rows) => {
                let row: Vec<NormativeOutcome> =
                    realized.iter().cloned().map(NormativeOutcome::Cash).collect();
                rows.contains(&row)
            }
            // The last claim paid what the program pays at what its legs paid.
            Allowed::Function { program } => {
                let mut legs = crate::formula::Bindings::new();
                match realized.split_last() {
                    Some((last, before)) => {
                        for (i, leg) in before.iter().enumerate() {
                            legs.insert(format!("leg{i}"), leg.clone());
                        }
                        match program.evaluate(&legs) {
                            Ok(awards) => awards.len() == 1 && awards.values().all(|a| a == last),
                            Err(_) => false,
                        }
                    }
                    None => false,
                }
            }
        };
        if !held {
            check.violations.push((f.claims.clone(), realized));
        }
    }
    check
}

/// The factors of a lowered relation, certified then credal, for one check.
pub fn all_factors(lowered: &LoweredJointRelation) -> impl Iterator<Item = &JointFactor> {
    lowered.factors.iter().chain(&lowered.credal_factors)
}
