//! The settlement relation the reader states at a cut (`ACCEPTANCE.md` D3, `docs/SYSTEM_ONE.md`
//! §2): for every listing whose texts the view holds, determined or not, one credal hyperedge
//! whose alternatives are the payout programs its texts can mean, each weighted by the reader;
//! and for every event, one coordinate the listings declared under it rest on.
//!
//! A listing's candidates are the programs its issuer sources' constructions hold (the version
//! spaces their determinations left, [`crate::semantic::determination`]), each read over this
//! listing's own texts: a program's slot coordinates bind to the bytes this listing's slots
//! write, and a program that reads a coordinate this listing does not write is no reading of it.
//! A listing whose construction has never been determined is read the same way, which is what
//! makes the reading tick-zero: a new listing's payout is the reader's distribution over the
//! programs its issuer already pays by.
//!
//! The reader's softmax is read back as `f32` and enters as the exact dyadic rationals those
//! floats are, normalized to sum to exactly one ([`exact_credal_weights`]). Each listing is one
//! clause of the [`CredalEGraph`]: its reading at the normative stratum, and, for each event it
//! is declared under, the venue's statement that its determination rests on the event's one
//! coordinate (a definitional unification with the event's first listing, under the venue's
//! authority). Retracting a listing retracts both.

use std::collections::{BTreeMap, BTreeSet};

use crate::formula::Graph;
use crate::semantic::determination::{
    edges_of, layout_of, pool_of_sources, ConstructionPrograms, Governing,
};
use crate::semantic::egraph::{
    exact_credal_weights, ClauseId, CoordSpan, CredalAlternative, CredalEGraph, HyperEdge,
    HyperEdgeKind, Stratum, WallAuthority,
};
use crate::semantic::graph::{ByteSpan, TypedEdge};
use crate::semantic::shard::{BodyRecord, Name, SlotSite, TextRecord};

/// What the reader can read one listing as.
#[derive(Clone)]
pub struct ListingCandidates {
    pub listing: Name,
    /// The listing's first page, whole: the clause its statements live in, and the coordinate
    /// its determination rests on.
    pub clause: ClauseId,
    pub slots: Vec<CoordSpan>,
    /// The events the listing is declared under.
    pub events: Vec<Name>,
    pub programs: Vec<Graph>,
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
    let mut by_pool: BTreeMap<&str, Vec<&Graph>> = BTreeMap::new();
    for c in constructions {
        if c.unexplained.is_none() {
            by_pool
                .entry(c.pool.as_str())
                .or_default()
                .extend(c.programs.iter());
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
        let Some((layout, _, _)) = layout_of(&listing_texts, slot_sites) else {
            census.without_candidates += 1;
            continue;
        };
        let source_list: Vec<&Name> = sources.iter().copied().collect();
        let parents: BTreeSet<&Name> = listing_texts.iter().flat_map(|t| t.parents.iter()).collect();
        let parent_list: Vec<&Name> = parents.into_iter().collect();
        let layout = layout.with_governing(governing.pages_for(&source_list, &parent_list)?);
        if !layout.governing().is_empty() {
            census.with_governing_pages += 1;
        }
        let mut programs = Vec::new();
        let mut alternatives: Vec<Vec<TypedEdge>> = Vec::new();
        for g in by_pool.get(pool.as_str()).into_iter().flatten() {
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
        for (layer, bytes) in layout.slot_spans() {
            slots.push(CoordSpan::new(
                layer.to_owned(),
                ByteSpan::new(bytes.start, bytes.end)?,
            )?);
        }
        let mut events: Vec<Name> = listing_texts
            .iter()
            .flat_map(|t| t.parents.iter().cloned())
            .collect();
        events.sort();
        events.dedup();
        out.push(ListingCandidates {
            listing: listing.clone(),
            clause,
            slots,
            events,
            programs,
            alternatives,
        });
    }
    Ok((out, census))
}

/// The credal hypergraph of a view's readings: one clause per listing, holding its reading with
/// the reader's weights over its programs and its unification with each of its events' first
/// listing. `weights[i]` are the reader's probabilities over `listings[i].programs`.
pub fn relation(
    listings: &[ListingCandidates],
    weights: &[Vec<f32>],
    reader_version: &str,
) -> Result<CredalEGraph, String> {
    if listings.len() != weights.len() {
        return Err("one weight vector per listing".into());
    }
    // Each event's first listing, by clause, carries the event's coordinate.
    let mut anchors: BTreeMap<&Name, &ListingCandidates> = BTreeMap::new();
    for l in listings {
        for e in &l.events {
            match anchors.get(e) {
                Some(prev) if prev.clause <= l.clause => {}
                Some(_) | None => {
                    anchors.insert(e, l);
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
        edges.push(HyperEdge {
            id: format!("reading {} {}", l.listing.registry, l.listing.code),
            stratum: Stratum::NormativeConsequence,
            kind: HyperEdgeKind::NormativeReading {
                coords,
                alternatives: l
                    .programs
                    .iter()
                    .zip(exact)
                    .enumerate()
                    .map(|(i, (program, weight))| CredalAlternative {
                        label: format!("{reader_version} program {i}"),
                        weight,
                        program: program.clone(),
                    })
                    .collect(),
            },
        });
        for e in &l.events {
            let anchor = anchors.get(e).ok_or("an event with no first listing")?;
            let id = format!("event {} {}", e.registry, e.code);
            if anchor.clause == l.clause || edges.iter().any(|x| x.id == id) {
                continue;
            }
            edges.push(HyperEdge {
                id,
                stratum: Stratum::DefinitionalEquality,
                kind: HyperEdgeKind::CoordinateUnify {
                    left: anchor.underlying(),
                    right: l.underlying(),
                    authority: WallAuthority::VenueEnforced {
                        source: format!("{} {}", e.registry, e.code),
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
