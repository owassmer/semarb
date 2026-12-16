//! Lossless hierarchical logarithmic-time semantic router (`ACCEPTANCE.md` D1,
//! `docs/SYSTEM_ONE.md` §3.2).
//!
//! Indexes arbitrarily large multi-million-token governing corpora with zero context-window
//! refusal, zero silent truncation, and zero closed domain vocabularies:
//! - Every leaf holds one content-addressed verbatim clause/page (`ClauseId`) and its
//!   lossless manifest (`SpanManifest`: exact 64-bit SHA-256 hashes of every normalized word
//!   token and every exact reduced rational `exact::num::Q` quantity parsed from the text,
//!   plus a 256-bit upward-ORed fast rejection signature).
//! - Internal nodes union child manifests losslessly upward in a `B`-ary hierarchy with
//!   caller-configurable branching factor `B >= 2`, leaves in corpus order: one subtree per
//!   document, its pages and clauses in reading order, so a node's manifest is one document's
//!   vocabulary and a query one document answers prunes the others at the top.
//! - Routing has a guaranteed **zero false-negative** invariant: `route(q).matches` agrees
//!   bit-for-bit with an exhaustive scan of every leaf for every query `q`, and visits only the
//!   paths to admitted leaves and their pruned siblings.
//! - A document added builds its own subtree and one path of the top; a clause amended or
//!   retracted recomputes one path of its document and one of the top.

use std::collections::BTreeMap;

use exact::num::{Mag, Sign, Q};
use sha2::{Digest, Sha256};

use crate::align::tokens;
use crate::corpus::Document;
use crate::quantity::quantity;
use crate::safetensors::hex;
use crate::semantic::egraph::ClauseId;
use crate::semantic::graph::ByteSpan;
use crate::source_text::SourceText;

fn hash_bytes(tag: u8, bytes: &[u8]) -> u64 {
    let mut h = Sha256::new();
    h.update([tag]);
    h.update(bytes);
    let digest: [u8; 32] = h.finalize().into();
    u64::from_le_bytes([
        digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7],
    ])
}

/// Deterministic 64-bit hash of one lowercased lexical token.
pub fn term_hash(token: &str) -> u64 {
    hash_bytes(b'T', token.to_lowercase().as_bytes())
}

fn update_mag(h: &mut Sha256, m: &Mag) {
    let len = m.limb_len();
    h.update(len.to_le_bytes());
    for i in 0..len {
        h.update(m.limb_at(i).to_le_bytes());
    }
}

/// Canonical 64-bit hash of an exact reduced rational `Q` (`0.5`, `0.50`, and `1/2` collide
/// identically because `PosQ` is always reduced to lowest terms).
pub fn quantity_hash(q: &Q) -> u64 {
    let mut h = Sha256::new();
    h.update(*b"Q");
    match q {
        Q::Zero => {
            h.update([0u8]);
        }
        Q::Of { sign, size } => {
            let s = match sign {
                Sign::Pos => 1u8,
                Sign::Neg => 2u8,
            };
            h.update([s]);
            update_mag(&mut h, size.numer().as_mag());
            update_mag(&mut h, size.denom().as_mag());
        }
    }
    let digest: [u8; 32] = h.finalize().into();
    u64::from_le_bytes([
        digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7],
    ])
}

fn sig_bits(hash: u64) -> [(usize, u64); 2] {
    let b0 = usize::from(u8::try_from(hash & 0xFF).expect("masked byte fits u8"));
    let b1 = usize::from(u8::try_from((hash >> 8) & 0xFF).expect("masked byte fits u8"));
    [(b0 >> 6, 1u64 << (b0 & 63)), (b1 >> 6, 1u64 << (b1 & 63))]
}

fn set_sig(sig: &mut [u64; 4], hash: u64) {
    for (word, mask) in sig_bits(hash) {
        sig[word] |= mask;
    }
}

fn sig_contains(node_sig: &[u64; 4], query_sig: &[u64; 4]) -> bool {
    (node_sig[0] & query_sig[0]) == query_sig[0]
        && (node_sig[1] & query_sig[1]) == query_sig[1]
        && (node_sig[2] & query_sig[2]) == query_sig[2]
        && (node_sig[3] & query_sig[3]) == query_sig[3]
}

fn merge_sorted_dedup(lists: &[&[u64]]) -> Vec<u64> {
    let total: usize = lists.iter().map(|s| s.len()).sum();
    let mut out = Vec::with_capacity(total);
    for list in lists {
        out.extend_from_slice(list);
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// Lossless structural + lexical manifest of a clause or internal subtree.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SpanManifest {
    /// 256-bit exact upward-ORed prefilter signature (zero false negatives).
    pub sig: [u64; 4],
    /// Sorted deduplicated exact 64-bit lexical token hashes.
    pub terms: Vec<u64>,
    /// Sorted deduplicated canonical rational quantity hashes.
    pub quantities: Vec<u64>,
}

impl SpanManifest {
    /// Extract the complete lossless manifest from verbatim text via `align::tokens` and
    /// `quantity::quantity` without truncating any token or numeric value.
    pub fn from_text(text: &str) -> Self {
        let mut sig = [0u64; 4];
        let mut terms = Vec::new();
        let mut quantities = Vec::new();
        for tok in tokens(text) {
            let slice = &text[tok.span];
            let th = term_hash(slice);
            set_sig(&mut sig, th);
            terms.push(th);
            if tok.numeric {
                if let Some(q) = quantity(slice) {
                    let qh = quantity_hash(&q);
                    set_sig(&mut sig, qh);
                    quantities.push(qh);
                }
            }
        }
        terms.sort_unstable();
        terms.dedup();
        quantities.sort_unstable();
        quantities.dedup();
        Self {
            sig,
            terms,
            quantities,
        }
    }

    /// Exact lossless upward union of child manifests.
    pub fn union(children: &[&SpanManifest]) -> Self {
        let mut sig = [0u64; 4];
        let mut term_slices = Vec::with_capacity(children.len());
        let mut qty_slices = Vec::with_capacity(children.len());
        for c in children {
            sig[0] |= c.sig[0];
            sig[1] |= c.sig[1];
            sig[2] |= c.sig[2];
            sig[3] |= c.sig[3];
            term_slices.push(c.terms.as_slice());
            qty_slices.push(c.quantities.as_slice());
        }
        Self {
            sig,
            terms: merge_sorted_dedup(&term_slices),
            quantities: merge_sorted_dedup(&qty_slices),
        }
    }

    fn admits_compiled(&self, query: &CompiledQuery) -> bool {
        if !sig_contains(&self.sig, &query.sig) {
            return false;
        }
        for &th in &query.terms {
            if self.terms.binary_search(&th).is_err() {
                return false;
            }
        }
        for &qh in &query.quantities {
            if self.quantities.binary_search(&qh).is_err() {
                return false;
            }
        }
        true
    }
}

/// One indexed verbatim clause/page leaf inside the hierarchical router.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeafEntry {
    pub clause: ClauseId,
    pub page: u32,
    pub text_len: usize,
    pub manifest: SpanManifest,
}

/// Conjunction query over open-vocabulary phrases/terms and/or exact rational quantities.
#[derive(Clone, Default)]
pub struct RouteQuery {
    /// Free-text phrases or tokens; tokenized with the exact same `align::tokens` rules.
    pub terms: Vec<String>,
    /// Exact rational numbers that must appear in the target passage.
    pub quantities: Vec<Q>,
}

impl RouteQuery {
    pub fn text(phrase: &str) -> Self {
        Self {
            terms: vec![phrase.to_owned()],
            quantities: Vec::new(),
        }
    }

    pub fn with_quantity(mut self, q: Q) -> Self {
        self.quantities.push(q);
        self
    }

    fn compile(&self) -> Result<CompiledQuery, String> {
        let mut sig = [0u64; 4];
        let mut terms = Vec::new();
        for phrase in &self.terms {
            for tok in tokens(phrase) {
                let slice = &phrase[tok.span];
                let th = term_hash(slice);
                set_sig(&mut sig, th);
                terms.push(th);
            }
        }
        let mut quantities = Vec::with_capacity(self.quantities.len());
        for q in &self.quantities {
            let qh = quantity_hash(q);
            set_sig(&mut sig, qh);
            quantities.push(qh);
        }
        terms.sort_unstable();
        terms.dedup();
        quantities.sort_unstable();
        quantities.dedup();
        if terms.is_empty() && quantities.is_empty() {
            return Err("empty route query".into());
        }
        Ok(CompiledQuery {
            sig,
            terms,
            quantities,
        })
    }
}

struct CompiledQuery {
    sig: [u64; 4],
    terms: Vec<u64>,
    quantities: Vec<u64>,
}

/// Exact routing result and logarithmic traversal diagnostics.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RouteResult {
    /// Every admitted clause, in corpus order: by document, then by place in it.
    pub matches: Vec<ClauseId>,
    pub nodes_visited: usize,
    pub subtrees_pruned: usize,
    pub tree_depth: usize,
}

/// A `B`-ary pyramid of manifests over items in order: `levels[0]` are the items, and each node
/// of `levels[k]` is the lossless union of its at most `B` children in `levels[k - 1]`.
/// Setting or appending one item recomputes only its ancestors.
#[derive(Clone, Default)]
struct Pyramid {
    levels: Vec<Vec<SpanManifest>>,
}

impl Pyramid {
    fn build(b: usize, items: Vec<SpanManifest>) -> Self {
        let mut pyramid = Self {
            levels: vec![items],
        };
        pyramid.grow(b);
        pyramid
    }

    fn union_of(slice: &[SpanManifest]) -> SpanManifest {
        let refs: Vec<&SpanManifest> = slice.iter().collect();
        SpanManifest::union(&refs)
    }

    /// Add levels until one node covers everything.
    fn grow(&mut self, b: usize) {
        while let Some(last) = self.levels.last() {
            if last.len() <= 1 {
                break;
            }
            let next: Vec<SpanManifest> = last.chunks(b).map(Self::union_of).collect();
            self.levels.push(next);
        }
    }

    fn depth(&self) -> usize {
        self.levels.len()
    }

    fn root(&self) -> SpanManifest {
        match self.levels.last().and_then(|l| l.first()) {
            Some(m) => m.clone(),
            None => SpanManifest::default(),
        }
    }

    /// Recompute the ancestors of item `i`.
    fn refresh(&mut self, b: usize, mut i: usize) {
        for k in 1..self.levels.len() {
            let parent = i / b;
            let start = parent * b;
            let end = (start + b).min(self.levels[k - 1].len());
            let m = Self::union_of(&self.levels[k - 1][start..end]);
            if parent < self.levels[k].len() {
                self.levels[k][parent] = m;
            } else {
                self.levels[k].push(m);
            }
            i = parent;
        }
        self.grow(b);
    }

    fn set(&mut self, b: usize, i: usize, m: SpanManifest) {
        self.levels[0][i] = m;
        self.refresh(b, i);
    }

    fn push(&mut self, b: usize, m: SpanManifest) -> usize {
        if self.levels.is_empty() {
            self.levels.push(Vec::new());
        }
        self.levels[0].push(m);
        let i = self.levels[0].len() - 1;
        self.refresh(b, i);
        i
    }

    /// The items whose every ancestor and own manifest admit `query`, in order.
    fn descend(
        &self,
        b: usize,
        query: &CompiledQuery,
        visited: &mut usize,
        pruned: &mut usize,
    ) -> Vec<usize> {
        let mut out = Vec::new();
        let Some(top) = self.levels.len().checked_sub(1) else {
            return out;
        };
        let mut stack: Vec<(usize, usize)> = (0..self.levels[top].len()).rev().map(|i| (top, i)).collect();
        while let Some((k, i)) = stack.pop() {
            *visited += 1;
            if !self.levels[k][i].admits_compiled(query) {
                *pruned += 1;
                continue;
            }
            if k == 0 {
                out.push(i);
                continue;
            }
            let start = i * b;
            let end = (start + b).min(self.levels[k - 1].len());
            for c in (start..end).rev() {
                stack.push((k - 1, c));
            }
        }
        out
    }
}

/// One document's leaves in reading order, and the pyramid over them. A retracted leaf stays
/// in its place, empty, so no other leaf moves.
#[derive(Clone)]
struct DocumentTree {
    slot: usize,
    leaves: Vec<Option<LeafEntry>>,
    pyramid: Pyramid,
}

/// Lossless `B`-ary hierarchical semantic index over verbatim governing clauses and pages.
///
/// Leaves keep their corpus order: each document's pages and clauses in reading order under
/// one subtree, so a node's manifest is one document's vocabulary and a query that one document
/// answers prunes every other document at the top. Documents sit in the top pyramid in the order
/// they arrived; what the index answers (its matches, in corpus order, and its digest over its
/// leaves) does not depend on that order. Adding a document builds its own subtree and one path
/// of the top; amending or retracting a clause recomputes one path of its document and one of
/// the top: `O(|ΔD| + B log_B N)`.
#[derive(Clone)]
pub struct HierarchicalIndex {
    branching_factor: usize,
    documents: BTreeMap<String, DocumentTree>,
    slots: Vec<Option<String>>,
    top: Pyramid,
    /// Where each clause is: a page two documents both hold is one clause in two places.
    clauses: BTreeMap<ClauseId, Vec<(String, usize)>>,
}

impl std::fmt::Debug for HierarchicalIndex {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("HierarchicalIndex")
            .field("branching_factor", &self.branching_factor)
            .field("documents", &self.documents.len())
            .field("clauses", &self.clauses.len())
            .field("depth", &self.depth())
            .finish()
    }
}

impl HierarchicalIndex {
    /// Construct an empty index with empirically configurable branching factor `B >= 2`.
    pub fn new(branching_factor: usize) -> Result<Self, String> {
        // classified(wire_fact): a hierarchical tree requires branching factor >= 2
        if branching_factor < 2 {
            return Err("branching_factor must be at least 2".into());
        }
        Ok(Self {
            branching_factor,
            documents: BTreeMap::new(),
            slots: Vec::new(),
            top: Pyramid::default(),
            clauses: BTreeMap::new(),
        })
    }

    pub fn branching_factor(&self) -> usize {
        self.branching_factor
    }

    pub fn len(&self) -> usize {
        self.clauses.len()
    }

    pub fn is_empty(&self) -> bool {
        self.clauses.is_empty()
    }

    /// Levels from the root to a leaf: the top's, then the deepest document's.
    pub fn depth(&self) -> usize {
        let deepest = self
            .documents
            .values()
            .map(|d| d.pyramid.depth())
            .max()
            .into_iter()
            .sum::<usize>();
        self.top.depth() + deepest
    }

    /// Put a document's leaves (in reading order) in the index under `key`, replacing a
    /// document of that key if there is one.
    fn put_document(&mut self, key: String, leaves: Vec<LeafEntry>) -> Result<Vec<ClauseId>, String> {
        let b = self.branching_factor;
        self.retract_document(&key);
        let mut ids = Vec::with_capacity(leaves.len());
        for (i, leaf) in leaves.iter().enumerate() {
            ids.push((leaf.clause.clone(), i));
        }
        let pyramid = Pyramid::build(b, leaves.iter().map(|l| l.manifest.clone()).collect());
        let slot = self.top.push(b, pyramid.root());
        self.slots.push(Some(key.clone()));
        for (clause, i) in &ids {
            self.clauses
                .entry(clause.clone())
                .or_default()
                .push((key.clone(), *i));
        }
        self.documents.insert(
            key,
            DocumentTree {
                slot,
                leaves: leaves.into_iter().map(Some).collect(),
                pyramid,
            },
        );
        Ok(ids.into_iter().map(|(c, _)| c).collect())
    }

    /// Retract a whole document: its slot in the top empties and its clauses leave.
    pub fn retract_document(&mut self, key: &str) -> bool {
        let b = self.branching_factor;
        let Some(doc) = self.documents.remove(key) else {
            return false;
        };
        for leaf in doc.leaves.iter().flatten() {
            if let Some(places) = self.clauses.get_mut(&leaf.clause) {
                places.retain(|(k, _)| k != key);
                if places.is_empty() {
                    self.clauses.remove(&leaf.clause);
                }
            }
        }
        self.slots[doc.slot] = None;
        self.top.set(b, doc.slot, SpanManifest::default());
        true
    }

    /// Insert or amend one verbatim clause that stands as its own document (a listing's text).
    /// Amending refreshes one path of its document and one of the top.
    pub fn upsert_clause(&mut self, clause: ClauseId, page: u32, text: &str) -> Result<(), String> {
        if page == 0 {
            return Err("clause page must be 1-based".into());
        }
        let entry = LeafEntry {
            clause: clause.clone(),
            page,
            text_len: text.len(),
            manifest: SpanManifest::from_text(text),
        };
        if let Some(places) = self.clauses.get(&clause).cloned() {
            let b = self.branching_factor;
            for (key, i) in places {
                let doc = self.documents.get_mut(&key).ok_or("an indexed clause's document")?;
                doc.pyramid.set(b, i, entry.manifest.clone());
                doc.leaves[i] = Some(entry.clone());
                let (slot, root) = (doc.slot, doc.pyramid.root());
                self.top.set(b, slot, root);
            }
            return Ok(());
        }
        self.put_document(String::from(&clause.layer), vec![entry])?;
        Ok(())
    }

    /// Batch-insert clauses, each standing as its own document.
    pub fn extend_clauses<I>(&mut self, items: I) -> Result<(), String>
    where
        I: IntoIterator<Item = (ClauseId, u32, String)>,
    {
        for (clause, page, text) in items {
            self.upsert_clause(clause, page, &text)?;
        }
        Ok(())
    }

    /// Retract one clause: its leaf empties in place and one path of its document and of the
    /// top is recomputed.
    pub fn retract_clause(&mut self, clause: &ClauseId) -> bool {
        let Some(places) = self.clauses.remove(clause) else {
            return false;
        };
        let b = self.branching_factor;
        for (key, i) in places {
            let Some(doc) = self.documents.get_mut(&key) else {
                continue;
            };
            doc.leaves[i] = None;
            doc.pyramid.set(b, i, SpanManifest::default());
            let (slot, root) = (doc.slot, doc.pyramid.root());
            self.top.set(b, slot, root);
        }
        true
    }

    /// Index every non-empty page of an immutable archived `Document` via `SourceText::read`
    /// (automatically preferring geometric XY-cut reading order for PDFs), as one document in
    /// page order, keyed by its version.
    pub fn index_document(&mut self, doc: &Document) -> Result<Vec<ClauseId>, String> {
        let source = SourceText::read(doc).map_err(|e| e.to_string())?;
        let mut leaves = Vec::new();
        for page_idx in 1..=source.page_count() {
            let page_num = u32::try_from(page_idx).map_err(|_| "page number overflow")?;
            let (layer_hex, body) = match source.geometric_page(page_idx) {
                Some(geo) => {
                    if !geo.has_text_layer || geo.text.is_empty() {
                        continue;
                    }
                    let d: [u8; 32] = geo
                        .digest
                        .bytes()
                        .try_into()
                        .map_err(|_| "geometric digest width")?;
                    (hex(&d), geo.text)
                }
                None => {
                    let raw = source.page(page_idx).ok_or("missing source page")?;
                    if raw.is_empty() {
                        continue;
                    }
                    let d: [u8; 32] = Sha256::digest(raw.as_bytes()).into();
                    (hex(&d), raw.to_owned())
                }
            };
            let clause = ClauseId::new(layer_hex, ByteSpan::new(0, body.len())?)?;
            leaves.push(LeafEntry {
                clause,
                page: page_num,
                text_len: body.len(),
                manifest: SpanManifest::from_text(&body),
            });
        }
        let version = doc.version();
        let digest: [u8; 32] = version
            .digest
            .bytes()
            .try_into()
            .map_err(|_| "document digest width")?;
        self.put_document(hex(&digest), leaves)
    }

    /// Index a document already read into its pages (each a layer, in reading order) under
    /// `key`, replacing a document of that key if there is one.
    pub fn index_pages(&mut self, key: &str, pages: &[(ClauseId, u32, &str)]) -> Result<Vec<ClauseId>, String> {
        let mut leaves = Vec::with_capacity(pages.len());
        for (clause, page, text) in pages {
            if *page == 0 {
                return Err("clause page must be 1-based".into());
            }
            leaves.push(LeafEntry {
                clause: clause.clone(),
                page: *page,
                text_len: text.len(),
                manifest: SpanManifest::from_text(text),
            });
        }
        self.put_document(key.to_owned(), leaves)
    }

    /// Route `query` through the lossless hierarchy: the top prunes whole documents, each
    /// admitted document prunes its own subtrees.
    pub fn route(&self, query: &RouteQuery) -> Result<RouteResult, String> {
        let compiled = query.compile()?;
        let b = self.branching_factor;
        let mut nodes_visited = 0usize;
        let mut subtrees_pruned = 0usize;
        let mut found: Vec<(&str, usize, ClauseId)> = Vec::new();
        for slot in self
            .top
            .descend(b, &compiled, &mut nodes_visited, &mut subtrees_pruned)
        {
            let Some(Some(key)) = self.slots.get(slot) else {
                continue;
            };
            let Some(doc) = self.documents.get(key) else {
                continue;
            };
            for i in doc
                .pyramid
                .descend(b, &compiled, &mut nodes_visited, &mut subtrees_pruned)
            {
                if let Some(Some(leaf)) = doc.leaves.get(i) {
                    found.push((key.as_str(), i, leaf.clause.clone()));
                }
            }
        }
        found.sort_by(|a, b| (a.0, a.1).cmp(&(b.0, b.1)));
        let mut seen = std::collections::BTreeSet::new();
        found.retain(|(_, _, c)| seen.insert(c.clone()));
        Ok(RouteResult {
            matches: found.into_iter().map(|(_, _, c)| c).collect(),
            nodes_visited,
            subtrees_pruned,
            tree_depth: self.depth(),
        })
    }

    /// Reference exhaustive linear scan over every leaf, in corpus order.
    pub fn brute_force_route(&self, query: &RouteQuery) -> Result<Vec<ClauseId>, String> {
        let compiled = query.compile()?;
        let mut out = Vec::new();
        let mut seen = std::collections::BTreeSet::new();
        for doc in self.documents.values() {
            for leaf in doc.leaves.iter().flatten() {
                if leaf.manifest.admits_compiled(&compiled) && seen.insert(leaf.clause.clone()) {
                    out.push(leaf.clause.clone());
                }
            }
        }
        Ok(out)
    }

    /// Deterministic SHA-256 digest of the indexed leaves in corpus order: independent of the
    /// order documents and clauses arrived in.
    pub fn canonical_digest(&self) -> [u8; 32] {
        let mut h = Sha256::new();
        let mut count = 0u64;
        for (key, doc) in &self.documents {
            h.update(key.as_bytes());
            for leaf in doc.leaves.iter().flatten() {
                count += 1;
                h.update(leaf.clause.layer.as_bytes());
                h.update(leaf.clause.bytes.start.to_le_bytes());
                h.update(leaf.clause.bytes.end.to_le_bytes());
                h.update(leaf.page.to_le_bytes());
                for &w in &leaf.manifest.sig {
                    h.update(w.to_le_bytes());
                }
                for &t in &leaf.manifest.terms {
                    h.update(t.to_le_bytes());
                }
                for &q in &leaf.manifest.quantities {
                    h.update(q.to_le_bytes());
                }
            }
        }
        h.update(count.to_le_bytes());
        h.finalize().into()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cid(name: &str, len: usize) -> ClauseId {
        ClauseId::new(name, ByteSpan::new(0, len).unwrap()).unwrap()
    }

    #[test]
    fn hierarchical_routing_matches_exhaustive_scan_and_prunes_subtrees_across_branching_factors() {
        let mut clauses = Vec::new();
        for i in 0usize..128 {
            let text = if i == 37 {
                "Bureau of Labor Statistics CPI fallback multiplies by 13/12 and settles 0.50 USD."
                    .to_owned()
            } else if i == 91 {
                "CF Benchmarks BRTI 60-second average settles binary payout at 95000.00.".to_owned()
            } else {
                format!("Ordinary market clause number {i} paying 1.00 on occurrence.")
            };
            clauses.push((cid(&format!("doc-{i:04}"), text.len()), 1u32, text));
        }

        // Branching factor < 2 fails closed.
        assert!(HierarchicalIndex::new(0).is_err());
        assert!(HierarchicalIndex::new(1).is_err());

        let q_cpi = RouteQuery::text("Bureau of Labor Statistics")
            .with_quantity(quantity("13/12").unwrap())
            .with_quantity(quantity("1/2").unwrap()); // 1/2 == 0.50 canonically!
        let q_brti =
            RouteQuery::text("CF Benchmarks BRTI").with_quantity(quantity("95000").unwrap());
        let q_absent = RouteQuery::text("NonexistentAuthorityXYZ");

        for b in [2usize, 4, 8, 16] {
            let mut idx = HierarchicalIndex::new(b).unwrap();
            idx.extend_clauses(clauses.clone()).unwrap();
            assert_eq!(idx.len(), 128);

            for q in [&q_cpi, &q_brti, &q_absent] {
                let fast = idx.route(q).unwrap();
                let brute = idx.brute_force_route(q).unwrap();
                assert_eq!(fast.matches, brute);
                assert!(
                    fast.subtrees_pruned > 0,
                    "expected pruning for B={b} on selective query"
                );
                assert!(
                    fast.nodes_visited < idx.len(),
                    "expected sub-linear traversal for B={b}: visited={} len={}",
                    fast.nodes_visited,
                    idx.len()
                );
                // Only the paths to admitted leaves and their siblings are read.
                assert!(
                    fast.nodes_visited <= b * (1 + (fast.matches.len() + 1) * idx.depth()),
                    "B={b}: visited={} matches={} depth={}",
                    fast.nodes_visited,
                    fast.matches.len(),
                    idx.depth()
                );
            }
            // The same clauses arriving in the reverse order are the same index: one digest, one
            // answer to every query.
            let mut reversed = HierarchicalIndex::new(b).unwrap();
            reversed
                .extend_clauses(clauses.iter().rev().cloned())
                .unwrap();
            assert_eq!(reversed.canonical_digest(), idx.canonical_digest());
            for q in [&q_cpi, &q_brti, &q_absent] {
                assert_eq!(reversed.route(q).unwrap().matches, idx.route(q).unwrap().matches);
            }
            assert_eq!(idx.route(&q_cpi).unwrap().matches.len(), 1);
            assert_eq!(idx.route(&q_brti).unwrap().matches.len(), 1);
            assert!(idx.route(&q_absent).unwrap().matches.is_empty());
        }

        // In-place O(log_B N) amendment and retraction match fresh rebuild bit-for-bit.
        let mut inc = HierarchicalIndex::new(8).unwrap();
        inc.extend_clauses(clauses.clone()).unwrap();
        let target = clauses[37].0.clone();
        let amended = "Amended CPI clause now references 14/12 fallback.".to_owned();
        inc.upsert_clause(target.clone(), 1, &amended).unwrap();

        let mut fresh = HierarchicalIndex::new(8).unwrap();
        let mut modified = clauses;
        modified[37].2 = amended;
        fresh.extend_clauses(modified).unwrap();
        assert_eq!(inc.canonical_digest(), fresh.canonical_digest());
        assert!(inc.route(&q_cpi).unwrap().matches.is_empty());
        assert_eq!(
            inc.route(&RouteQuery::text("Amended").with_quantity(quantity("14/12").unwrap()))
                .unwrap()
                .matches,
            vec![target.clone()]
        );

        assert!(inc.retract_clause(&target));
        assert!(!inc.retract_clause(&target));
        assert_eq!(inc.len(), 127);
    }
}
