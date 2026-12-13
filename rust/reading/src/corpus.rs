//! The versioned documents that govern a claim and the references that bring them into scope.
//!
//! The workspace's current corpus is a projection of the gives of its input cut. A passage
//! identifies a byte range in a source's version. A pull follows a reference in that passage.
//! A push makes a provision in another document govern a target. A change follows their
//! reverse dependencies in both the old and the new graph.

use std::cmp::Ordering;
use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::{Arc, OnceLock};

use exact::name::{Agreement, Source};
use exact::num::{Cmp, Mag};
use exact::schema::{ByteSpan, Citation, Digest, ParamValue, Passage, SourceVersion};
use sha2::{Digest as _, Sha256};
use view::{Listing, SourceResolution, View};

use crate::source_text::{Fault, Section, SourceText};

#[derive(Clone, PartialEq, Eq)]
struct Name(Source);

impl Ord for Name {
    fn cmp(&self, other: &Self) -> Ordering {
        let left = self.0.id();
        let right = other.0.id();
        (left.registry(), left.code()).cmp(&(right.registry(), right.code()))
    }
}

impl PartialOrd for Name {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// The archived bytes of a version that a source gave.
#[derive(Clone)]
pub struct Document {
    version: SourceVersion,
    bytes: Arc<[u8]>,
    sections: Arc<OnceLock<Result<Vec<Section>, Fault>>>,
    pub(crate) boundaries: Arc<OnceLock<Result<Vec<crate::governing::BoundaryRule>, String>>>,
}

impl Document {
    /// Pin an extracted field by its publisher-scoped source name and exact bytes.
    pub fn field(registry: &[u8], code: &[u8], bytes: Arc<[u8]>) -> Result<Self, DocumentError> {
        let source = Source::of(exact::name::Scoped::of(registry, code));
        let digest =
            Digest::from_bytes(&Sha256::digest(bytes.as_ref())).ok_or(DocumentError::Digest)?;
        Self::of(SourceVersion { source, digest }, bytes)
    }
    pub fn of(version: SourceVersion, bytes: Arc<[u8]>) -> Result<Document, DocumentError> {
        if Sha256::digest(bytes.as_ref()).as_slice() != version.digest.bytes() {
            return Err(DocumentError::Digest);
        }
        Ok(Document {
            version,
            bytes,
            boundaries: Arc::default(),
            sections: Arc::default(),
        })
    }

    /// Construct a [`Document`] directly from a [`view::RetainedSourceDocument`] whose
    /// private constructor already bound `version.digest == sha256(bytes)` at intake.
    /// Avoids re-hashing tens of megabytes of immutable governing documents on every
    /// `Corpus::from_view` call while preserving exact cryptographic digest binding.
    pub fn from_retained(retained: &view::RetainedSourceDocument) -> Self {
        Document {
            version: retained.version().clone(),
            bytes: Arc::from(retained.bytes()),
            boundaries: Arc::default(),
            sections: Arc::default(),
        }
    }

    pub fn version(&self) -> &SourceVersion {
        &self.version
    }

    /// A listing or agreement can carry the source's bytes in its own published terms.
    pub fn inline(value: &ParamValue) -> Option<Document> {
        let ParamValue::Inline { source, text } = value else {
            return None;
        };
        let bytes = text.bytes();
        let digest = Digest::from_bytes(&Sha256::digest(bytes)).expect("SHA-256 has 32 bytes");
        Some(Document {
            version: SourceVersion {
                source: source.clone(),
                digest,
            },
            bytes: Arc::from(bytes),
            boundaries: Arc::default(),
            sections: Arc::default(),
        })
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn sections(&self) -> Result<&[Section], &Fault> {
        self.sections
            .get_or_init(|| SourceText::read(self)?.sections().map_err(Fault::Span))
            .as_deref()
    }

    /// Address bytes of this document. The range must lie within its received version.
    pub fn passage(&self, range: std::ops::Range<usize>) -> Result<Passage, DocumentError> {
        self.bytes.get(range.clone()).ok_or(DocumentError::Span)?;
        let start = u64::try_from(range.start).map_err(|_| DocumentError::Span)?;
        let stop = u64::try_from(range.end).map_err(|_| DocumentError::Span)?;
        let span =
            ByteSpan::of(Mag::from_u64(start), Mag::from_u64(stop)).ok_or(DocumentError::Span)?;
        Ok(Passage {
            version: self.version.clone(),
            span,
        })
    }

    pub fn bytes_at(&self, passage: &Passage) -> Result<&[u8], DocumentError> {
        if self.version != passage.version {
            return Err(DocumentError::Version);
        }
        let at = |number: &Mag| match number {
            Mag::Small { value } => usize::try_from(*value).map_err(|_| DocumentError::Span),
            Mag::Wide { .. } => Err(DocumentError::Span),
        };
        let start = at(passage.span.start())?;
        let stop = at(passage.span.stop())?;
        self.bytes.get(start..stop).ok_or(DocumentError::Span)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DocumentError {
    Digest,
    Version,
    Span,
    CompetingVersion,
}

impl fmt::Display for DocumentError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            DocumentError::Digest => "the bytes differ from the source version's digest",
            DocumentError::Version => "the passage names a different source version",
            DocumentError::Span => "the passage extends outside the source",
            DocumentError::CompetingVersion => "the scope holds competing versions of a source",
        })
    }
}

impl std::error::Error for DocumentError {}

/// What a passage says of another source.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ReferenceKind {
    /// Its own meaning reads the named source.
    Reads,
    /// It governs the named source, as an amendment or a rule of wider scope can.
    Governs,
}

/// The source that a verbatim passage reads or governs.
#[derive(Clone, PartialEq, Eq)]
pub struct Reference {
    pub passage: Passage,
    pub target: Source,
    pub kind: ReferenceKind,
}

enum References {
    Filed(Vec<Reference>),
    PriorGovernance(BTreeSet<Name>),
}

impl References {
    fn governs(&self, target: &Name) -> bool {
        match self {
            Self::Filed(references) => references
                .iter()
                .any(|r| r.kind == ReferenceKind::Governs && r.target == target.0),
            Self::PriorGovernance(targets) => targets.contains(target),
        }
    }

    fn targets(&self) -> BTreeSet<Name> {
        match self {
            Self::Filed(references) => references
                .iter()
                .filter(|r| r.kind == ReferenceKind::Governs)
                .map(|r| Name(r.target.clone()))
                .collect(),
            Self::PriorGovernance(targets) => targets.clone(),
        }
    }

    fn edges(&self, source: &Name) -> BTreeSet<(Name, Name)> {
        match self {
            Self::Filed(references) => references.iter().map(edge).collect(),
            Self::PriorGovernance(targets) => targets
                .iter()
                .map(|target| (target.clone(), source.clone()))
                .collect(),
        }
    }

    fn filed(&self) -> Option<&[Reference]> {
        match self {
            Self::Filed(references) => Some(references),
            Self::PriorGovernance(_) => None,
        }
    }
}

struct Filed {
    document: Document,
    references: References,
}

#[derive(Default)]
pub struct Corpus {
    files: BTreeMap<Name, Filed>,
    /// Dependence follows pulls and the reverse of pushes. Both relations retain their passage.
    reads: Index,
    readers: Index,
}

/// The least scope that contains its roots and is closed under reads and governance.
pub struct Closure<'a> {
    pub documents: Vec<&'a Document>,
    pub references: Vec<&'a Reference>,
    pub owed: Vec<Source>,
    pub disputed: Vec<Source>,
    /// An issuer's observation supplies a version and the usable record, including when its
    /// bytes are still owed. Inline bodies carry the listing term's record instead.
    pub served: Vec<SourceEvidence>,
    /// The view supplies these bytes and no compiled references of this version are held yet.
    pub unread: Vec<&'a Document>,
}

pub struct SourceEvidence {
    pub version: SourceVersion,
    pub record: Mag,
}

enum Available<'a> {
    Body {
        document: &'a Document,
        served: Option<SourceEvidence>,
    },
    Awaited {
        served: Option<SourceEvidence>,
    },
    Disputed,
}

impl Closure<'_> {
    pub fn document(&self, version: &SourceVersion) -> Result<&Document, DocumentError> {
        self.documents
            .iter()
            .copied()
            .find(|document| document.version() == version)
            .ok_or(DocumentError::Version)
    }

    pub fn bytes_at(&self, passage: &Passage) -> Result<&[u8], DocumentError> {
        self.document(&passage.version)?.bytes_at(passage)
    }

    pub(crate) fn passage_of(&self, citation: &Citation) -> Result<Passage, DocumentError> {
        let document = self
            .documents
            .iter()
            .find(|document| {
                let version = document.version();
                let name = version.source.id();
                citation.source.registry.is(name.registry())
                    && citation.source.code.is(name.code())
                    && citation.version == version.digest
            })
            .ok_or(DocumentError::Version)?;
        let passage = Passage {
            version: document.version().clone(),
            span: citation.span.clone(),
        };
        document.bytes_at(&passage)?;
        Ok(passage)
    }
}

/// The reader's input for an established listing at one cut. The kernel supplies the listing,
/// its agreement ancestry, the records that gave its terms, and the terms it still owes.
pub struct Rulebook<'view> {
    view: &'view View,
    field_terms: Vec<&'view view::VenueTermRecord>,
    pub listing: Listing,
    pub cut: Mag,
    roots: Vec<Source>,
    inline: BTreeMap<Name, Document>,
    competing_inline: BTreeSet<Name>,
}

impl<'view> Rulebook<'view> {
    pub fn listing(view: &'view View, agreement: &Agreement) -> Option<Rulebook<'view>> {
        view.listing(agreement)
            .map(|listing| Self::of(view, listing))
    }

    pub fn listings(view: &'view View) -> impl Iterator<Item = Rulebook<'view>> {
        view.resolved_listings()
            .map(move |listing| Self::of(view, listing))
    }

    fn of(view: &'view View, listing: Listing) -> Rulebook<'view> {
        let mut roots = Vec::new();
        let mut inline: BTreeMap<Name, Document> = BTreeMap::new();
        let mut competing_inline: BTreeSet<Name> = BTreeSet::new();
        for term in &listing.params {
            match &term.value {
                ParamValue::Source { source } => roots.push(source.clone()),
                ParamValue::Inline { source, .. } => {
                    let document =
                        Document::inline(&term.value).expect("the term carries a document");
                    roots.push(source.clone());
                    let key = Name(source.clone());
                    if let Some(earlier) = inline.get(&key) {
                        if earlier.version() != document.version() {
                            competing_inline.insert(key);
                        }
                    } else {
                        inline.insert(key, document);
                    }
                }
                ParamValue::Scalar { .. }
                | ParamValue::Instant { .. }
                | ParamValue::Asset { .. }
                | ParamValue::Quantity { .. }
                | ParamValue::Flag { .. }
                | ParamValue::Legs { .. }
                | ParamValue::Agreement { .. } => {}
            }
        }
        for key in &competing_inline {
            inline.remove(key);
        }
        Rulebook {
            view,
            field_terms: view.contract_field_terms(&listing),
            listing,
            cut: view.cut(),
            roots,
            inline,
            competing_inline,
        }
    }

    pub fn close<'a>(&'a self, corpus: &'a Corpus) -> Closure<'a> {
        corpus.close_with(
            Some(self.view),
            &self.roots,
            &self.inline_views(),
            &self.competing_inline,
        )
    }

    /// A contract field can appear or disappear when a cited publication
    /// changes, even when none of the listing's own documents changed.
    pub(crate) fn contract_citations(&self) -> impl Iterator<Item = &view::TermCitation> {
        self.field_terms.iter().flat_map(|term| &term.provenance)
    }

    /// Only the publications used in resolving this listing are evidence
    /// for the current reading. Missing citations still drive refresh.
    pub fn field_publications(&self) -> impl Iterator<Item = &view::SourceRevision> {
        self.contract_citations()
            .filter_map(|citation| self.view.term_publication(citation))
            .filter(|r| {
                self.listing
                    .records
                    .contains(&Mag::from_u64(r.observed_cut))
            })
    }

    fn inline_views(&self) -> BTreeMap<Name, &Document> {
        self.inline
            .iter()
            .map(|(name, document)| (name.clone(), document))
            .collect()
    }
}

/// An adjacency index keeps one count per independently sourced edge. Reading a source and
/// being governed by it can each give the same edge.
type Index = BTreeMap<Name, BTreeMap<Name, usize>>;

fn reached(roots: impl IntoIterator<Item = Name>, neighbors: &Index) -> BTreeSet<Name> {
    let mut seen = BTreeSet::new();
    let mut queue: Vec<_> = roots.into_iter().collect();
    while let Some(name) = queue.pop() {
        if seen.insert(name.clone()) {
            if let Some(next) = neighbors.get(&name) {
                queue.extend(next.keys().cloned());
            }
        }
    }
    seen
}

fn edge(reference: &Reference) -> (Name, Name) {
    let source = reference.passage.version.source.clone();
    let target = reference.target.clone();
    match reference.kind {
        ReferenceKind::Reads => (Name(source), Name(target)),
        ReferenceKind::Governs => (Name(target), Name(source)),
    }
}

fn add(index: &mut Index, from: &Name, to: &Name) {
    *index
        .entry(from.clone())
        .or_default()
        .entry(to.clone())
        .or_default() += 1;
}

fn remove(index: &mut Index, from: &Name, to: &Name) {
    if let Entry::Occupied(mut neighbors) = index.entry(from.clone()) {
        if let Entry::Occupied(mut support) = neighbors.get_mut().entry(to.clone()) {
            *support.get_mut() -= 1;
            if *support.get() == 0 {
                support.remove();
            }
        }
        if neighbors.get().is_empty() {
            neighbors.remove();
        }
    }
}

fn position_order(left: &Mag, right: &Mag) -> Ordering {
    match left.compare(right) {
        Cmp::Less => Ordering::Less,
        Cmp::Equal => Ordering::Equal,
        Cmp::Greater => Ordering::Greater,
    }
}

fn reference_order(left: &Reference, right: &Reference) -> Ordering {
    let a = left.target.id();
    let b = right.target.id();
    (left.kind, a.registry(), a.code())
        .cmp(&(right.kind, b.registry(), b.code()))
        .then_with(|| position_order(left.passage.span.start(), right.passage.span.start()))
        .then_with(|| position_order(left.passage.span.stop(), right.passage.span.stop()))
}

impl Corpus {
    /// Build a [`Corpus`] populated with every inline governing artifact body currently active in
    /// `view.source_lineages()`.
    pub fn from_view(view: &View) -> Self {
        let mut corpus = Self::default();
        for lineage in view.source_lineages().values() {
            let Some(active) = lineage.revisions.get(lineage.active_index) else {
                continue;
            };
            let Some(retained) = active
                .body
                .as_ref()
                .filter(|doc| doc.version() == &active.version)
            else {
                continue;
            };
            let _ = corpus.receive(Document::from_retained(retained));
        }
        corpus
    }

    /// Build a [`Corpus`] from `view.source_lineages()`, loading content-addressed blobs lazily
    /// through `load_blob` whenever a revision is stored out-of-band (`body_stored == true`).
    ///
    /// Fails closed if any blob marked `body_stored` fails to load or fails cryptographic SHA-256
    /// verification against `active.version.digest` inside [`Document::of`].
    pub fn from_view_with_loader<F, E>(view: &View, mut load_blob: F) -> Result<Self, String>
    where
        F: FnMut(&[u8; 32]) -> Result<Vec<u8>, E>,
        E: fmt::Display,
    {
        let mut corpus = Self::default();
        for lineage in view.source_lineages().values() {
            let Some(active) = lineage.revisions.get(lineage.active_index) else {
                continue;
            };
            let doc = if let Some(ref inline) = active.body {
                if active.body_len.is_some_and(|length| {
                    !matches!(u64::try_from(inline.bytes().len()), Ok(actual) if actual == length)
                }) {
                    return Err(
                        "document byte length differs from its recorded source header".to_owned(),
                    );
                }
                if inline.version() != &active.version {
                    return Err("retained document version differs from active revision".to_owned());
                }
                Document::from_retained(inline)
            } else if active.body_stored {
                let raw = active.version.digest.bytes();
                if raw.len() != 32 {
                    return Err("invalid digest length in active source revision".to_owned());
                }
                let mut arr = [0u8; 32];
                arr.copy_from_slice(raw);
                let loaded = load_blob(&arr).map_err(|err| format!("blob load failed: {err}"))?;
                let bytes: Arc<[u8]> = Arc::from(loaded);
                if active.body_len.is_some_and(
                    |length| !matches!(u64::try_from(bytes.len()), Ok(actual) if actual == length),
                ) {
                    return Err(
                        "document byte length differs from its recorded source header".to_owned(),
                    );
                }
                Document::of(active.version.clone(), bytes)
                    .map_err(|err| format!("document digest verification failed: {err}"))?
            } else {
                continue;
            };
            let _ = corpus.receive(doc);
        }
        Ok(corpus)
    }

    /// A body arrived. An existing reading of the same bytes remains valid.
    pub fn receive(&mut self, document: Document) -> Vec<Source> {
        let name = Name(document.version.source.clone());
        if self
            .files
            .get(&name)
            .is_some_and(|file| file.document.version == document.version)
        {
            return Vec::new();
        }
        self.replace(name, document, None)
    }

    /// Replace the version supplied by the view, with the references of that exact version.
    /// The returned set is every root whose closure reads this change. A refuted reference set
    /// leaves the corpus as it was.
    pub fn file(
        &mut self,
        document: Document,
        mut references: Vec<Reference>,
    ) -> Result<Vec<Source>, DocumentError> {
        for reference in &references {
            document.bytes_at(&reference.passage)?;
        }
        references.sort_by(reference_order);
        references.dedup();
        let source = Name(document.version.source.clone());
        if self.files.get(&source).is_some_and(|file| {
            file.document.version == document.version
                && file.references.filed() == Some(references.as_slice())
        }) {
            return Ok(Vec::new());
        }
        Ok(self.replace(source, document, Some(references)))
    }

    fn replace(
        &mut self,
        source: Name,
        document: Document,
        references: Option<Vec<Reference>>,
    ) -> Vec<Source> {
        let prior = self.files.get(&source);
        let old_edges = match prior {
            Some(file) => file.references.edges(&source),
            None => BTreeSet::new(),
        };
        // A received body does not itself establish the removal of an incumbent push edge.
        // Keep precisely this source's prior governance until it is filed or withdrawn.
        let references = match references {
            Some(refs) => References::Filed(refs),
            None => References::PriorGovernance(match prior {
                Some(file) => file.references.targets(),
                None => BTreeSet::new(),
            }),
        };
        let new_edges = references.edges(&source);

        let mut affected = reached([source.clone()], &self.readers);
        for (from, to) in old_edges.difference(&new_edges) {
            remove(&mut self.reads, from, to);
            remove(&mut self.readers, to, from);
        }
        for (from, to) in new_edges.difference(&old_edges) {
            add(&mut self.reads, from, to);
            add(&mut self.readers, to, from);
        }
        affected.extend(reached([source.clone()], &self.readers));
        self.files.insert(
            source,
            Filed {
                document,
                references,
            },
        );
        affected.into_iter().map(|name| name.0).collect()
    }

    /// Withdraw the version supplied by the view. Readers now owe the named source until a
    /// version is in force again.
    pub fn withdraw(&mut self, version: &SourceVersion) -> Vec<Source> {
        let source = Name(version.source.clone());
        if let Entry::Occupied(entry) = self.files.entry(source.clone()) {
            if &entry.get().document.version == version {
                let affected = reached([source.clone()], &self.readers);
                let removed = entry.remove();
                for (from, to) in removed.references.edges(&source) {
                    remove(&mut self.reads, &from, &to);
                    remove(&mut self.readers, &to, &from);
                }
                return affected.into_iter().map(|name| name.0).collect();
            }
        }
        Vec::new()
    }

    pub fn close<'a>(&'a self, roots: &[Source]) -> Closure<'a> {
        self.close_with(None, roots, &BTreeMap::new(), &BTreeSet::new())
    }

    pub(crate) fn close_listings<'a>(
        &'a self,
        view: &View,
        books: &'a [Rulebook<'_>],
    ) -> Result<Closure<'a>, DocumentError> {
        let mut roots = Vec::new();
        let mut inline = BTreeMap::new();
        let mut competing = BTreeSet::new();
        for book in books {
            roots.extend_from_slice(&book.roots);
            if !book.competing_inline.is_empty() {
                return Err(DocumentError::CompetingVersion);
            }
            for (name, document) in &book.inline {
                if let Some(earlier) = inline.insert(name.clone(), document) {
                    if earlier.version() != document.version() {
                        return Err(DocumentError::CompetingVersion);
                    }
                }
            }
            competing.extend(book.competing_inline.iter().cloned());
        }
        Ok(self.close_with(Some(view), &roots, &inline, &competing))
    }

    fn at<'a>(
        &'a self,
        view: Option<&View>,
        name: &Name,
        inline: &BTreeMap<Name, &'a Document>,
    ) -> Available<'a> {
        if let Some(document) = inline.get(name) {
            return Available::Body {
                document,
                served: None,
            };
        }
        let cached = self.files.get(name).map(|file| &file.document);
        let Some(view) = view else {
            return match cached {
                Some(document) => Available::Body {
                    document,
                    served: None,
                },
                None => Available::Awaited { served: None },
            };
        };
        match view.source_resolution(&name.0) {
            SourceResolution::Active {
                version, record, ..
            } => {
                let matching = cached.filter(|document| document.version() == &version);
                let served = Some(SourceEvidence { version, record });
                match matching {
                    Some(document) => Available::Body { document, served },
                    None => Available::Awaited { served },
                }
            }
            SourceResolution::Unacquired | SourceResolution::Unavailable { .. } => {
                Available::Awaited { served: None }
            }
            SourceResolution::NormativeConflict { .. } => Available::Disputed,
        }
    }

    fn filed<'a>(&'a self, document: &Document) -> Option<&'a [Reference]> {
        self.files
            .get(&Name(document.version.source.clone()))
            .filter(|file| file.document.version == document.version)
            .and_then(|file| file.references.filed())
    }

    fn supports(
        &self,
        view: Option<&View>,
        source: &Name,
        target: &Name,
        kind: ReferenceKind,
        inline: &BTreeMap<Name, &Document>,
    ) -> bool {
        let Available::Body { document, .. } = self.at(view, source, inline) else {
            return false;
        };
        self.filed(document).is_some_and(|references| {
            references
                .iter()
                .any(|reference| reference.kind == kind && reference.target == target.0)
        })
    }

    fn governs_active(
        &self,
        view: Option<&View>,
        governor: &Name,
        target: &Name,
        inline: &BTreeMap<Name, &Document>,
    ) -> bool {
        if !self
            .files
            .get(governor)
            .is_some_and(|file| file.references.governs(target))
        {
            return false;
        }
        // If the governor's current version has already been filed, trust its filed reference set;
        // if it is awaited, disputed, or newly received and unfiled, keep the push edge active so
        // the target's closure surfaces it in `scope.{owed,disputed,unread}`!
        match self.at(view, governor, inline) {
            Available::Body { document, .. } => match self.filed(document) {
                Some(references) => references.iter().any(|reference| {
                    reference.kind == ReferenceKind::Governs && reference.target == target.0
                }),
                None => true,
            },
            Available::Awaited { .. } | Available::Disputed => true,
        }
    }

    fn close_with<'a>(
        &'a self,
        view: Option<&View>,
        roots: &[Source],
        inline: &BTreeMap<Name, &'a Document>,
        competing_inline: &BTreeSet<Name>,
    ) -> Closure<'a> {
        let mut reads = BTreeSet::new();
        let mut todo: Vec<Name> = roots.iter().cloned().map(Name).collect();
        while let Some(name) = todo.pop() {
            if !reads.insert(name.clone()) {
                continue;
            }
            if let Some(neighbors) = self.reads.get(&name) {
                for target in neighbors.keys() {
                    if (inline.is_empty() && view.is_none())
                        || self.supports(view, &name, target, ReferenceKind::Reads, inline)
                        || self.governs_active(view, target, &name, inline)
                    {
                        todo.push(target.clone());
                    }
                }
            }
        }
        let mut scope = Closure {
            documents: Vec::new(),
            references: Vec::new(),
            owed: Vec::new(),
            disputed: Vec::new(),
            served: Vec::new(),
            unread: Vec::new(),
        };
        for name in &reads {
            if competing_inline.contains(name) {
                scope.disputed.push(name.0.clone());
                continue;
            }
            match self.at(view, name, inline) {
                Available::Body { document, served } => {
                    scope.documents.push(document);
                    scope.served.extend(served);
                    match self.filed(document) {
                        Some(references) => {
                            scope
                                .references
                                .extend(references.iter().filter(|reference| {
                                    reads.contains(&Name(reference.target.clone()))
                                }))
                        }
                        None => scope.unread.push(document),
                    }
                }
                Available::Awaited { served } => {
                    scope.owed.push(name.0.clone());
                    scope.served.extend(served);
                }
                Available::Disputed => scope.disputed.push(name.0.clone()),
            }
        }
        scope
    }
}

#[cfg(test)]
mod retained_blob_tests {
    use super::*;
    use exact::name::Scoped;
    use view::{Event, Stamp};

    #[test]
    fn blob_loader_checks_the_complete_recorded_document_length() {
        let bytes = include_bytes!(
            "../../../rows/evidence/sources/0e75e196d592706afed916e99ec78846c6660d53836c25de38c94c89866f0a0a.pdf"
        );
        let source = Source::of(Scoped::of(
            b"governing-document",
            b"forecastex_rulebook_pdf",
        ));
        let digest = view::source::sha256_digest(bytes);
        let length = u64::try_from(bytes.len()).expect("publisher document length");
        for declared_length in [length, length + 1] {
            let mut view = View::new();
            view.apply(
                0,
                Stamp {
                    wall_ns: 1,
                    monotonic_ns: 1,
                },
                &Event::SourceServed {
                    source: source.clone(),
                    digest: digest.clone(),
                    version_tag: None,
                    published_at: None,
                    effective_at: None,
                    supersedes: None,
                    content_type: Some("application/pdf".to_owned()),
                    body: None,
                    body_len: Some(declared_length),
                    body_stored: true,
                },
            );
            let result = Corpus::from_view_with_loader(&view, |requested| {
                assert_eq!(requested.as_slice(), digest.bytes());
                Ok::<_, &'static str>(bytes.to_vec())
            });
            if declared_length == length {
                let corpus = result.expect("complete publisher bytes");
                let closure = corpus.close(std::slice::from_ref(&source));
                assert_eq!(closure.documents.len(), 1);
                assert_eq!(closure.documents[0].bytes(), bytes.as_slice());
            } else {
                assert!(matches!(result, Err(ref reason)
                    if reason == "document byte length differs from its recorded source header"));
            }
        }
    }
}
