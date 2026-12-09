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

use exact::description::Citation;
use exact::name::{Agreement, Source};
use exact::num::{Cmp, Mag};
use exact::schema::{ByteSpan, Digest, ParamValue, Passage, SourceVersion};
use exact::view::{Listing, Served, View};
use sha2::{Digest as _, Sha256};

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
}

impl Document {
    pub fn of(version: SourceVersion, bytes: Arc<[u8]>) -> Result<Document, DocumentError> {
        if Sha256::digest(bytes.as_ref()).as_slice() != version.digest.bytes() {
            return Err(DocumentError::Digest);
        }
        Ok(Document {
            version,
            bytes,
            sections: Arc::default(),
        })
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

struct Filed {
    document: Document,
    references: Option<Vec<Reference>>,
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
    pub listing: Listing,
    pub cut: Mag,
    roots: Vec<Source>,
    inline: BTreeMap<Name, Document>,
}

impl<'view> Rulebook<'view> {
    pub fn listing(view: &'view View, agreement: &Agreement) -> Option<Rulebook<'view>> {
        view.listing(agreement)
            .map(|listing| Self::of(view, listing))
    }

    pub fn listings(view: &'view View) -> impl Iterator<Item = Rulebook<'view>> {
        view.listings()
            .into_iter()
            .map(move |listing| Self::of(view, listing))
    }

    fn of(view: &'view View, listing: Listing) -> Rulebook<'view> {
        let mut roots = Vec::new();
        let mut inline = BTreeMap::new();
        for term in &listing.terms {
            match &term.value {
                ParamValue::Source { source } => roots.push(source.clone()),
                ParamValue::Inline { source, .. } => {
                    let document =
                        Document::inline(&term.value).expect("the term carries a document");
                    roots.push(source.clone());
                    inline.insert(Name(source.clone()), document);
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
        Rulebook {
            view,
            listing,
            cut: view.next().clone(),
            roots,
            inline,
        }
    }

    pub fn close<'a>(&'a self, corpus: &'a Corpus) -> Closure<'a> {
        corpus.close_with(Some(self.view), &self.roots, &self.inline_views())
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

fn edges<'a>(references: impl Iterator<Item = &'a Reference>) -> BTreeSet<(Name, Name)> {
    references.map(edge).collect()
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
                && file.references.as_ref() == Some(&references)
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
        let new_edges = edges(references.iter().flatten());
        let old_edges = edges(
            self.files
                .get(&source)
                .into_iter()
                .flat_map(|file| file.references.iter().flatten()),
        );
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
                let affected = reached([source], &self.readers);
                for (from, to) in edges(entry.remove().references.iter().flatten()) {
                    remove(&mut self.reads, &from, &to);
                    remove(&mut self.readers, &to, &from);
                }
                return affected.into_iter().map(|name| name.0).collect();
            }
        }
        Vec::new()
    }

    pub fn close<'a>(&'a self, roots: &[Source]) -> Closure<'a> {
        self.close_with(None, roots, &BTreeMap::new())
    }

    pub(crate) fn close_listings<'a>(
        &'a self,
        view: &View,
        books: &'a [Rulebook<'_>],
    ) -> Result<Closure<'a>, DocumentError> {
        let mut roots = Vec::new();
        let mut inline = BTreeMap::new();
        for book in books {
            roots.extend_from_slice(&book.roots);
            for (name, document) in &book.inline {
                if let Some(earlier) = inline.insert(name.clone(), document) {
                    if earlier.version() != document.version() {
                        return Err(DocumentError::CompetingVersion);
                    }
                }
            }
        }
        Ok(self.close_with(Some(view), &roots, &inline))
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
        match view.served(&name.0) {
            Served::Version { version, record } => {
                let matching = cached.filter(|document| document.version() == &version);
                let served = Some(SourceEvidence { version, record });
                match matching {
                    Some(document) => Available::Body { document, served },
                    None => Available::Awaited { served },
                }
            }
            Served::Unstated => Available::Awaited { served: None },
            Served::Disputed => Available::Disputed,
        }
    }

    fn filed<'a>(&'a self, document: &Document) -> Option<&'a [Reference]> {
        self.files
            .get(&Name(document.version.source.clone()))
            .filter(|file| file.document.version == document.version)
            .and_then(|file| file.references.as_deref())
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

    fn close_with<'a>(
        &'a self,
        view: Option<&View>,
        roots: &[Source],
        inline: &BTreeMap<Name, &'a Document>,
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
                        || self.supports(view, target, &name, ReferenceKind::Governs, inline)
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
