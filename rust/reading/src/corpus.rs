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
use std::sync::Arc;

use exact::name::Source;
use exact::num::{Cmp, Mag};
use exact::schema::{ByteSpan, Digest, ParamValue, Passage, SourceVersion};
use sha2::{Digest as _, Sha256};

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
}

impl Document {
    pub fn of(version: SourceVersion, bytes: Arc<[u8]>) -> Result<Document, DocumentError> {
        if Sha256::digest(bytes.as_ref()).as_slice() != version.digest.bytes() {
            return Err(DocumentError::Digest);
        }
        Ok(Document { version, bytes })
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
        })
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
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
}

impl fmt::Display for DocumentError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            DocumentError::Digest => "the bytes differ from the source version's digest",
            DocumentError::Version => "the passage names a different source version",
            DocumentError::Span => "the passage extends outside the source",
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
    references: Vec<Reference>,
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
}

impl Closure<'_> {
    pub fn bytes_at(&self, passage: &Passage) -> Result<&[u8], DocumentError> {
        let document = self
            .documents
            .iter()
            .find(|document| document.version() == &passage.version)
            .ok_or(DocumentError::Version)?;
        document.bytes_at(passage)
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

fn edges(references: &[Reference]) -> BTreeSet<(Name, Name)> {
    references.iter().map(edge).collect()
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
            file.document.version == document.version && file.references == references
        }) {
            return Ok(Vec::new());
        }
        let new_edges = edges(&references);
        let old_edges = self
            .files
            .get(&source)
            .map(|file| edges(&file.references))
            .unwrap_or_default();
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
        Ok(affected.into_iter().map(|name| name.0).collect())
    }

    /// Withdraw the version supplied by the view. Readers now owe the named source until a
    /// version is in force again.
    pub fn withdraw(&mut self, version: &SourceVersion) -> Vec<Source> {
        let source = Name(version.source.clone());
        if let Entry::Occupied(entry) = self.files.entry(source.clone()) {
            if &entry.get().document.version == version {
                let affected = reached([source], &self.readers);
                for (from, to) in edges(&entry.remove().references) {
                    remove(&mut self.reads, &from, &to);
                    remove(&mut self.readers, &to, &from);
                }
                return affected.into_iter().map(|name| name.0).collect();
            }
        }
        Vec::new()
    }

    pub fn close<'a>(&'a self, roots: &[Source]) -> Closure<'a> {
        let reads = reached(roots.iter().cloned().map(Name), &self.reads);
        let mut scope = Closure {
            documents: Vec::new(),
            references: Vec::new(),
            owed: Vec::new(),
        };
        for name in &reads {
            match self.files.get(name) {
                Some(file) => {
                    scope.documents.push(&file.document);
                    scope.references.extend(
                        file.references
                            .iter()
                            .filter(|r| reads.contains(&Name(r.target.clone()))),
                    );
                }
                None => scope.owed.push(name.0.clone()),
            }
        }
        scope
    }
}
