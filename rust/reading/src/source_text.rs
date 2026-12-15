//! Verbatim text and the text layer of a published document, addressed against the version
//! the desk received. PDF page offsets belong to the extracted layer and carry that layer's
//! digest. The authority still cites the original version's bytes.

use std::fmt;
use std::ops::Range;

use exact::num::Mag;
use exact::schema::{Digest, Passage};
use sha2::{Digest as _, Sha256};

use crate::corpus::{Document, DocumentError};
use crate::pdf::{self, Layout};

mod workbook;
pub use workbook::Address as CellAddress;

#[derive(Debug)]
pub enum Fault {
    Text(std::str::Utf8Error),
    Pdf(pdf_extract::OutputError),
    Workbook(String),
    Span(DocumentError),
}

impl fmt::Display for Fault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Text(error) => error.fmt(f),
            Self::Pdf(error) => error.fmt(f),
            Self::Workbook(error) => error.fmt(f),
            Self::Span(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for Fault {}

#[derive(Clone, PartialEq, Eq)]
pub enum PassageText {
    Verbatim(Passage),
    Pdf {
        original: Passage,
        page: usize,
        layer: Digest,
        bytes: Range<usize>,
    },
    Cell {
        original: Passage,
        page: usize,
        address: Box<CellAddress>,
        layer: Digest,
        bytes: Range<usize>,
    },
}

impl PassageText {
    pub fn original(&self) -> &Passage {
        match self {
            Self::Verbatim(passage)
            | Self::Cell {
                original: passage, ..
            }
            | Self::Pdf {
                original: passage, ..
            } => passage,
        }
    }
}

impl From<Passage> for PassageText {
    fn from(passage: Passage) -> Self {
        Self::Verbatim(passage)
    }
}

fn compact_offset(at: &Mag) -> Result<u64, String> {
    match at {
        Mag::Small { value } => Ok(*value),
        Mag::Wide { .. } => Err("a source address exceeds the archive's coordinate width".into()),
    }
}

/// Canonical JSON address of an immutable cited passage (source scope, version digest,
/// byte span, and extracted PDF/workbook layer coordinates).
pub fn address(passage: &PassageText) -> Result<serde_json::Value, String> {
    let original = passage.original();
    let id = original.version.source.id();
    let original = serde_json::json!([
        id.registry(),
        id.code(),
        original.version.digest.bytes(),
        compact_offset(original.span.start())?,
        compact_offset(original.span.stop())?
    ]);
    Ok(match passage {
        PassageText::Verbatim(_) => original,
        PassageText::Cell {
            page,
            address,
            layer,
            bytes,
            ..
        } => {
            let worksheet = &address.worksheet;
            let shared = address
                .shared
                .as_ref()
                .map(|(p, index)| {
                    serde_json::json!([p.name, p.compressed.start, p.compressed.end, index])
                });
            serde_json::json!([
                original,
                page,
                layer.bytes(),
                bytes.start,
                bytes.end,
                address.sheet.as_ref(),
                address.coordinate,
                [
                    worksheet.name,
                    worksheet.compressed.start,
                    worksheet.compressed.end
                ],
                shared
            ])
        }
        PassageText::Pdf {
            page, layer, bytes, ..
        } => serde_json::json!([original, page, layer.bytes(), bytes.start, bytes.end]),
    })
}

enum Layers<'a> {
    Verbatim(&'a str),
    Pdf(Vec<Page>),
    Workbook(Vec<workbook::Cell>),
}

struct Page {
    text: String,
    digest: Digest,
    layout: Layout,
}

pub struct SourceText<'a> {
    original: &'a Document,
    layers: Layers<'a>,
}

/// A section stated by a document's own heading. A conditional passage keeps the two
/// operands in place and leaves the guard's meaning to the clause compiler.
#[derive(Clone)]
pub struct Section {
    pub heading: PassageText,
    pub body: Vec<PassageText>,
    pub when: Vec<Conditional>,
}

#[derive(Clone)]
pub struct Conditional {
    pub guard: PassageText,
    pub consequence: PassageText,
}

impl<'a> SourceText<'a> {
    pub fn read(original: &'a Document) -> Result<Self, Fault> {
        let bytes = original.bytes();
        let layers = match bytes.get(..5) {
            Some(b"%PDF-") => Layers::Pdf(
                pdf::pages(bytes)
                    .map_err(Fault::Pdf)?
                    .into_iter()
                    .map(|page| Page {
                        digest: text_digest(&page.text),
                        text: page.text,
                        layout: page.layout,
                    })
                    .collect(),
            ),
            Some([b'P', b'K', 3, 4, _]) => {
                Layers::Workbook(workbook::cells(bytes).map_err(Fault::Workbook)?)
            }
            Some(_) | None => Layers::Verbatim(std::str::from_utf8(bytes).map_err(Fault::Text)?),
        };
        Ok(Self { original, layers })
    }

    pub(crate) fn original(&self) -> &Document {
        self.original
    }

    /// Page numbers start at one. Verbatim text is one layer, addressed in the original bytes.
    pub fn page_count(&self) -> usize {
        match &self.layers {
            Layers::Verbatim(_) => 1,
            Layers::Pdf(pages) => pages.len(),
            Layers::Workbook(cells) => cells.len(),
        }
    }

    pub fn page(&self, number: usize) -> Option<&str> {
        match &self.layers {
            Layers::Verbatim(text) if number == 1 => Some(text),
            Layers::Verbatim(_) => None,
            Layers::Workbook(cells) => cells.get(number.checked_sub(1)?).map(|c| c.text.as_str()),
            Layers::Pdf(pages) => pages
                .get(number.checked_sub(1)?)
                .map(|page| page.text.as_str()),
        }
    }

    /// The layout of a paged medium, addressed by the same page number as its text layer.
    pub fn layout(&self, number: usize) -> Option<&Layout> {
        match &self.layers {
            Layers::Verbatim(_) | Layers::Workbook(_) => None,
            Layers::Pdf(pages) => pages.get(number.checked_sub(1)?).map(|page| &page.layout),
        }
    }

    /// Geometrically reconstructed XY-cut reading order for a PDF page (1-based), returning
    /// column count, scanned-page flag, and two-route disagreement vs content-stream order.
    pub fn geometric_page(&self, number: usize) -> Option<crate::pdf::geometry::GeometricPage> {
        match &self.layers {
            Layers::Verbatim(_) | Layers::Workbook(_) => None,
            Layers::Pdf(pages) => pages
                .get(number.checked_sub(1)?)
                .map(|page| crate::pdf::geometry::reconstruct_page(&page.text, &page.layout)),
        }
    }

    pub fn cite(&self, page: usize, bytes: Range<usize>) -> Result<PassageText, DocumentError> {
        let text = self.page(page).ok_or(DocumentError::Span)?;
        text.get(bytes.clone()).ok_or(DocumentError::Span)?;
        match &self.layers {
            Layers::Verbatim(_) => self.original.passage(bytes).map(PassageText::Verbatim),
            Layers::Workbook(cells) => {
                let cell = &cells[page - 1];
                Ok(PassageText::Cell {
                    original: self.original.passage(0..self.original.bytes().len())?,
                    page,
                    address: Box::new(cell.address.clone()),
                    layer: cell.digest.clone(),
                    bytes,
                })
            }
            Layers::Pdf(pages) => Ok(PassageText::Pdf {
                original: self.original.passage(0..self.original.bytes().len())?,
                page,
                layer: pages[page - 1].digest.clone(),
                bytes,
            }),
        }
    }

    /// Compile the two published endpoints of a term citation. A source
    /// version, page and byte interval are established by the ordinary
    /// compiler; no offset into a text layer is an offset into its container.
    pub fn quoted_passages(
        &self,
        citation: &view::TermCitation,
    ) -> Result<[PassageText; 2], Fault> {
        if self.original.version() != &citation.version {
            return Err(Fault::Span(DocumentError::Version));
        }
        if let Layers::Workbook(cells) = &self.layers {
            let coordinates = citation
                .cells
                .as_ref()
                .ok_or(Fault::Span(DocumentError::Span))?;
            let locate = |coordinate: &str, quote: &str| -> Result<PassageText, Fault> {
                let (index, cell) = cells
                    .iter()
                    .enumerate()
                    .find(|(_, cell)| {
                        cell.address.sheet.as_ref() == coordinates.sheet
                            && cell.address.coordinate == coordinate
                    })
                    .ok_or(Fault::Span(DocumentError::Span))?;
                if quote.trim().is_empty() {
                    return Err(Fault::Span(DocumentError::Span));
                }
                let mut offsets = cell
                    .text
                    .as_bytes()
                    .windows(quote.len())
                    .enumerate()
                    .filter(|(_, bytes)| *bytes == quote.as_bytes());
                let (start, _) = offsets.next().ok_or(Fault::Span(DocumentError::Span))?;
                if offsets.next().is_some() {
                    return Err(Fault::Span(DocumentError::Span));
                }
                self.cite(index + 1, start..start + quote.len())
                    .map_err(Fault::Span)
            };
            let first = locate(&coordinates.from, &citation.from)?;
            let last = locate(&coordinates.through, &citation.through)?;
            let (i, a) = checked_address(&first)?;
            let (j, b) = checked_address(&last)?;
            if (i, a.start) > (j, b.start) {
                return Err(Fault::Span(DocumentError::Span));
            }
            return Ok([first, last]);
        }
        if citation.cells.is_some() {
            return Err(Fault::Span(DocumentError::Version));
        }
        let locate = |quote: &str, first: usize, start: usize| -> Result<PassageText, Fault> {
            if quote.trim().is_empty() {
                return Err(Fault::Span(DocumentError::Span));
            }
            for page in first..=self.page_count() {
                let text = self.page(page).ok_or(Fault::Span(DocumentError::Span))?;
                let offset = if page == first { start } else { 0 };
                let tail = text.get(offset..).ok_or(Fault::Span(DocumentError::Span))?;
                let range = match &self.layers {
                    Layers::Workbook(_) => return Err(Fault::Span(DocumentError::Version)),
                    Layers::Verbatim(_) => tail
                        .as_bytes()
                        .windows(quote.len())
                        .position(|b| b == quote.as_bytes())
                        .map(|i| i..i + quote.len()),
                    Layers::Pdf(_) => {
                        // Keep the compiler's token spans, including the exact
                        // numerals, case and punctuation. Only layout whitespace
                        // between the same words may differ on rendered pages.
                        let words = crate::align::tokens(tail);
                        let len = crate::align::tokens(quote).len();
                        if len == 0 {
                            return Err(Fault::Span(DocumentError::Span));
                        }
                        words
                            .windows(len)
                            .map(|window| window[0].span.start..window[len - 1].span.end)
                            .find(|range| {
                                tail[range.clone()]
                                    .split_whitespace()
                                    .eq(quote.split_whitespace())
                            })
                    }
                };
                if let Some(r) = range {
                    let passage = self
                        .cite(page, offset + r.start..offset + r.end)
                        .map_err(Fault::Span)?;
                    if self.text_at(&passage)? != &tail[r] {
                        return Err(Fault::Span(DocumentError::Version));
                    }
                    return Ok(passage);
                }
            }
            Err(Fault::Span(DocumentError::Span))
        };
        let from = locate(&citation.from, 1, 0)?;
        let (page, range) = checked_address(&from)?;
        let through = locate(&citation.through, page, range.start)?;
        Ok([from, through])
    }

    /// Address a byte range relative to an already addressed passage, without losing its
    /// artifact version or (for rendered pages) the identity of its text layer.
    pub fn subpassage(
        &self,
        cited: &PassageText,
        bytes: Range<usize>,
    ) -> Result<PassageText, Fault> {
        let text = self.text_at(cited)?;
        text.get(bytes.clone())
            .ok_or(Fault::Span(DocumentError::Span))?;
        let (page, outer) = checked_address(cited)?;
        let start = outer
            .start
            .checked_add(bytes.start)
            .ok_or(Fault::Span(DocumentError::Span))?;
        let stop = outer
            .start
            .checked_add(bytes.end)
            .ok_or(Fault::Span(DocumentError::Span))?;
        match cited {
            PassageText::Verbatim(_) => self
                .original
                .passage(start..stop)
                .map(PassageText::Verbatim)
                .map_err(Fault::Span),
            PassageText::Pdf { .. } | PassageText::Cell { .. } => {
                self.cite(page, start..stop).map_err(Fault::Span)
            }
        }
    }

    /// Locate an operand in its enclosing passage by address, not by finding its spelling.
    pub fn relative_range(
        &self,
        enclosing: &PassageText,
        operand: &PassageText,
    ) -> Result<Range<usize>, Fault> {
        self.text_at(enclosing)?;
        self.text_at(operand)?;
        if std::mem::discriminant(enclosing) != std::mem::discriminant(operand) {
            return Err(Fault::Span(DocumentError::Version));
        }
        let (page, outer) = checked_address(enclosing)?;
        let (operand_page, inner) = checked_address(operand)?;
        if page != operand_page || inner.start < outer.start || inner.end > outer.end {
            return Err(Fault::Span(DocumentError::Span));
        }
        Ok(inner.start - outer.start..inner.end - outer.start)
    }

    pub fn text_at(&self, cited: &PassageText) -> Result<&str, Fault> {
        match cited {
            PassageText::Verbatim(passage) => {
                let bytes = self.original.bytes_at(passage).map_err(Fault::Span)?;
                std::str::from_utf8(bytes).map_err(Fault::Text)
            }
            PassageText::Cell { page, bytes, .. } => {
                let current = self.cite(*page, bytes.clone()).map_err(Fault::Span)?;
                if current != *cited {
                    return Err(Fault::Span(DocumentError::Version));
                }
                self.page(*page)
                    .and_then(|t| t.get(bytes.clone()))
                    .ok_or(Fault::Span(DocumentError::Span))
            }
            PassageText::Pdf {
                original,
                page,
                layer,
                bytes,
            } => {
                let whole = self
                    .original
                    .passage(0..self.original.bytes().len())
                    .map_err(Fault::Span)?;
                let Layers::Pdf(pages) = &self.layers else {
                    return Err(Fault::Span(DocumentError::Version));
                };
                let layer_at = page
                    .checked_sub(1)
                    .and_then(|index| pages.get(index))
                    .ok_or(Fault::Span(DocumentError::Span))?;
                if original != &whole || layer_at.digest != *layer {
                    return Err(Fault::Span(DocumentError::Version));
                }
                layer_at
                    .text
                    .get(bytes.clone())
                    .ok_or(Fault::Span(DocumentError::Span))
            }
        }
    }

    /// Read headings on the publisher's own lines, then the explicit "If …, …" clauses in
    /// their bodies. Each address names its own page layer even in a multi-page document.
    pub fn sections(&self) -> Result<Vec<Section>, DocumentError> {
        let mut sections = Vec::<Section>::new();
        for number in 1..=self.page_count() {
            let page = self.page(number).ok_or(DocumentError::Span)?;
            let mut offset = 0;
            let mut headings = Vec::new();
            for line in page.split_inclusive('\n') {
                let content = line.trim_start();
                let start = offset + line.len() - content.len();
                offset += line.len();
                if let Some((label, _)) = content
                    .split_once(':')
                    .filter(|(label, _)| is_heading(label))
                {
                    headings.push(start..start + label.len());
                }
            }
            if let Some(previous) = sections.last_mut() {
                let stop = match headings.first() {
                    Some(heading) => heading.start,
                    None => page.len(),
                };
                self.add_body(previous, number, 0..stop)?;
            }
            for (at, heading) in headings.iter().enumerate() {
                let start = heading.end + 1;
                let stop = match headings.get(at + 1) {
                    Some(next) => next.start,
                    None => page.len(),
                };
                let mut section = Section {
                    heading: self.cite(number, heading.clone())?,
                    body: Vec::new(),
                    when: Vec::new(),
                };
                self.add_body(&mut section, number, start..stop)?;
                sections.push(section);
            }
        }
        Ok(sections)
    }

    fn add_body(
        &self,
        section: &mut Section,
        page: usize,
        range: Range<usize>,
    ) -> Result<(), DocumentError> {
        let raw = self
            .page(page)
            .and_then(|text| text.get(range.clone()))
            .ok_or(DocumentError::Span)?;
        let body = raw.trim();
        if body.is_empty() {
            return Ok(());
        }
        let start = range.start + raw.len() - raw.trim_start().len();
        section
            .body
            .push(self.cite(page, start..start + body.len())?);
        for (guard, consequence) in clauses(body) {
            section.when.push(Conditional {
                guard: self.cite(page, (start + guard.start)..(start + guard.end))?,
                consequence: self
                    .cite(page, (start + consequence.start)..(start + consequence.end))?,
            });
        }
        Ok(())
    }
}

fn checked_address(passage: &PassageText) -> Result<(usize, Range<usize>), Fault> {
    let machine = |at: &Mag| match at {
        Mag::Small { value } => {
            usize::try_from(*value).map_err(|_| Fault::Span(DocumentError::Span))
        }
        Mag::Wide { .. } => Err(Fault::Span(DocumentError::Span)),
    };
    match passage {
        PassageText::Verbatim(passage) => Ok((
            1,
            machine(passage.span.start())?..machine(passage.span.stop())?,
        )),
        PassageText::Pdf { page, bytes, .. } | PassageText::Cell { page, bytes, .. } => {
            Ok((*page, bytes.clone()))
        }
    }
}

fn is_heading(label: &str) -> bool {
    let Some(first) = label.chars().next() else {
        return false;
    };
    (first.is_uppercase() || first == '<')
        && label
            .chars()
            .all(|c| c.is_alphabetic() || matches!(c, ' ' | '-' | '<' | '>' | '/'))
}

fn clauses(body: &str) -> Vec<(Range<usize>, Range<usize>)> {
    let bytes = body.as_bytes();
    let needle = b"If ";
    let mut out = Vec::new();
    if bytes.len() < needle.len() {
        return out;
    }
    let mut at = 0usize;
    while at + needle.len() <= bytes.len() {
        if &bytes[at..at + needle.len()] == needle {
            let before = body[..at].trim_end();
            let boundary_ok = before.is_empty() || before.as_bytes().last() == Some(&b'.');
            if boundary_ok {
                let start = at + needle.len();
                if let Some(comma_rel) = bytes[start..].iter().position(|&b| b == b',') {
                    let guard_end = start + comma_rel;
                    let tail = &body[guard_end + 1..];
                    let consequence = tail.trim_start();
                    let then = tail.len() - consequence.len() + guard_end + 1;
                    let cbytes = consequence.as_bytes();
                    let mut stop = consequence.len();
                    for (idx, &b) in cbytes.iter().enumerate() {
                        if b == b'.' {
                            let after = &consequence[idx + 1..];
                            if after.is_empty()
                                || after.chars().next().is_some_and(char::is_whitespace)
                            {
                                stop = idx + 1;
                                break;
                            }
                        }
                    }
                    out.push((start..guard_end, then..then + stop));
                }
            }
            at += needle.len();
        } else {
            at += 1;
        }
    }
    out
}

#[cfg(test)]
#[test]
fn publication_endpoints_are_compiler_passages() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows");
    let mut count = 0;
    for venue in ["kalshi", "ibkr"] {
        let declarations = std::fs::read(root.join(format!("sources/{venue}.json"))).unwrap();
        let records = codec::terms::decode_venue_terms(&declarations).unwrap();
        for record in records {
            let view::Event::VenueTermDeclared(term) = record else {
                unreachable!()
            };
            for c in term.provenance {
                let bytes = std::fs::read(root.join("evidence").join(&c.file)).unwrap();
                if bytes.get(..5) != Some(b"%PDF-") {
                    continue;
                }
                let doc = Document::of(c.version.clone(), bytes.into()).unwrap();
                let source = SourceText::read(&doc).unwrap();
                let [first, last] = source.quoted_passages(&c).expect("declared endpoints");
                assert!(source
                    .text_at(&first)
                    .unwrap()
                    .split_whitespace()
                    .eq(c.from.split_whitespace()));
                assert!(source
                    .text_at(&last)
                    .unwrap()
                    .split_whitespace()
                    .eq(c.through.split_whitespace()));
                let mut stale = first.clone();
                let PassageText::Pdf { layer, .. } = &mut stale else {
                    panic!("binary artifact addressed as text")
                };
                *layer = text_digest("changed page");
                assert!(source.text_at(&stale).is_err());
                let mut foreign = c.clone();
                foreign.version.source = exact::name::Source::of(exact::name::Scoped::of(
                    b"different-authority",
                    c.version.source.id().code(),
                ));
                assert!(source.quoted_passages(&foreign).is_err());
                let other = Document::of(foreign.version.clone(), doc.bytes().into()).unwrap();
                let parallel = SourceText::read(&other).unwrap();
                assert!(parallel.quoted_passages(&foreign).is_ok());
                assert!(parallel.quoted_passages(&c).is_err());
                let mut foreign = c.clone();
                foreign.version.digest = text_digest("another version");
                assert!(source.quoted_passages(&foreign).is_err());
                let mut changed = c;
                changed.from.push_str(" + 1");
                assert!(source.quoted_passages(&changed).is_err());
                count += 1;
            }
        }
    }
    assert!(count >= 9);
    eprintln!("verified {count} declared original PDF citations");
}

fn text_digest(text: &str) -> Digest {
    Digest::from_bytes(&Sha256::digest(text.as_bytes())).expect("SHA-256 gives 32 bytes")
}

#[cfg(test)]
#[test]
fn issuer_workbook_keeps_the_column_and_both_compressed_members() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows");
    let rows = std::fs::read(root.join("sources/ibkr.json")).unwrap();
    let terms = codec::terms::decode_venue_terms(&rows).unwrap();
    let citations = terms
        .iter()
        .find_map(|event| {
            let view::Event::VenueTermDeclared(t) = event else {
                return None;
            };
            (t.id == "ibkr.ecnfp_call").then_some(&t.provenance)
        })
        .unwrap();
    let mut checked = Vec::new();
    for c in citations.iter().filter(|c| c.cells.is_some()) {
        let bytes = std::fs::read(root.join("evidence").join(&c.file)).unwrap();
        let doc = Document::of(c.version.clone(), bytes.into()).unwrap();
        let compiled = SourceText::read(&doc).unwrap();
        let [first, last] = compiled.quoted_passages(c).unwrap();
        for (passage, quote) in [(&first, &c.from), (&last, &c.through)] {
            assert_eq!(compiled.text_at(passage).unwrap(), *quote);
            let PassageText::Cell { address, .. } = passage else {
                panic!("lost cell")
            };
            assert_eq!(&*address.sheet, "Economic");
            checked.push(address.coordinate.clone());
            let (strings, _) = address.shared.as_ref().unwrap();
            for part in [&address.worksheet, strings] {
                assert!(!doc.bytes()[part.compressed.clone()].is_empty());
            }
            let mut stale = passage.clone();
            let PassageText::Cell { address, .. } = &mut stale else {
                unreachable!()
            };
            address.coordinate.replace_range(..1, "D");
            assert!(compiled.text_at(&stale).is_err());
            let mut stale = passage.clone();
            let PassageText::Cell { address, .. } = &mut stale else {
                unreachable!()
            };
            address.shared.as_mut().unwrap().1 += 1;
            assert!(compiled.text_at(&stale).is_err());
        }
        let mut wrong = c.clone();
        wrong.cells = None;
        assert!(compiled.quoted_passages(&wrong).is_err());
        wrong.cells = c.cells.clone();
        wrong.cells.as_mut().unwrap().through = "E5".to_owned();
        assert!(compiled.quoted_passages(&wrong).is_err());
        let changed = Document::field(
            c.version.source.id().registry(),
            c.version.source.id().code(),
            doc.bytes()[..doc.bytes().len() / 2].into(),
        )
        .unwrap();
        assert!(SourceText::read(&changed).is_err());
    }
    assert_eq!(checked, ["E5", "E14", "E10", "E12"]);
}

/// A byte range on the catalog socket: its two ends, the start first.
fn encode_range(range: &Range<usize>, out: &mut Vec<u8>) {
    use view::encoding::Encoded as _;
    range.start.encode(out);
    range.end.encode(out);
}

fn decode_range(input: &mut view::encoding::Input<'_>) -> Result<Range<usize>, view::encoding::Malformed> {
    use view::encoding::Encoded as _;
    let start = usize::decode(input)?;
    let end = usize::decode(input)?;
    if end < start {
        return view::encoding::malformed("Range");
    }
    Ok(start..end)
}

fn range_form(form: &mut view::encoding::Form) {
    use view::encoding::Encoded as _;
    form.record("core::ops::range::Range<usize>", vec![("start", usize::form), ("end", usize::form)]);
}

impl view::encoding::Encoded for workbook::Part {
    fn encode(&self, out: &mut Vec<u8>) {
        self.name.encode(out);
        encode_range(&self.compressed, out);
    }
    fn decode(input: &mut view::encoding::Input<'_>) -> Result<Self, view::encoding::Malformed> {
        Ok(Self {
            name: String::decode(input)?,
            compressed: decode_range(input)?,
        })
    }
    fn form(form: &mut view::encoding::Form) {
        form.record(std::any::type_name::<Self>(), vec![("name", String::form), ("compressed", range_form)]);
    }
}

impl view::encoding::Encoded for CellAddress {
    fn encode(&self, out: &mut Vec<u8>) {
        self.sheet.to_string().encode(out);
        self.coordinate.encode(out);
        self.worksheet.encode(out);
        self.shared.encode(out);
    }
    fn decode(input: &mut view::encoding::Input<'_>) -> Result<Self, view::encoding::Malformed> {
        Ok(Self {
            sheet: std::sync::Arc::from(String::decode(input)?),
            coordinate: String::decode(input)?,
            worksheet: std::sync::Arc::decode(input)?,
            shared: Option::decode(input)?,
        })
    }
    fn form(form: &mut view::encoding::Form) {
        form.record(
            std::any::type_name::<Self>(),
            vec![
                ("sheet", String::form),
                ("coordinate", String::form),
                ("worksheet", <std::sync::Arc<workbook::Part> as view::encoding::Encoded>::form),
                ("shared", <Option<(std::sync::Arc<workbook::Part>, usize)> as view::encoding::Encoded>::form),
            ],
        );
    }
}

impl view::encoding::Encoded for PassageText {
    fn encode(&self, out: &mut Vec<u8>) {
        match self {
            Self::Verbatim(passage) => {
                out.push(0);
                passage.encode(out);
            }
            Self::Pdf { original, page, layer, bytes } => {
                out.push(1);
                original.encode(out);
                page.encode(out);
                layer.encode(out);
                encode_range(bytes, out);
            }
            Self::Cell { original, page, address, layer, bytes } => {
                out.push(2);
                original.encode(out);
                page.encode(out);
                address.encode(out);
                layer.encode(out);
                encode_range(bytes, out);
            }
        }
    }
    fn decode(input: &mut view::encoding::Input<'_>) -> Result<Self, view::encoding::Malformed> {
        match u8::decode(input)? {
            0 => Ok(Self::Verbatim(Passage::decode(input)?)),
            1 => Ok(Self::Pdf {
                original: Passage::decode(input)?,
                page: usize::decode(input)?,
                layer: Digest::decode(input)?,
                bytes: decode_range(input)?,
            }),
            2 => Ok(Self::Cell {
                original: Passage::decode(input)?,
                page: usize::decode(input)?,
                address: Box::decode(input)?,
                layer: Digest::decode(input)?,
                bytes: decode_range(input)?,
            }),
            _ => view::encoding::malformed("PassageText"),
        }
    }
    fn form(form: &mut view::encoding::Form) {
        form.choice(
            std::any::type_name::<Self>(),
            vec![
                (0, "Verbatim", vec![("f0", Passage::form)]),
                (1, "Pdf", vec![("original", Passage::form), ("page", usize::form), ("layer", Digest::form), ("bytes", range_form)]),
                (
                    2,
                    "Cell",
                    vec![
                        ("original", Passage::form),
                        ("page", usize::form),
                        ("address", <Box<CellAddress> as view::encoding::Encoded>::form),
                        ("layer", Digest::form),
                        ("bytes", range_form),
                    ],
                ),
            ],
        );
    }
}
