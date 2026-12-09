//! Verbatim text and the text layer of a published document, addressed against the version
//! the desk received. PDF page offsets belong to the extracted layer and carry that layer's
//! digest. The authority still cites the original version's bytes.

use std::fmt;
use std::ops::Range;

use exact::schema::{Digest, Passage};
use sha2::{Digest as _, Sha256};

use crate::corpus::{Document, DocumentError};

#[derive(Debug)]
pub enum Fault {
    Text(std::str::Utf8Error),
    Pdf(pdf_extract::OutputError),
    Span(DocumentError),
}

impl fmt::Display for Fault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Text(error) => error.fmt(f),
            Self::Pdf(error) => error.fmt(f),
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
}

impl PassageText {
    pub fn original(&self) -> &Passage {
        match self {
            Self::Verbatim(passage)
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

enum Layers<'a> {
    Verbatim(&'a str),
    Pdf(Vec<Page>),
}

struct Page {
    text: String,
    digest: Digest,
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
                pdf_extract::extract_text_from_mem_by_pages(bytes)
                    .map_err(Fault::Pdf)?
                    .into_iter()
                    .map(|text| Page {
                        digest: text_digest(&text),
                        text,
                    })
                    .collect(),
            ),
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
        }
    }

    pub fn page(&self, number: usize) -> Option<&str> {
        match &self.layers {
            Layers::Verbatim(text) if number == 1 => Some(text),
            Layers::Verbatim(_) => None,
            Layers::Pdf(pages) => pages
                .get(number.checked_sub(1)?)
                .map(|page| page.text.as_str()),
        }
    }

    pub fn cite(&self, page: usize, bytes: Range<usize>) -> Result<PassageText, DocumentError> {
        let text = self.page(page).ok_or(DocumentError::Span)?;
        text.get(bytes.clone()).ok_or(DocumentError::Span)?;
        match &self.layers {
            Layers::Verbatim(_) => self.original.passage(bytes).map(PassageText::Verbatim),
            Layers::Pdf(pages) => Ok(PassageText::Pdf {
                original: self.original.passage(0..self.original.bytes().len())?,
                page,
                layer: pages[page - 1].digest.clone(),
                bytes,
            }),
        }
    }

    pub fn text_at(&self, cited: &PassageText) -> Result<&str, Fault> {
        match cited {
            PassageText::Verbatim(passage) => {
                let bytes = self.original.bytes_at(passage).map_err(Fault::Span)?;
                std::str::from_utf8(bytes).map_err(Fault::Text)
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
                let stop = headings.first().map_or(page.len(), |heading| heading.start);
                self.add_body(previous, number, 0..stop)?;
            }
            for (at, heading) in headings.iter().enumerate() {
                let start = heading.end + 1;
                let stop = headings.get(at + 1).map_or(page.len(), |next| next.start);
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

fn is_heading(label: &str) -> bool {
    label.starts_with(|c: char| c.is_uppercase() || c == '<')
        && label
            .chars()
            .all(|c| c.is_alphabetic() || matches!(c, ' ' | '-' | '<' | '>' | '/'))
}

fn clauses(body: &str) -> impl Iterator<Item = (Range<usize>, Range<usize>)> + '_ {
    body.match_indices("If ").filter_map(|(at, prefix)| {
        let before = body[..at].trim_end();
        if !before.is_empty() && !before.ends_with('.') {
            return None;
        }
        let start = at + prefix.len();
        let guard_end = start + body[start..].find(',')?;
        let tail = &body[guard_end + 1..];
        let consequence = tail.trim_start();
        let then = tail.len() - consequence.len() + guard_end + 1;
        let stop = consequence
            .match_indices('.')
            .find_map(|(period, _)| {
                let after = &consequence[period + 1..];
                (after.is_empty() || after.starts_with(char::is_whitespace)).then_some(period + 1)
            })
            .unwrap_or(consequence.len());
        Some((start..guard_end, then..then + stop))
    })
}

fn text_digest(text: &str) -> Digest {
    Digest::from_bytes(&Sha256::digest(text.as_bytes())).expect("SHA-256 gives 32 bytes")
}
