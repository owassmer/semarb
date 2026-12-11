//! Deterministic document format decoding shared by source admission and the semantic reader.
//! Extraction is explicit slow work; cash checks only inspect a prepared, digest-bound layer.

use exact::schema::{Digest, SourceVersion};

use crate::source::{sha256_digest, RetainedSourceDocument};

pub use pdf_extract::OutputError as PdfError;

pub const PDF_EXTRACTOR: &str = "pdf-extract/0.12.1";

#[derive(Clone)]
pub struct TextPage {
    text: String,
    digest: Digest,
}

impl TextPage {
    pub fn text(&self) -> &str { &self.text }
    pub fn digest(&self) -> &Digest { &self.digest }
}

/// The one PDF bytes-to-text implementation. Page digests address the exact extracted layer;
/// the original document remains the authority and is never replaced by the extracted text.
pub fn pdf_pages(bytes: &[u8]) -> Result<Vec<TextPage>, PdfError> {
    pdf_extract::extract_text_from_mem_by_pages(bytes).map(|pages| pages.into_iter()
        .map(|text| TextPage { digest: sha256_digest(text.as_bytes()), text }).collect())
}

/// Only the original-byte extractor can construct this binding. Callers cannot attach an
/// arbitrary quotation by merely asserting the digest of an unrelated original document.
#[derive(Clone)]
pub struct ExtractedSourceText {
    original: SourceVersion,
    pages: Vec<TextPage>,
    digest: Digest,
    citation_text: String,
}

impl ExtractedSourceText {
    pub fn from_pdf(document: &RetainedSourceDocument) -> Result<Self, PdfError> {
        let pages = pdf_pages(document.bytes())?;
        let mut canonical = Vec::new();
        let mut citation_text = String::new();
        for page in &pages {
            canonical.extend_from_slice(&u64::try_from(page.text.len()).expect("page length fits u64").to_le_bytes());
            canonical.extend_from_slice(page.text.as_bytes());
            if !citation_text.is_empty() { citation_text.push(' '); }
            citation_text.push_str(&page.text.split_whitespace().collect::<Vec<_>>().join(" "));
        }
        Ok(Self { original: document.version().clone(), digest: sha256_digest(&canonical), pages, citation_text })
    }

    pub fn original(&self) -> &SourceVersion { &self.original }
    pub fn extractor(&self) -> &'static str { PDF_EXTRACTOR }
    pub fn digest(&self) -> &Digest { &self.digest }
    pub fn pages(&self) -> &[TextPage] { &self.pages }

    pub fn contains_citation(&self, from: &str, through: &str) -> bool {
        if from.is_empty() || through.is_empty() { return false; }
        let from = from.split_whitespace().collect::<Vec<_>>().join(" ");
        let through = through.split_whitespace().collect::<Vec<_>>().join(" ");
        if from.is_empty() || through.is_empty() { return false; }
        let text = self.citation_text.as_bytes();
        let Some(start) = text.windows(from.len()).position(|window| window == from.as_bytes()) else { return false; };
        text[start..].windows(through.len()).any(|window| window == through.as_bytes())
    }
}
