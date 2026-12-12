//! Cite native span evidence in the same artifact and page layer the encoder read. A span score
//! proposes a typed operand; it is not an assertion that the operand has a particular meaning.

use std::fmt;
use std::num::NonZeroUsize;
use std::ops::Range;

use crate::boundary;
use crate::encoder::Encoder;
use crate::processor::{self, Labels, Processor};
use crate::source_text::{self, PassageText, SourceText};

#[derive(Debug)]
pub enum Error {
    Boundary(boundary::Error),
    Processor(processor::Error),
    Passage(source_text::Fault),
    Scores,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Boundary(e) => e.fmt(f),
            Self::Processor(e) => e.fmt(f),
            Self::Passage(e) => e.fmt(f),
            Self::Scores => f.write_str("the span head returned an invalid score table"),
        }
    }
}

impl std::error::Error for Error {}

impl From<boundary::Error> for Error {
    fn from(error: boundary::Error) -> Self {
        Self::Boundary(error)
    }
}

pub struct Span<'a> {
    pub passage: PassageText,
    pub words: Range<usize>,
    /// Logits in the label file's stated order.
    pub logits: &'a [f32],
}

pub struct Reader<'a> {
    pub processor: &'a Processor,
    pub encoder: &'a Encoder,
    pub boundary: &'a boundary::Head,
    pub labels: &'a Labels,
}

impl Reader<'_> {
    /// Stream all span evidence from the passage, with the cited bytes for each row. Block size
    /// changes working memory, not which rows the caller receives.
    pub fn read(
        &self,
        source: &SourceText<'_>,
        passage: &PassageText,
        block: NonZeroUsize,
        mut receive: impl FnMut(Span<'_>),
    ) -> Result<(), Error> {
        let text = source.text_at(passage).map_err(Error::Passage)?;
        let prepared = self
            .processor
            .entities(text, self.labels)
            .map_err(Error::Processor)?;
        let labels = self.labels.names().len();
        self.boundary
            .read_all(self.encoder, &prepared, block, |ranges, logits| {
                if logits.len() != ranges.len() * labels || logits.iter().any(|v| !v.is_finite()) {
                    return Err(Error::Scores);
                }
                for (words, logits) in ranges.iter().zip(logits.chunks_exact(labels)) {
                    let start = prepared.words[words.start].bytes.start;
                    let end = prepared.words[words.end - 1].bytes.end;
                    let passage = source
                        .subpassage(passage, start..end)
                        .map_err(Error::Passage)?;
                    receive(Span {
                        passage,
                        words: words.clone(),
                        logits,
                    });
                }
                Ok(())
            })
    }
}
