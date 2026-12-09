//! The token and passage coordinates of GLiNER2.5's entity input. The checkpoint's tokenizer
//! gives subword ids. GLiNER's published processor supplies the word boundary rules, the entity
//! schema, and the first-subword map. Word ranges address the caller's original UTF-8 bytes.

use std::borrow::Cow;
use std::fmt;
use std::ops::Range;
use std::path::Path;

use icu_properties::props::GeneralCategory;
use icu_properties::CodePointMapData;
use sha2::{Digest, Sha256};
use tokenizers::Tokenizer;

use crate::encoder::MAX_LEN;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpanKind {
    Value,
    Comparator,
    Unit,
    Date,
    DefinedTerm,
    Reference,
    Heading,
    List,
}

impl SpanKind {
    pub const ALL: [Self; 8] = [
        Self::Value,
        Self::Comparator,
        Self::Unit,
        Self::Date,
        Self::DefinedTerm,
        Self::Reference,
        Self::Heading,
        Self::List,
    ];

    pub fn label(self) -> &'static str {
        match self {
            Self::Value => "value",
            Self::Comparator => "comparator",
            Self::Unit => "unit",
            Self::Date => "date",
            Self::DefinedTerm => "defined term",
            Self::Reference => "reference",
            Self::Heading => "heading",
            Self::List => "list",
        }
    }
}

#[derive(Debug)]
pub enum Error {
    Read(std::io::Error),
    Tokenizer(tokenizers::Error),
    Shaping,
    Length { tokens: usize },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Read(error) => error.fmt(f),
            Self::Tokenizer(error) => error.fmt(f),
            Self::Shaping => f.write_str("the checkpoint tokenizer has padding or truncation"),
            Self::Length { tokens } => {
                write!(
                    f,
                    "the prepared text has {tokens} tokens and the encoder reads {MAX_LEN}"
                )
            }
        }
    }
}

impl std::error::Error for Error {}

/// The word the span head addresses, and where the encoder holds its state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Word {
    pub bytes: Range<usize>,
    pub token: usize,
}

pub struct Prepared {
    pub ids: Vec<u32>,
    pub words: Vec<Word>,
    pub parent: usize,
    pub labels: Vec<(SpanKind, usize)>,
}

pub struct Processor {
    tokenizer: Tokenizer,
    digest: [u8; 32],
}

impl Processor {
    pub fn load(checkpoint: &Path) -> Result<Self, Error> {
        let bytes = std::fs::read(checkpoint.join("tokenizer.json")).map_err(Error::Read)?;
        let tokenizer = Tokenizer::from_bytes(&bytes).map_err(Error::Tokenizer)?;
        if tokenizer.get_padding().is_some() || tokenizer.get_truncation().is_some() {
            return Err(Error::Shaping);
        }
        Ok(Self {
            tokenizer,
            digest: Sha256::digest(&bytes).into(),
        })
    }

    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }

    fn add(&self, ids: &mut Vec<u32>, value: &str) -> Result<(), Error> {
        let encoding = self
            .tokenizer
            .encode_fast(value, false)
            .map_err(Error::Tokenizer)?;
        ids.extend_from_slice(encoding.get_ids());
        Ok(())
    }

    /// Prepare one complete text chunk. Capacity is the model's token context. A caller with
    /// more text subdivides the input, retaining the original byte addresses of each chunk.
    pub fn entities(&self, original: &str, kinds: &[SpanKind]) -> Result<Prepared, Error> {
        let mut ids = Vec::new();
        self.add(&mut ids, "(")?;
        let parent = ids.len();
        for value in ["[P]", "entities", "("] {
            self.add(&mut ids, value)?;
        }
        let mut labels = Vec::with_capacity(kinds.len());
        for kind in kinds {
            labels.push((*kind, ids.len()));
            self.add(&mut ids, "[E]")?;
            self.add(&mut ids, kind.label())?;
        }
        for value in [")", ")", "[SEP_TEXT]"] {
            self.add(&mut ids, value)?;
        }

        let text = if matches!(original.chars().next_back(), Some('.' | '!' | '?')) {
            Cow::Borrowed(original)
        } else {
            Cow::Owned(format!("{original}."))
        };
        let mut bytes_at = 0;
        let mut words = Vec::new();
        while bytes_at < text.len() {
            let next = &text[bytes_at..];
            let first = next
                .chars()
                .next()
                .expect("the rest of the text has a character");
            if space(first) {
                bytes_at += first.len_utf8();
                continue;
            }
            let length = word_end(next, first);
            words.push(Word {
                bytes: bytes_at..(bytes_at + length).min(original.len()),
                token: ids.len(),
            });
            self.add(&mut ids, &next[..length].to_lowercase())?;
            bytes_at += length;
        }
        if ids.len() > MAX_LEN {
            return Err(Error::Length { tokens: ids.len() });
        }
        Ok(Prepared {
            ids,
            words,
            parent,
            labels,
        })
    }
}

fn space(c: char) -> bool {
    c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
}

fn latin(c: char) -> bool {
    // Unicode case-insensitive matching of the reference splitter's Latin letter class.
    c.is_ascii_alphabetic() || matches!(c, 'İ' | 'ı' | 'ſ' | 'K')
}

fn word(c: char) -> bool {
    c.is_alphanumeric()
        || matches!(c, '_' | '\u{200c}' | '\u{200d}')
        || matches!(
            CodePointMapData::<GeneralCategory>::new().get(c),
            GeneralCategory::NonspacingMark
                | GeneralCategory::EnclosingMark
                | GeneralCategory::SpacingMark
        )
}

fn through(text: &str, predicate: impl Fn(char) -> bool) -> usize {
    for (at, c) in text.char_indices() {
        if !predicate(c) {
            return at;
        }
    }
    text.len()
}

fn strip_url_prefix(text: &str, prefix: &str) -> Option<usize> {
    let mut consumed = 0;
    let mut chars = text.chars();
    for required in prefix.chars() {
        let found = chars.next()?;
        if !found.eq_ignore_ascii_case(&required) && !(found == 'ſ' && required == 's') {
            return None;
        }
        consumed += found.len_utf8();
    }
    let end = consumed + through(&text[consumed..], |c| !space(c));
    (end > consumed).then_some(end)
}

fn email(text: &str) -> Option<usize> {
    let local = through(text, |c| {
        latin(c) || c.is_ascii_digit() || matches!(c, '.' | '_' | '%' | '+' | '-')
    });
    if local == 0 || text.as_bytes().get(local) != Some(&b'@') {
        return None;
    }
    let after = &text[local + 1..];
    let domain = through(after, |c| {
        latin(c) || c.is_ascii_digit() || c == '.' || c == '-'
    });
    for (dot, character) in after[..domain].char_indices().rev() {
        if character != '.' {
            continue;
        }
        let suffix = &after[dot + 1..domain];
        let end = through(suffix, latin);
        if dot > 0 && suffix[..end].chars().nth(1).is_some() {
            return Some(local + 1 + dot + 1 + end);
        }
    }
    None
}

fn word_end(text: &str, first: char) -> usize {
    for prefix in ["https://", "http://", "www."] {
        if let Some(end) = strip_url_prefix(text, prefix) {
            return end;
        }
    }
    if let Some(end) = email(text) {
        return end;
    }
    if first == '@' {
        return 1 + through(&text[1..], |c| latin(c) || c.is_ascii_digit() || c == '_');
    }
    if !word(first) {
        return first.len_utf8();
    }
    let mut end = through(text, word);
    while text.as_bytes().get(end) == Some(&b'-') {
        let continuation = through(&text[end + 1..], word);
        if continuation == 0 {
            break;
        }
        end += 1 + continuation;
    }
    end
}
