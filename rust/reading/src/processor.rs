//! The token and passage coordinates of GLiNER2.5's entity input. The checkpoint's tokenizer
//! gives subword ids. GLiNER's published processor supplies the word boundary rules, the entity
//! schema, and the first-subword map. Word ranges address the caller's original UTF-8 bytes.
//!
//! The caller supplies the label vocabulary. The reference manifest records the
//! exact schema used for a parity check.

use std::borrow::Cow;
use std::fmt;
use std::ops::Range;
use std::path::Path;

use icu_properties::props::GeneralCategory;
use icu_properties::CodePointMapData;
use sha2::{Digest, Sha256};
use tokenizers::Tokenizer;

use crate::encoder::MAX_LEN;

/// The ordered span labels a reader version asks for, and the digest of the file that states them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Labels {
    names: Vec<String>,
    digest: [u8; 32],
}

impl Labels {
    /// Read a label file: a JSON array of distinct, non-empty label texts, in prompt order.
    pub fn read(path: &Path) -> Result<Labels, Error> {
        let bytes = std::fs::read(path).map_err(Error::Read)?;
        let names: Vec<String> =
            serde_json::from_slice(&bytes).map_err(|e| Error::Labels(e.to_string()))?;
        Labels::of(names, Sha256::digest(&bytes).into())
    }

    /// Labels as another record states them (a reference fixture's manifest), with that record's
    /// digest.
    pub fn of(names: Vec<String>, digest: [u8; 32]) -> Result<Labels, Error> {
        if names.is_empty() {
            return Err(Error::Labels("the label set states no label".to_owned()));
        }
        for (at, name) in names.iter().enumerate() {
            if name.trim().is_empty() {
                return Err(Error::Labels(format!("label {at} has no text")));
            }
            if names[..at].contains(name) {
                return Err(Error::Labels(format!("label {name:?} is stated twice")));
            }
        }
        Ok(Labels { names, digest })
    }

    pub fn names(&self) -> &[String] {
        &self.names
    }

    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }
}

/// One label of a prepared input, and the token its prompt state is read at.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Label {
    pub name: String,
    pub token: usize,
}

#[derive(Debug)]
pub enum Error {
    Read(std::io::Error),
    Labels(String),
    Tokenizer(tokenizers::Error),
    Shaping,
    Length { tokens: usize },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Read(error) => error.fmt(f),
            Self::Labels(reason) => f.write_str(reason),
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
    pub labels: Vec<Label>,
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

    /// Native tokenization without a task prefix, padding, special tokens or
    /// truncation. A caller partitions the returned sequence, never the text.
    pub fn raw_ids(&self, text: &str) -> Result<Vec<u32>, String> {
        let mut ids = Vec::new();
        self.add(&mut ids, text).map_err(|e| e.to_string())?;
        Ok(ids)
    }

    /// Raw token IDs plus original UTF-8 byte addresses. The tokenizer may
    /// map several tokens to one input span; preserve all of them.
    pub fn aligned(&self, text: &str) -> Result<Vec<(u32, Range<usize>)>, String> {
        let encoding = self
            .tokenizer
            .encode(text, false)
            .map_err(|e| e.to_string())?;
        if encoding.get_ids().len() != encoding.get_offsets().len() {
            return Err("unaddressed tokens".into());
        }
        encoding
            .get_ids()
            .iter()
            .zip(encoding.get_offsets())
            .map(|(&id, &(start, end))| {
                let range = start..end;
                text.get(range.clone())
                    .ok_or("invalid token byte address")?;
                Ok((id, range))
            })
            .collect()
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
    pub fn entities(&self, original: &str, labels: &Labels) -> Result<Prepared, Error> {
        self.prepare(
            original,
            "entities",
            "[E]",
            labels.names().iter().map(String::as_str),
        )
    }

    /// Prepare the directional relation schema used by the published relation scorer.
    pub(crate) fn relation(&self, original: &str, relation: &str) -> Result<Prepared, Error> {
        if relation.trim().is_empty() {
            return Err(Error::Labels("a relation has no name".to_owned()));
        }
        self.prepare(original, relation, "[R]", ["head", "tail"])
    }

    /// Prepare a zero-decode classification partition:
    /// `( [P] <task>[: <prompt>] [DESCRIPTION] <label>: <desc> ... ( [L] <label> ... ) ) [SEP_TEXT] <text>`.
    pub fn classification(
        &self,
        original: &str,
        task: &str,
        prompt: Option<&str>,
        options: &[(&str, Option<&str>)],
    ) -> Result<Prepared, Error> {
        if task.trim().is_empty() {
            return Err(Error::Labels("a classification task has no name".to_owned()));
        }
        if options.is_empty() {
            return Err(Error::Labels("a classification partition has no options".to_owned()));
        }
        let mut ids = Vec::new();
        self.add(&mut ids, "(")?;
        let parent = ids.len();
        self.add(&mut ids, "[P]")?;
        match prompt.filter(|p| !p.trim().is_empty()) {
            Some(p) => self.add(&mut ids, &format!("{task}: {p}"))?,
            None => self.add(&mut ids, task)?,
        }
        for &(label, desc) in options {
            if label.trim().is_empty() {
                return Err(Error::Labels("a classification option has no name".to_owned()));
            }
            if let Some(d) = desc.filter(|d| !d.trim().is_empty()) {
                self.add(&mut ids, "[DESCRIPTION]")?;
                self.add(&mut ids, &format!("{label}: {d}"))?;
            }
        }
        self.add(&mut ids, "(")?;
        let mut labels = Vec::with_capacity(options.len());
        for &(label, _) in options {
            labels.push(Label {
                name: label.to_owned(),
                token: ids.len(),
            });
            self.add(&mut ids, "[L]")?;
            self.add(&mut ids, label)?;
        }
        for value in [")", ")", "[SEP_TEXT]"] {
            self.add(&mut ids, value)?;
        }
        let words = self.append_text(&mut ids, original)?;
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

    fn prepare<'a>(
        &self,
        original: &str,
        parent_text: &str,
        marker: &str,
        labels: impl IntoIterator<Item = &'a str>,
    ) -> Result<Prepared, Error> {
        let mut ids = Vec::new();
        self.add(&mut ids, "(")?;
        let parent = ids.len();
        for value in ["[P]", parent_text, "("] {
            self.add(&mut ids, value)?;
        }
        let mut prompt = Vec::new();
        for name in labels {
            prompt.push(Label {
                name: name.to_owned(),
                token: ids.len(),
            });
            self.add(&mut ids, marker)?;
            self.add(&mut ids, name)?;
        }
        for value in [")", ")", "[SEP_TEXT]"] {
            self.add(&mut ids, value)?;
        }
        let words = self.append_text(&mut ids, original)?;
        if ids.len() > MAX_LEN {
            return Err(Error::Length { tokens: ids.len() });
        }
        Ok(Prepared {
            ids,
            words,
            parent,
            labels: prompt,
        })
    }

    fn append_text(&self, ids: &mut Vec<u32>, original: &str) -> Result<Vec<Word>, Error> {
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
            self.add(ids, &next[..length].to_lowercase())?;
            bytes_at += length;
        }
        Ok(words)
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
