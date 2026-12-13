//! Public issuer observations, including codes with no numeric rendering.
//! A version can occur on several envelopes. Preserve all physical receipts;
//! never order revisions by fetch time or infer a first print from absence.
use crate::{Event, Stamp};
use exact::name::{Party, Quantity, Scoped};
use exact::{
    instant::UtcInstant,
    num::Q,
    schema::{Digest, Passage, SourceVersion},
    unit::UnitSpec,
};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Series {
    pub party: String,
    pub quantity: String,
    pub subject: String,
    pub period: String,
    pub unit: String,
}
#[derive(Clone, PartialEq, Eq)]
pub struct Observation {
    pub series: Series,
    /// Other names stated on the very same row, not additional observations.
    pub aliases: Vec<Series>,
    /// Verbatim wire coordinates, including the publication header and basis.
    pub fields: std::collections::BTreeMap<String, Passage>,
    pub value: Passage,
    pub literal: String,
    pub status: Option<String>,
    pub official: Option<bool>,
    pub numeric: Option<Q>,
    pub scale: Option<UnitSpec>,
    pub published_at: Option<UtcInstant>,
    pub valid_at: Option<UtcInstant>,
    pub revision_seq: Option<u32>,
    pub supersedes: Option<Digest>,
    pub seq: u64,
    pub stamp: Stamp,
}
/// A publication envelope from a verified public source. The map addresses
/// decoded UTF-8 boundaries back into the original response, including JSON
/// escapes. Its logical issue time is not the date of a measurement.
#[derive(Clone, PartialEq, Eq)]
pub struct Bulletin {
    pub version: SourceVersion,
    pub product: String,
    pub office: String,
    pub heading: String,
    pub issued: UtcInstant,
    pub issue_label: String,
    pub seq: u64,
    pub text: String,
    pub boundaries: Vec<usize>,
}
impl Bulletin {
    pub fn cite(&self, span: std::ops::Range<usize>) -> Result<Passage, String> {
        if self.text.get(span.clone()).is_none_or(str::is_empty) {
            return Err("empty or foreign bulletin span".into());
        }
        let offset = |i: usize| {
            u64::try_from(*self.boundaries.get(i).ok_or("unmapped byte")?)
                .map(exact::num::Mag::from_u64)
                .map_err(|_| "bulletin address overflow")
        };
        let span = exact::schema::ByteSpan::of(offset(span.start)?, offset(span.end)?)
            .ok_or("reversed release address")?;
        Ok(Passage {
            version: self.version.clone(),
            span,
        })
    }
}
impl Observation {
    pub fn series_keys(&self) -> impl Iterator<Item = &Series> {
        std::iter::once(&self.series).chain(&self.aliases)
    }
    /// Only a publisher-numbered, dimensioned numeric report fits the
    /// established OfficialRelease event. Coded/unordered releases stay intact.
    pub fn numbered(&self) -> Option<Event> {
        let s = &self.series;
        Some(Event::OfficialRelease {
            party: Party::of(Scoped::of(b"party", s.party.as_bytes())),
            quantity: Quantity::of(Scoped::of(s.quantity.as_bytes(), s.subject.as_bytes())),
            period: s.period.clone(),
            value: self.numeric.clone()?,
            unit: self.scale.clone()?,
            revision_seq: self.revision_seq?,
            published_at: self.published_at.clone(),
            valid_at: self.valid_at.clone(),
        })
    }
}
