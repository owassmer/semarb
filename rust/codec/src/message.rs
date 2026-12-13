//! Messages read by their declaration.
//!
//! A source declaration states the records its venue's messages hold and where each message
//! holds them (`rows/sources/<origin>.json`, `"records"` and `"messages"`). `build.rs` writes
//! one reader per record and per message from those statements, and this module is what those
//! readers call: a payload scanned with every token's place kept ([`scan`]), and a
//! [`Statement`] that reads each token as the declaration says it is encoded.
//!
//! What a statement keeps of a token that is not encoded as declared, or that the declaration
//! does not name, is what the token itself says: a number is a number, a flag a flag, a text a
//! text, under the member's own path. Nothing is read out of how a value happens to be spelled,
//! and nothing a record holds is left out unless the declaration withholds it. A `null`, an
//! empty text and an empty name state nothing.
//!
//! Every parameter comes with the bytes it was read from, so that a statement can be cited to
//! its place in the payload as recorded.

pub mod scan;

use exact::name::{Agreement, Quantity, Scoped, Source};
use exact::schema::{Param, ParamValue};
use exact::text::Text;
use view::Event;

use crate::num;
use crate::DecodeError;
use scan::{Doc, Kind, Value};

mod generated {
    use super::{Frame, Kind, Stated, Statement, Value};
    use crate::DecodeError;

    include!(concat!(env!("OUT_DIR"), "/messages.rs"));
}

pub use generated::Message;

/// The frame a message arrived as: who fetched it, on what channel, and the account the
/// connection is signed in as (empty for a public one).
#[derive(Clone, Copy, Debug)]
pub struct Frame<'a> {
    pub origin: &'a str,
    pub channel: &'a str,
    pub account: &'a str,
}

/// A run of a payload's bytes: its first, and one past its last.
pub type Span = (usize, usize);

/// Where one statement was read: the frame, the venue whose record it is, and for each of its
/// parameters, in order, the tokens the parameter was read from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cited {
    pub origin: String,
    pub channel: String,
    pub venue: &'static str,
    pub spans: Vec<Vec<Span>>,
}

/// What one payload states: its events, and beside each where it was read.
#[derive(Default)]
pub struct Stated {
    pub events: Vec<Event>,
    pub cited: Vec<Cited>,
}

/// Read one payload as the message a declaration says it is.
pub fn read(message: Message, frame: Frame<'_>, payload: &[u8]) -> Result<Stated, DecodeError> {
    let doc = Doc::scan(payload)
        .map_err(|why| DecodeError::new(frame.origin, frame.channel, format!("json: {why}")))?;
    let mut stated = Stated::default();
    generated::read(message, frame, doc.root(), &mut stated)?;
    Ok(stated)
}

fn term(name: &str) -> Quantity {
    Quantity::of(Scoped::of(b"term", name.as_bytes()))
}

/// The decimal a number or a string token writes, exactly.
fn decimal(value: Value<'_>) -> Option<exact::num::Q> {
    match value.kind() {
        Kind::Number => num::read_q(value.written().as_bytes()),
        Kind::String => value.text().and_then(|text| num::read_q(text.as_bytes())),
        Kind::Object | Kind::Array | Kind::Flag(_) | Kind::Null => None,
    }
}

/// A string token's text, where it has any.
fn stated_text(value: Value<'_>) -> Option<std::borrow::Cow<'_, str>> {
    value.text().filter(|text| !text.is_empty())
}

/// What one record states of its subject, as it is read.
pub struct Statement<'f> {
    frame: Frame<'f>,
    venue: &'static str,
    record: &'static str,
    registry: &'static str,
    subject: String,
    params: Vec<Param>,
    spans: Vec<Vec<Span>>,
}

impl<'f> Statement<'f> {
    /// Begin the statement of one record of `venue`, about the subject its declaration says
    /// the record names. A record that names none states nothing a reader could attribute.
    pub fn about(
        frame: Frame<'f>,
        venue: &'static str,
        record: &'static str,
        registry: &'static str,
        subject: Option<Value<'_>>,
    ) -> Result<Self, DecodeError> {
        let Some(subject) = subject.and_then(stated_text) else {
            return Err(DecodeError::new(
                frame.origin,
                frame.channel,
                format!("a {venue} {record} record names no subject"),
            ));
        };
        Ok(Self {
            frame,
            venue,
            record,
            registry,
            subject: subject.into_owned(),
            params: Vec::new(),
            spans: Vec::new(),
        })
    }

    /// Whether the record has stated the parameter `name`.
    pub fn states(&self, name: &str) -> bool {
        let quantity = term(name);
        self.params.iter().any(|param| param.quantity == quantity)
    }

    fn push(&mut self, name: &str, value: ParamValue, at: Value<'_>) {
        self.params.push(Param { quantity: term(name), value });
        self.spans.push(vec![at.span()]);
    }

    /// A text the venue states in the message itself: a source named by the field it is in
    /// and by this record's subject.
    fn inline(&mut self, name: &str, registry: &str, text: &str, at: Value<'_>) {
        let source = Source::of(Scoped::of(registry.as_bytes(), self.subject.as_bytes()));
        let text = Text::from_bytes(text.as_bytes());
        self.push(name, ParamValue::Inline { source, text }, at);
    }

    /// An exact decimal, written as a JSON number or inside a string.
    pub fn decimal(&mut self, name: &str, value: Value<'_>) {
        match decimal(value) {
            Some(q) => self.push(name, ParamValue::Scalar { value: q }, value),
            None => self.unlisted(name, value),
        }
    }

    pub fn flag(&mut self, name: &str, value: Value<'_>) {
        match value.flag() {
            Some(flag) => self.push(name, ParamValue::Flag { value: flag }, value),
            None => self.unlisted(name, value),
        }
    }

    /// An instant written as RFC 3339, on the venue's clock.
    pub fn rfc3339(&mut self, name: &str, value: Value<'_>) {
        let read = stated_text(value).and_then(|text| num::parse_rfc3339(self.venue, &text));
        match read {
            Some(instant) => self.push(name, ParamValue::Instant { value: instant }, value),
            None => self.unlisted(name, value),
        }
    }

    /// An instant written as whole seconds since the Unix epoch, on the venue's clock.
    pub fn unix_seconds(&mut self, name: &str, value: Value<'_>) {
        match value.number().map(str::parse::<i64>) {
            Some(Ok(seconds)) => {
                let instant = num::unix_secs_instant(self.venue, seconds);
                self.push(name, ParamValue::Instant { value: instant }, value);
            }
            Some(Err(_)) | None => self.unlisted(name, value),
        }
    }

    /// An instant written as whole milliseconds since the Unix epoch, on the venue's clock.
    pub fn unix_millis(&mut self, name: &str, value: Value<'_>) {
        match value.number().map(str::parse::<i64>) {
            Some(Ok(millis)) => {
                let instant = num::unix_millis_instant(self.venue, millis);
                self.push(name, ParamValue::Instant { value: instant }, value);
            }
            Some(Err(_)) | None => self.unlisted(name, value),
        }
    }

    /// An asset, by its code.
    pub fn asset(&mut self, name: &str, value: Value<'_>) {
        match stated_text(value) {
            Some(code) => self.push(name, ParamValue::Asset { asset: num::asset(&code) }, value),
            None => self.unlisted(name, value),
        }
    }

    /// A text of a source in `registry`.
    pub fn text(&mut self, name: &str, registry: &str, value: Value<'_>) {
        match stated_text(value) {
            Some(text) => self.inline(name, registry, &text, value),
            None => self.unlisted(name, value),
        }
    }

    /// Another agreement, by its name in `registry`.
    pub fn agreement(&mut self, name: &str, registry: &str, value: Value<'_>) {
        match stated_text(value) {
            Some(id) => {
                let agreement = Agreement::of(Scoped::of(registry.as_bytes(), id.as_bytes()));
                self.push(name, ParamValue::Agreement { agreement }, value);
            }
            None => self.unlisted(name, value),
        }
    }

    /// One of the values a venue names in `registry`.
    pub fn quantity(&mut self, name: &str, registry: &str, value: Value<'_>) {
        match stated_text(value) {
            Some(id) => {
                let quantity = Quantity::of(Scoped::of(registry.as_bytes(), id.as_bytes()));
                self.push(name, ParamValue::Quantity { quantity }, value);
            }
            None => self.unlisted(name, value),
        }
    }

    /// A document, by its name in `registry`.
    pub fn source(&mut self, name: &str, registry: &str, value: Value<'_>) {
        match stated_text(value) {
            Some(id) => {
                let source = Source::of(Scoped::of(registry.as_bytes(), id.as_bytes()));
                self.push(name, ParamValue::Source { source }, value);
            }
            None => self.unlisted(name, value),
        }
    }

    /// Keep a value as its tokens say, each leaf under its own path from `name`: a number as a
    /// decimal, a flag as a flag, a text as the text of a source named by the venue, the
    /// record and the path.
    pub fn unlisted(&mut self, name: &str, value: Value<'_>) {
        let mut pending = vec![(name.to_owned(), value)];
        while let Some((name, value)) = pending.pop() {
            match value.kind() {
                Kind::Object => {
                    let from = pending.len();
                    for member in value.members() {
                        if let Some(key) = member.name() {
                            pending.push((format!("{name}.{key}"), member));
                        }
                    }
                    pending[from..].reverse();
                }
                Kind::Array => {
                    let from = pending.len();
                    for (index, element) in value.elements().enumerate() {
                        pending.push((format!("{name}[{index}]"), element));
                    }
                    pending[from..].reverse();
                }
                Kind::Number => match decimal(value) {
                    Some(q) => self.push(&name, ParamValue::Scalar { value: q }, value),
                    None => self.written(&name, value.written(), value),
                },
                Kind::Flag(flag) => self.push(&name, ParamValue::Flag { value: flag }, value),
                Kind::String => {
                    if let Some(text) = stated_text(value) {
                        self.written(&name, &text, value);
                    }
                }
                Kind::Null => {}
            }
        }
    }

    fn written(&mut self, name: &str, text: &str, at: Value<'_>) {
        let registry = format!("{} {}_field:{name}", self.venue, self.record);
        self.inline(name, &registry, text, at);
    }

    fn cited(&mut self) -> Cited {
        Cited {
            origin: self.frame.origin.to_owned(),
            channel: self.frame.channel.to_owned(),
            venue: self.venue,
            spans: std::mem::take(&mut self.spans),
        }
    }

    fn subject(&self) -> Agreement {
        Agreement::of(Scoped::of(self.registry.as_bytes(), self.subject.as_bytes()))
    }

    /// End the statement as the declaration of a listing constituted by the source `code` of
    /// `registry`.
    pub fn listing(mut self, registry: &str, code: &str, out: &mut Stated) {
        out.cited.push(self.cited());
        out.events.push(Event::ListingDeclared {
            listing: self.subject(),
            constituting_source: Source::of(Scoped::of(registry.as_bytes(), code.as_bytes())),
            params: self.params,
            legs: Vec::new(),
        });
    }

    /// End the statement as terms of an agreement that listings are under.
    pub fn agreement_terms(mut self, out: &mut Stated) {
        out.cited.push(self.cited());
        out.events.push(Event::AgreementTerms { agreement: self.subject(), params: self.params });
    }

    /// End the statement as terms of the frame's account at the venue, scoped by the subject.
    /// `whole` where the record is the venue's whole statement of that scope, so that a
    /// quantity it no longer states is withdrawn.
    pub fn account_terms(mut self, whole: bool, out: &mut Stated) {
        out.cited.push(self.cited());
        out.events.push(Event::AccountTerms {
            replace_scope: whole,
            origin: self.venue.to_owned(),
            account: self.frame.account.to_owned(),
            scope: self.subject(),
            params: self.params,
        });
    }
}
