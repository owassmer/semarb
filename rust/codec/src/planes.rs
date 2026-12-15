//! Which plane of the desk a frame goes to, as its origin's declaration states it.
//!
//! The desk folds three things apart, each on its own: custody (the word, our accounts, pools
//! and orders, and the terms of what we hold), the market (books, trades, prices and the series
//! quotes are made from) and the catalog (listings, their terms, texts and lifecycle, and the
//! documents that govern them). A declaration states, for every channel its readers bind, where
//! that channel's frames go (`"planes"`):
//!
//! - `frames`: a channel every frame of which goes to one place;
//! - `envelopes`: a channel whose connection carries several planes' messages, each message going
//!   where the one envelope it is goes: a JSON object by the value of one of its members or by the
//!   member that holds its body, an SBE message by its template, or a message that opens with its
//!   id as four big-endian bytes;
//! - `named`: a recorder's channel whose records each describe another channel's frames (a request
//!   it sent, a session it opened), going where that channel's frames go.
//!
//! A frame several planes read goes to each of them: a series that settles contracts to the market
//! and the catalog, the map of a run's streams or a reply about a connection to all three. A
//! declaration that states planes places every channel it binds, and a message of a channel placed
//! by envelope is placed only when exactly one of the channel's envelopes is that message. A run whose declaration states no planes, recorded before
//! declarations did, is placed by what this build's declaration of the same origin states for the
//! same channel grammar ([`crate::Codecs::plane`]).

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::message::scan::{Doc, Refusal};

/// One of the desk's planes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Plane {
    /// The word, our accounts, pools and orders, and the terms of what we hold.
    Custody,
    /// Books, trades, prices and the series quotes are made from.
    Market,
    /// Listings, their terms, texts and lifecycle, and the documents that govern them.
    Catalog,
}

/// The planes a frame goes to: one or more. Declared as one plane's name, or as a list of two or
/// more planes for a frame several planes read (a series that settles contracts is the market's
/// and the catalog's; a reply about a connection, every plane's).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(try_from = "Stated", into = "Stated")]
pub struct Place {
    custody: bool,
    market: bool,
    catalog: bool,
}

impl Place {
    /// The one plane `plane`.
    pub fn one(plane: Plane) -> Self {
        Self::of(&[plane])
    }

    /// Every plane of `planes`.
    pub fn of(planes: &[Plane]) -> Self {
        Self {
            custody: planes.contains(&Plane::Custody),
            market: planes.contains(&Plane::Market),
            catalog: planes.contains(&Plane::Catalog),
        }
    }

    /// Whether a frame placed here goes to `plane`.
    pub fn has(&self, plane: Plane) -> bool {
        match plane {
            Plane::Custody => self.custody,
            Plane::Market => self.market,
            Plane::Catalog => self.catalog,
        }
    }

    /// The planes a frame placed here goes to.
    pub fn planes(&self) -> impl Iterator<Item = Plane> + '_ {
        [Plane::Custody, Plane::Market, Plane::Catalog]
            .into_iter()
            .filter(|plane| self.has(*plane))
    }

    fn union(&self, other: &Self) -> Self {
        Self {
            custody: self.custody || other.custody,
            market: self.market || other.market,
            catalog: self.catalog || other.catalog,
        }
    }
}

/// A place as a declaration states it.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(untagged)]
enum Stated {
    One(Plane),
    Several(Vec<Plane>),
}

impl TryFrom<Stated> for Place {
    type Error = String;

    fn try_from(stated: Stated) -> Result<Self, String> {
        match stated {
            Stated::One(plane) => Ok(Place::one(plane)),
            Stated::Several(planes) => {
                let place = Place::of(&planes);
                match planes.as_slice() {
                    [] => Err("a list of no planes places a frame nowhere".to_owned()),
                    [plane] => Err(format!("{plane:?} is stated by its name, not as a list")),
                    [_, _, ..] if place.planes().count() == planes.len() => Ok(place),
                    [_, _, ..] => Err(format!("{planes:?} names a plane twice")),
                }
            }
        }
    }
}

impl From<Place> for Stated {
    fn from(place: Place) -> Self {
        let planes: Vec<Plane> = place.planes().collect();
        match planes.as_slice() {
            [plane] => Stated::One(*plane),
            [] | [_, _, ..] => Stated::Several(planes),
        }
    }
}

/// What one declaration states of where its channels' frames go, by channel grammar.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Planes {
    /// Channels every frame of which goes to one place.
    #[serde(default)]
    pub(crate) frames: BTreeMap<String, Place>,
    /// Channels whose connection carries several planes' messages.
    #[serde(default)]
    pub(crate) envelopes: BTreeMap<String, Vec<Placed>>,
    /// A recorder's channels whose records describe another channel's frames.
    #[serde(default)]
    pub(crate) named: BTreeMap<String, Named>,
}

/// One envelope of a channel that carries several planes' messages, and where it goes. It states
/// exactly one form.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Placed {
    pub(crate) place: Place,
    /// A JSON object whose member at `tag` holds one of `values`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) json: Option<Tagged>,
    /// An SBE message of one schema version whose template is one of `templates`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) sbe: Option<Templates>,
    /// A message whose first four bytes, big-endian, are one of these ids.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) id_u32_be: Option<BTreeSet<u32>>,
    /// A JSON object that holds its body in one of these members.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) bodies: Option<BTreeSet<String>>,
    /// The frames this envelope places restate a listing's lifecycle state (PMUS's ws/markets
    /// frames that state a market open, placed on the market alone while every other state is the
    /// catalog's too). A change of that state is the catalog's wherever its frame goes, so the
    /// socket's writer states each change as a record of its own (`intake::lifecycle`).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub(crate) restates_catalog: bool,
}

/// A JSON object by the value of one of its members: a member of the object, or one within a
/// member, its names joined by `.` (PMUS's `marketData.state`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Tagged {
    pub(crate) tag: String,
    pub(crate) values: BTreeSet<String>,
}

/// SBE messages of one schema version, by template.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Templates {
    pub(crate) schema: u16,
    pub(crate) version: u16,
    pub(crate) templates: BTreeSet<u16>,
}

/// The members of a recorder's record that name the origin and the channel it describes.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Named {
    pub(crate) origin: String,
    pub(crate) channel: String,
}

/// Where one frame of a channel goes, as its declaration's planes state it: to a place, or where
/// the frames of the channel it names go.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Placement {
    At(Place),
    Of { origin: String, channel: String },
}

impl Planes {
    /// The planes a declaration states, checked against the channel grammars it binds: every
    /// bound grammar is placed in exactly one way, nothing unbound is placed, every envelope
    /// states one form, and no message can be two envelopes of one channel.
    pub(crate) fn parse(stated: &serde_json::Value, bound: &BTreeSet<&str>) -> Result<Self, String> {
        let planes: Planes =
            serde_json::from_value(stated.clone()).map_err(|e| format!("planes: {e}"))?;
        let mut placed = BTreeSet::new();
        for grammar in planes
            .frames
            .keys()
            .chain(planes.envelopes.keys())
            .chain(planes.named.keys())
        {
            if !bound.contains(grammar.as_str()) {
                return Err(format!("planes place channel {grammar:?}, which binds no reader"));
            }
            if !placed.insert(grammar.as_str()) {
                return Err(format!("planes place channel {grammar:?} in more than one way"));
            }
        }
        if let Some(unplaced) = bound.iter().find(|grammar| !placed.contains(**grammar)) {
            return Err(format!("planes place no frame of channel {unplaced:?}"));
        }
        for (grammar, envelopes) in &planes.envelopes {
            check_envelopes(envelopes).map_err(|why| format!("planes of {grammar:?}: {why}"))?;
        }
        Ok(planes)
    }

    /// Where a frame of the channel `grammar` binds goes. `None` when these planes place no frame
    /// of that grammar.
    pub(crate) fn place(&self, grammar: &str, payload: &[u8]) -> Option<Result<Placement, String>> {
        if let Some(place) = self.frames.get(grammar) {
            return Some(Ok(Placement::At(*place)));
        }
        if let Some(envelopes) = self.envelopes.get(grammar) {
            return Some(enveloped(envelopes, payload).map(Placement::At));
        }
        let named = self.named.get(grammar)?;
        Some(named_by(named, payload))
    }

    /// Whether an envelope of the channel `grammar` binds places frames that restate a listing's
    /// lifecycle state ([`Placed::restates_catalog`]).
    pub(crate) fn restates_catalog(&self, grammar: &str) -> bool {
        self.envelopes.get(grammar).is_some_and(|envelopes| envelopes.iter().any(|envelope| envelope.restates_catalog))
    }

    /// Where the frames of the channel `grammar` binds go, where that does not depend on the
    /// frame: its place, or for a channel whose connection carries several planes' messages,
    /// every plane any of them goes to. `None` for a channel these planes place by what its
    /// records name, or not at all.
    pub(crate) fn of_channel(&self, grammar: &str) -> Option<Place> {
        if let Some(place) = self.frames.get(grammar) {
            return Some(*place);
        }
        let envelopes = self.envelopes.get(grammar)?;
        let mut planes = envelopes.iter().map(|envelope| envelope.place);
        let first = planes.next()?;
        Some(planes.fold(first, |all, place| all.union(&place)))
    }
}

/// How a declaration places one channel grammar.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Entry {
    Frames(Place),
    Envelopes(Vec<Placed>),
    Named(Named),
}

impl Planes {
    /// How these planes place the channel grammar `grammar`.
    pub(crate) fn entry(&self, grammar: &str) -> Option<Entry> {
        if let Some(place) = self.frames.get(grammar) {
            return Some(Entry::Frames(*place));
        }
        if let Some(envelopes) = self.envelopes.get(grammar) {
            return Some(Entry::Envelopes(envelopes.clone()));
        }
        self.named.get(grammar).map(|named| Entry::Named(named.clone()))
    }

    /// Place the channel grammar `grammar` as `entry` does.
    pub(crate) fn put(&mut self, grammar: &str, entry: Entry) {
        match entry {
            Entry::Frames(place) => {
                self.frames.insert(grammar.to_owned(), place);
            }
            Entry::Envelopes(envelopes) => {
                self.envelopes.insert(grammar.to_owned(), envelopes);
            }
            Entry::Named(named) => {
                self.named.insert(grammar.to_owned(), named);
            }
        }
    }
}

fn check_envelopes(envelopes: &[Placed]) -> Result<(), String> {
    let mut tags: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    let mut templates: BTreeSet<(u16, u16, u16)> = BTreeSet::new();
    let mut ids: BTreeSet<u32> = BTreeSet::new();
    let mut bodies: BTreeSet<&str> = BTreeSet::new();
    for envelope in envelopes {
        let forms = usize::from(envelope.json.is_some())
            + usize::from(envelope.sbe.is_some())
            + usize::from(envelope.id_u32_be.is_some())
            + usize::from(envelope.bodies.is_some());
        if forms != 1 {
            return Err(format!("an envelope states {forms} forms, where it states one"));
        }
        if let Some(tagged) = &envelope.json {
            let values = tags.entry(tagged.tag.as_str()).or_default();
            for value in &tagged.values {
                if !values.insert(value.as_str()) {
                    return Err(format!("{}: {value:?} is in two envelopes", tagged.tag));
                }
            }
        }
        if let Some(sbe) = &envelope.sbe {
            for template in &sbe.templates {
                if !templates.insert((sbe.schema, sbe.version, *template)) {
                    return Err(format!("SBE template {template} is in two envelopes"));
                }
            }
        }
        if let Some(stated) = &envelope.id_u32_be {
            for id in stated {
                if !ids.insert(*id) {
                    return Err(format!("message id {id} is in two envelopes"));
                }
            }
        }
        if let Some(stated) = &envelope.bodies {
            for body in stated {
                if !bodies.insert(body.as_str()) {
                    return Err(format!("body member {body:?} is in two envelopes"));
                }
            }
        }
    }
    if tags.len() > 1 {
        return Err("JSON envelopes name more than one member, so a message can be two".to_owned());
    }
    Ok(())
}

/// The place of the one envelope of `envelopes` a message is.
fn enveloped(envelopes: &[Placed], payload: &[u8]) -> Result<Place, String> {
    let scanned = Doc::scan(payload);
    let mut found: Option<Place> = None;
    for envelope in envelopes {
        if !is(envelope, &scanned, payload) {
            continue;
        }
        if found.is_some() {
            return Err("the message is more than one of its channel's envelopes".to_owned());
        }
        found = Some(envelope.place);
    }
    found.ok_or_else(|| "the message is none of its channel's envelopes".to_owned())
}

fn is(envelope: &Placed, scanned: &Result<Doc<'_>, Refusal>, payload: &[u8]) -> bool {
    if let Some(tagged) = &envelope.json {
        let Ok(doc) = scanned else {
            return false;
        };
        let mut value = doc.root();
        for name in tagged.tag.split('.') {
            let Some(member) = value.member(name) else {
                return false;
            };
            value = member;
        }
        return value
            .text()
            .is_some_and(|text| tagged.values.contains(text.as_ref()));
    }
    if let Some(sbe) = &envelope.sbe {
        // classified(wire_fact): an SBE message header is 8 bytes, blockLength, templateId, schemaId and version (kalshi_predictions_sbe_xml)
        let [b0, b1, b2, b3, b4, b5, b6, b7, ..] = payload else {
            return false;
        };
        let block = u16::from_le_bytes([*b0, *b1]);
        return sbe.schema == u16::from_le_bytes([*b4, *b5])
            && sbe.version == u16::from_le_bytes([*b6, *b7])
            && sbe.templates.contains(&u16::from_le_bytes([*b2, *b3]))
            // classified(wire_fact): the root block follows the 8-byte header (kalshi_predictions_sbe_xml)
            && payload.len() >= 8 + usize::from(block);
    }
    if let Some(ids) = &envelope.id_u32_be {
        let [b0, b1, b2, b3, ..] = payload else {
            return false;
        };
        return ids.contains(&u32::from_be_bytes([*b0, *b1, *b2, *b3]));
    }
    if let Some(bodies) = &envelope.bodies {
        let Ok(doc) = scanned else {
            return false;
        };
        let root = doc.root();
        return bodies.iter().any(|body| root.member(body).is_some());
    }
    false
}

fn named_by(named: &Named, payload: &[u8]) -> Result<Placement, String> {
    let doc = Doc::scan(payload).map_err(|refusal| format!("a recorder's record is no JSON text: {refusal}"))?;
    let root = doc.root();
    let text = |member: &str| {
        root.member(member)
            .and_then(|value| value.text())
            .map(|text| text.into_owned())
            .ok_or_else(|| format!("a recorder's record names no {member}"))
    };
    Ok(Placement::Of {
        origin: text(&named.origin)?,
        channel: text(&named.channel)?,
    })
}

// ---- The byte form of this module's state (`view::encoding`), which the fold's snapshot is
// made of.
view::encoded_choice!(Plane {
    0 => Custody,
    1 => Market,
    2 => Catalog,
});
view::encoded_record!(Place { custody, market, catalog });
view::encoded_record!(Planes { frames, envelopes, named });
view::encoded_record!(Placed { place, json, sbe, id_u32_be, bodies, restates_catalog });
view::encoded_record!(Tagged { tag, values });
view::encoded_record!(Templates { schema, version, templates });
view::encoded_record!(Named { origin, channel });

#[cfg(test)]
mod tests {
    use super::*;

    fn bound<'a>(grammars: &[&'a str]) -> BTreeSet<&'a str> {
        grammars.iter().copied().collect()
    }

    #[test]
    fn every_bound_channel_is_placed_once_and_nothing_else_is() {
        let stated = serde_json::json!({
            "frames": {"rest/balance": "custody", "rest/markets": "catalog"},
            "named": {"history/request": {"origin": "origin", "channel": "channel"}},
        });
        assert!(Planes::parse(&stated, &bound(&["rest/balance", "rest/markets", "history/request"])).is_ok());
        let unplaced = Planes::parse(&stated, &bound(&["rest/balance", "rest/markets", "history/request", "ws/v2"]));
        assert!(unplaced.is_err());
        let unbound = Planes::parse(&stated, &bound(&["rest/balance", "rest/markets"]));
        assert!(unbound.is_err());
        let twice = serde_json::json!({
            "frames": {"ws/v2": "market"},
            "envelopes": {"ws/v2": [{"place": "custody", "json": {"tag": "type", "values": ["fill"]}}]},
        });
        assert!(Planes::parse(&twice, &bound(&["ws/v2"])).is_err());
        let unknown = serde_json::json!({"frames": {"ws/v2": "fold"}});
        assert!(Planes::parse(&unknown, &bound(&["ws/v2"])).is_err());
        let several = serde_json::json!({"frames": {"rest/weather/{city}": ["market", "catalog"]}});
        let planes = Planes::parse(&several, &bound(&["rest/weather/{city}"])).expect("two planes");
        let place = planes.of_channel("rest/weather/{city}").expect("placed");
        assert!(place.has(Plane::Market) && place.has(Plane::Catalog) && !place.has(Plane::Custody));
        for stated in [serde_json::json!(["market"]), serde_json::json!(["market", "market"]), serde_json::json!([])] {
            let one = serde_json::json!({"frames": {"rest/weather/{city}": stated}});
            assert!(Planes::parse(&one, &bound(&["rest/weather/{city}"])).is_err(), "{one}");
        }
    }

    #[test]
    fn a_message_goes_where_its_one_envelope_goes() {
        let stated = serde_json::json!({
            "envelopes": {"ws/v2": [
                {"place": "market", "json": {"tag": "type", "values": ["orderbook_delta", "trade"]}},
                {"place": "custody", "json": {"tag": "type", "values": ["fill"]}},
                {"place": "market", "sbe": {"schema": 1, "version": 1, "templates": [1, 2]}},
                {"place": "custody", "sbe": {"schema": 1, "version": 1, "templates": [6]}},
            ]},
        });
        let planes = Planes::parse(&stated, &bound(&["ws/v2"])).expect("stated");
        let at = |payload: &[u8]| planes.place("ws/v2", payload).expect("placed");
        assert_eq!(
            at(br#"{"type":"fill","sid":2,"msg":{"trade_id":"t"}}"#),
            Ok(Placement::At(Place::one(Plane::Custody)))
        );
        assert_eq!(at(br#"{"type":"trade","msg":{}}"#), Ok(Placement::At(Place::one(Plane::Market))));
        // A nested member of the same name is not the envelope's.
        assert!(at(br#"{"kind":"x","msg":{"type":"fill"}}"#).is_err());
        assert!(at(br#"{"type":"settlement","msg":{}}"#).is_err());
        // An SBE header: blockLength 0, template 6, schema 1, version 1.
        assert_eq!(at(&[0, 0, 6, 0, 1, 0, 1, 0]), Ok(Placement::At(Place::one(Plane::Custody))));
        assert_eq!(at(&[0, 0, 2, 0, 1, 0, 1, 0]), Ok(Placement::At(Place::one(Plane::Market))));
        assert!(at(&[0, 0, 6, 0, 2, 0, 1, 0]).is_err());
        // A block the header states and the message does not hold is no message.
        assert!(at(&[4, 0, 6, 0, 1, 0, 1, 0]).is_err());
    }

    #[test]
    fn a_message_two_envelopes_could_hold_is_refused_where_it_is_declared() {
        let overlapping = serde_json::json!({
            "envelopes": {"ws/v2": [
                {"place": "market", "json": {"tag": "type", "values": ["trade"]}},
                {"place": "custody", "json": {"tag": "type", "values": ["trade"]}},
            ]},
        });
        assert!(Planes::parse(&overlapping, &bound(&["ws/v2"])).is_err());
        let two_tags = serde_json::json!({
            "envelopes": {"ws/v2": [
                {"place": "market", "json": {"tag": "type", "values": ["trade"]}},
                {"place": "custody", "json": {"tag": "channel", "values": ["user"]}},
            ]},
        });
        assert!(Planes::parse(&two_tags, &bound(&["ws/v2"])).is_err());
        let two_forms = serde_json::json!({
            "envelopes": {"tws/v228": [
                {"place": "market", "id_u32_be": [201], "sbe": {"schema": 1, "version": 1, "templates": [1]}},
            ]},
        });
        assert!(Planes::parse(&two_forms, &bound(&["tws/v228"])).is_err());
    }

    #[test]
    fn a_message_goes_where_the_member_holding_its_body_goes() {
        let stated = serde_json::json!({
            "envelopes": {"ws/private": [
                {"place": "custody", "bodies": ["orderSubscriptionUpdate", "positionSubscription"]},
                {"place": "market", "bodies": ["rfqEvent"]},
            ]},
        });
        let planes = Planes::parse(&stated, &bound(&["ws/private"])).expect("stated");
        let at = |payload: &[u8]| planes.place("ws/private", payload).expect("placed");
        assert_eq!(
            at(br#"{"requestId":"r","subscriptionType":"S","orderSubscriptionUpdate":{}}"#),
            Ok(Placement::At(Place::one(Plane::Custody)))
        );
        assert_eq!(at(br#"{"requestId":"r","rfqEvent":{}}"#), Ok(Placement::At(Place::one(Plane::Market))));
        // A message holding two envelopes' bodies is neither's.
        assert!(at(br#"{"rfqEvent":{},"positionSubscription":{}}"#).is_err());
        assert!(at(br#"{"requestId":"r","marketData":{}}"#).is_err());
        let overlapping = serde_json::json!({
            "envelopes": {"ws/private": [
                {"place": "custody", "bodies": ["rfqEvent"]},
                {"place": "market", "bodies": ["rfqEvent"]},
            ]},
        });
        assert!(Planes::parse(&overlapping, &bound(&["ws/private"])).is_err());
    }

    #[test]
    fn a_message_opening_with_its_id_goes_by_the_id() {
        let stated = serde_json::json!({
            "envelopes": {"tws/v228": [
                {"place": "market", "id_u32_be": [201, 202]},
                {"place": "custody", "id_u32_be": [203]},
            ]},
        });
        let planes = Planes::parse(&stated, &bound(&["tws/v228"])).expect("stated");
        let at = |payload: &[u8]| planes.place("tws/v228", payload).expect("placed");
        assert_eq!(at(&[0, 0, 0, 203, 8, 1]), Ok(Placement::At(Place::one(Plane::Custody))));
        assert_eq!(at(&[0, 0, 0, 201]), Ok(Placement::At(Place::one(Plane::Market))));
        assert!(at(&[0, 0, 0, 204]).is_err());
        assert!(at(&[0, 0, 203]).is_err());
    }

    #[test]
    fn a_recorders_record_goes_where_the_channel_it_names_goes() {
        let stated = serde_json::json!({
            "named": {"history/request": {"origin": "origin", "channel": "channel"}},
        });
        let planes = Planes::parse(&stated, &bound(&["history/request"])).expect("stated");
        assert_eq!(
            planes.place(
                "history/request",
                br#"{"schema":1,"origin":"kalshi","channel":"rest/fills","page":3}"#
            ),
            Some(Ok(Placement::Of { origin: "kalshi".into(), channel: "rest/fills".into() }))
        );
        assert!(planes
            .place("history/request", br#"{"schema":1,"origin":"kalshi"}"#)
            .is_some_and(|placed| placed.is_err()));
        assert!(planes.place("runtime/streams", b"{}").is_none());
    }
}
