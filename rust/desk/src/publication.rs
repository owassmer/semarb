//! Information boundary for the public tape and the keeper-only inspection.
//! This classifies the publisher's envelope, not settlement or trade eligibility.
//! Never infer visibility from the credentials on a socket or embedded strings.
use serde::de::{IgnoredAny, MapAccess, Visitor};
use serde::{Deserialize, Deserializer};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::LazyLock;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Origin {
    catalog: BTreeSet<String>,
    #[serde(default)]
    channels: BTreeMap<String, Channel>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Channel {
    json: Option<Json>,
    sbe: Option<Sbe>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Sbe {
    schema: u16,
    version: u16,
    templates: BTreeSet<u16>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Json {
    tag: Option<String>,
    #[serde(default)]
    values: BTreeSet<String>,
    bodies: BTreeSet<String>,
    metadata: BTreeSet<String>,
    #[serde(default)]
    empty: BTreeSet<String>,
}

// Only visit the outer object. Require exactly one public body; preserve original
// payload bytes and never materialize order books or coerce their numeric fields.
impl<'de> Visitor<'de> for &Json {
    type Value = bool;

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a broadcast envelope")
    }

    fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> Result<bool, M::Error> {
        let mut seen = BTreeSet::new();
        let mut tagged = self.tag.is_none();
        let mut body = false;
        while let Some(key) = map.next_key::<String>()? {
            if self.tag.as_ref() == Some(&key) {
                tagged = self.values.contains(&map.next_value::<String>()?);
            } else if self.bodies.contains(&key) {
                if body || map.next_value::<Option<IgnoredAny>>()?.is_none() {
                    return Ok(false);
                }
                body = true;
            } else if self.metadata.contains(&key) {
                map.next_value::<IgnoredAny>()?;
            } else if !self.empty.contains(&key) || !map.next_value::<String>()?.is_empty() {
                return Ok(false);
            }
            if !seen.insert(key) {
                return Ok(false);
            }
        }
        Ok(tagged && body)
    }
}

static PUBLIC: LazyLock<BTreeMap<String, Origin>> = LazyLock::new(|| {
    serde_json::from_str(include_str!("../../../rows/public_frames.json"))
        .expect("invalid public frame declarations")
});

pub(super) fn broadcast(origin: &str, channel: &str, kind: u16, payload: &[u8]) -> bool {
    let Some(source) = PUBLIC.get(origin) else {
        return false;
    };
    let Some(stream) = source.channels.get(channel) else {
        return source.catalog.contains(channel);
    };
    match kind {
        1 => stream.json.as_ref().is_some_and(|rule| {
            let mut decoder = serde_json::Deserializer::from_slice(payload);
            matches!(decoder.deserialize_map(rule), Ok(true)) && decoder.end().is_ok()
        }),
        2 if payload.len() >= 8 => stream.sbe.as_ref().is_some_and(|rule| {
            let field = |offset: usize| u16::from_le_bytes([payload[offset], payload[offset + 1]]);
            rule.schema == field(4)
                && rule.version == field(6)
                && rule.templates.contains(&field(2))
                && payload.len() >= 8 + usize::from(field(0))
        }),
        _ => false,
    }
}
