//! A collection of observations described by JSON pointers. Parse the value
//! tree, then bind paths to original byte ranges rather than locating a
//! value by searching for its spelling (many cells will be identical).
use exact::{
    num::Mag,
    schema::{ByteSpan, Passage, SourceVersion},
};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
    sync::OnceLock,
};
use view::{
    release::{Observation, Series},
    Stamp,
};

#[derive(Default)]
struct Addresses {
    at: usize,
    spans: BTreeMap<String, Range<usize>>,
}
impl Addresses {
    fn token(&mut self, bytes: &[u8]) -> Result<u8, String> {
        while bytes.get(self.at).is_some_and(u8::is_ascii_whitespace) {
            self.at += 1;
        }
        bytes
            .get(self.at)
            .copied()
            .ok_or_else(|| "truncated JSON".into())
    }
    fn consume(&mut self, bytes: &[u8], token: u8) -> Result<(), String> {
        if self.token(bytes)? != token {
            return Err("JSON address mismatch".into());
        }
        self.at += 1;
        Ok(())
    }
    fn scalar(&mut self, bytes: &[u8]) -> Result<Value, String> {
        let mut r = serde_json::Deserializer::from_slice(&bytes[self.at..]).into_iter::<Value>();
        let v = r
            .next()
            .ok_or("missing JSON token")?
            .map_err(|e| e.to_string())?;
        self.at += r.byte_offset();
        Ok(v)
    }
    fn index(&mut self, bytes: &[u8], value: &Value, path: &str) -> Result<(), String> {
        self.token(bytes)?;
        let start = self.at;
        match value {
            Value::Object(o) => {
                self.consume(bytes, b'{')?;
                for i in 0..o.len() {
                    if i > 0 {
                        self.consume(bytes, b',')?;
                    }
                    let key = self.scalar(bytes)?;
                    let k = key.as_str().ok_or("invalid field")?;
                    self.consume(bytes, b':')?;
                    self.index(
                        bytes,
                        o.get(k).ok_or("unknown field")?,
                        &format!("{path}/{}", k.replace('~', "~0").replace('/', "~1")),
                    )?;
                }
                self.consume(bytes, b'}')?;
            }
            Value::Array(xs) => {
                self.consume(bytes, b'[')?;
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        self.consume(bytes, b',')?;
                    }
                    self.index(bytes, x, &format!("{path}/{i}"))?;
                }
                self.consume(bytes, b']')?;
            }
            Value::Bool(_) | Value::Number(_) | Value::String(_) | Value::Null => {
                if self.scalar(bytes)? != *value {
                    return Err("different scalar".into());
                }
            }
        }
        if self.spans.insert(path.to_owned(), start..self.at).is_some() {
            return Err("repeated JSON field".into());
        }
        Ok(())
    }
}
/// Decode the field through the same path index as numeric observations.
/// Each scalar's source run belongs to its own field even when a document
/// repeats the same text elsewhere. Never locate a value by spelling.
pub(super) fn text_offsets(raw: &[u8], doc: &Value, path: &str) -> Result<Vec<usize>, String> {
    let mut addresses = Addresses::default();
    addresses.index(raw, doc, "")?;
    let span = addresses
        .spans
        .get(path)
        .ok_or("missing publication text")?;
    let text = doc
        .pointer(path)
        .and_then(Value::as_str)
        .ok_or("non-string publication text")?;
    let mut at = span.start + 1;
    let mut offsets = vec![at];
    for c in text.chars() {
        let start = at;
        if raw.get(at) == Some(&b'\\') {
            at += if raw.get(at + 1) == Some(&b'u') {
                if c.len_utf16() == 2 {
                    12
                } else {
                    6
                }
            } else {
                2
            };
        } else {
            at += c.len_utf8();
        }
        offsets.extend(std::iter::repeat_n(start, c.len_utf8() - 1));
        offsets.push(at);
    }
    if at + 1 != span.end {
        return Err("incorrect string extent".into());
    }
    Ok(offsets)
}
fn string<'a>(spec: &'a Value, k: &str) -> Result<&'a str, String> {
    spec[k]
        .as_str()
        .ok_or_else(|| format!("missing release column {k}"))
}
pub(super) fn decode(
    url: &str,
    raw: &[u8],
    version: &SourceVersion,
    seq: u64,
    stamp: Stamp,
) -> Result<Vec<Observation>, String> {
    static SPECS: OnceLock<Vec<Value>> = OnceLock::new();
    let mut out = Vec::new();
    let Some((root, query)) = url.split_once('?') else {
        return Ok(out);
    };
    for s in SPECS
        .get_or_init(|| serde_json::from_str(include_str!("columns.json")).expect("column schemas"))
    {
        if root != string(s, "endpoint")? {
            continue;
        }
        if view::source::sha256_digest(raw) != version.digest {
            return Err("release digest mismatch".into());
        }
        let doc: Value = serde_json::from_slice(raw).map_err(|e| e.to_string())?;
        let mut loc = Addresses::default();
        loc.index(raw, &doc, "")?;
        let at = |path: &str| -> Result<Passage, String> {
            let span = loc
                .spans
                .get(path)
                .ok_or_else(|| format!("missing cell {path}"))?;
            let pos = |n| {
                u64::try_from(n)
                    .map(Mag::from_u64)
                    .map_err(|_| "release span overflow")
            };
            Ok(Passage {
                version: version.clone(),
                span: ByteSpan::of(pos(span.start)?, pos(span.end)?)
                    .ok_or("invalid release span")?,
            })
        };
        let top = |name: &str| {
            doc.pointer(string(s, name)?)
                .ok_or_else(|| format!("missing publication field {name}"))
        };
        let period = top("period")?.as_str().ok_or("undated release")?;
        if query != format!("{}={}", string(s, "query")?, period)
            || crate::num::parse_rfc3339("civil", &format!("{period}T00:00:00Z")).is_none()
        {
            return Err("report date and locator disagree".into());
        }
        let rows = top("rows")?.as_array().ok_or("missing population")?;
        if top("count")?.as_u64()
            != Some(u64::try_from(rows.len()).map_err(|_| "population overflow")?)
        {
            return Err("incomplete report population".into());
        }
        let mut seen = BTreeSet::new();
        for (i, row) in rows.iter().enumerate() {
            let base = format!("{}/{i}", string(s, "rows")?);
            let path = |p: &str| format!("{base}{p}");
            let field = |k: &str| {
                row.pointer(string(s, k)?)
                    .ok_or_else(|| format!("missing row field {k}"))
            };
            let subject = field("subject")?
                .as_str()
                .filter(|v| !v.is_empty())
                .ok_or("unnamed subject")?;
            let alias = field("identity")?
                .as_str()
                .filter(|s| !s.is_empty())
                .ok_or("missing subject identity")?;
            if !seen.insert(subject) || (alias != subject && !seen.insert(alias)) {
                return Err("duplicate release subject or alias".into());
            }
            let status = field("status")?
                .as_str()
                .ok_or("missing publication status")?;
            let missing = field("row_data")?.is_null();
            if missing != (status == string(s, "absent")?) {
                return Err("conflicting publication status".into());
            }
            let mut fields = BTreeMap::from([("period".into(), at(string(s, "period")?)?)]);
            for k in ["subject", "identity", "status"] {
                fields.insert(k.into(), at(&path(string(s, k)?))?);
            }
            for (name, role) in s["attributes"]
                .as_object()
                .ok_or("missing observation schema")?
            {
                let pointer = role.as_str().ok_or("invalid attribute path")?;
                if row.pointer(pointer).is_some() {
                    fields.insert(name.clone(), at(&path(pointer))?);
                }
            }
            let official = if missing {
                None
            } else {
                if field("row_period")? != period || field("column_station")? != subject {
                    return Err("row identity differs from table".into());
                }
                for k in ["row_period", "column_station"] {
                    fields.insert(k.into(), at(&path(string(s, k)?))?);
                }
                if let Some(code) = s["official_status"].as_str() {
                    Some(status == code)
                } else {
                    for k in ["publication", "official"] {
                        fields.insert(k.into(), at(&path(string(s, k)?))?);
                    }
                    Some(
                        field("official")?
                            .as_bool()
                            .ok_or("invalid publication qualification")?,
                    )
                }
            };
            for (quantity, spec) in s["fields"].as_object().ok_or("no measurement columns")? {
                let unit = spec[0].as_str().ok_or("undeclared unit")?;
                let pointer = spec[1].as_str().ok_or("undeclared column")?;
                let p = if missing && row.pointer(pointer).is_none() {
                    string(s, "row_data")?
                } else {
                    pointer
                };
                let cell = row
                    .pointer(p)
                    .ok_or_else(|| format!("missing column {p}"))?;
                let value = at(&path(p))?;
                let literal = match cell {
                    Value::String(x) => x.clone(),
                    Value::Number(_) | Value::Null => {
                        std::str::from_utf8(&raw[loc.spans[&path(p)].clone()])
                            .map_err(|e| e.to_string())?
                            .into()
                    }
                    Value::Array(_) | Value::Object(_) | Value::Bool(_) => {
                        return Err("not a measurement".into())
                    }
                };
                let numeric =
                    exact::decimal::read(literal.as_bytes(), exact::decimal::Exponents::None);
                let series = Series {
                    party: string(s, "party")?.into(),
                    subject: subject.into(),
                    period: period.into(),
                    quantity: quantity.clone(),
                    unit: unit.into(),
                };
                let aliases = if alias == subject {
                    vec![]
                } else {
                    vec![Series {
                        subject: alias.into(),
                        ..series.clone()
                    }]
                };
                out.push(Observation {
                    series,
                    aliases,
                    fields: fields.clone(),
                    value,
                    literal,
                    numeric,
                    scale: None,
                    published_at: None,
                    valid_at: None,
                    revision_seq: None,
                    supersedes: None,
                    seq,
                    stamp,
                    official,
                    status: Some(status.into()),
                });
            }
        }
    }
    Ok(out)
}
