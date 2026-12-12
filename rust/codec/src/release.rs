//! Versioned text table projections. Wire schemas are data; recognizing a
//! column does not say which legal provision consumes it or in which vintage.
use exact::{
    instant::{Precision, UtcInstant},
    name::{Clock, Scoped},
    num::{Mag, PosMag},
    schema::{ByteSpan, Passage, SourceVersion},
};
use serde_json::Value;
mod columns;
use std::{collections::BTreeMap, sync::OnceLock};
use view::{
    release::{Observation, Series},
    Event, Stamp,
};

fn unique<'a>(mut hits: impl Iterator<Item = &'a str>, name: &str) -> Result<&'a str, String> {
    let v = hits
        .next()
        .ok_or_else(|| format!("missing release {name}"))?;
    if hits.next().is_some() {
        return Err(format!("competing release {name}"));
    }
    Ok(v)
}
struct Layer<'a> {
    stamp: &'a str,
    body: &'a str,
    wire: &'a str,
    base: Option<usize>,
}
impl Layer<'_> {
    fn address(&self, at: usize, length: usize) -> Result<(usize, usize), String> {
        let Some(base) = self.base else {
            return Ok((at, at + length));
        };
        let width = |x: &str| {
            serde_json::to_string(x)
                .map(|s| s.len() - 2)
                .map_err(|e| e.to_string())
        };
        let start = base + width(&self.body[..at])?;
        let stop = start + width(&self.body[at..at + length])?;
        if self.wire.get(start..stop) != self.body.get(at..at + length) {
            return Err("encoded non-verbatim release field".into());
        }
        Ok((start, stop))
    }
}
fn projection(
    spec: &Value,
    layer: Layer<'_>,
    version: &SourceVersion,
    seq: u64,
    stamp: Stamp,
) -> Result<Observation, String> {
    let raw = layer.body;
    let part = layer.stamp;
    let field = |key: &str| {
        spec[key]
            .as_str()
            .ok_or_else(|| format!("missing schema {key}"))
    };
    if part.len() != 12 || !part.bytes().all(|b| b.is_ascii_digit()) {
        return Err("invalid release stamp".into());
    }
    let utc = format!(
        "{}-{}-{}T{}:{}:00Z",
        &part[..4],
        &part[4..6],
        &part[6..8],
        &part[8..10],
        &part[10..]
    );
    let instant =
        crate::num::parse_rfc3339(field("party")?, &utc).ok_or("invalid publication date")?;
    let published_at = UtcInstant::on(
        Clock::of(Scoped::of(b"clock", field("party")?.as_bytes())),
        instant.ticks_ns().clone(),
        Precision::of(PosMag::from_u64(60_000_000_000).expect("minute")),
    );
    let lines = || raw.lines().map(str::trim).filter(|l| !l.is_empty());
    let header = field("header")?;
    let product = field("product")?;
    let party = field("party")?;
    let title = field("title")?;
    let section = field("section")?;
    let stamp_row = unique(
        lines().filter(|l| {
            l.split_whitespace()
                .take(header.split_whitespace().count())
                .eq(header.split_whitespace())
        }),
        "publication header",
    )?;
    if stamp_row
        .split_whitespace()
        .nth(header.split_whitespace().count())
        != Some(&part[6..])
    {
        return Err("publication header and address disagree".into());
    }
    let title_row = unique(
        lines().filter(|l| l.get(..title.len()) == Some(title)),
        "subject row",
    )?;
    let name = field("subject")?;
    let (day, tail) = title_row[title.len()..]
        .split_once(field("end")?)
        .ok_or("period not delimited")?;
    if !tail.trim().is_empty() {
        return Err("unconsumed title".into());
    }
    let day = day.trim();
    let table = unique(lines().filter(|l| *l == section), "table")?;
    let record = lines()
        .skip_while(|l| *l != section)
        .nth(1)
        .ok_or("missing observation row")?;
    let basis = record
        .split_whitespace()
        .next()
        .ok_or("missing observation basis")?;
    if !spec["rows"]
        .as_array()
        .ok_or("no row coordinates")?
        .iter()
        .any(|r| r == basis)
    {
        return Err("unknown reporting basis".into());
    }
    let column = usize::try_from(spec["column"].as_u64().ok_or("no value column")?)
        .map_err(|e| e.to_string())?;
    let literal = record
        .split_whitespace()
        .nth(column)
        .ok_or("missing value")?;
    let slice = |line: &str, body: &str| -> Result<Passage, String> {
        let local = if line == body {
            0
        } else {
            line.split_once(body)
                .ok_or("missing release coordinate")?
                .0
                .len()
        };
        let index = line
            .as_ptr()
            .addr()
            .checked_sub(raw.as_ptr().addr())
            .ok_or("external release coordinate")?
            + local;
        if body.is_empty() || raw.get(index..index + body.len()) != Some(body) {
            return Err("invalid release span".into());
        }
        let (start, stop) = layer.address(index, body.len())?;
        let span = ByteSpan::of(
            Mag::from_u64(u64::try_from(start).map_err(|_| "span overflow")?),
            Mag::from_u64(u64::try_from(stop).map_err(|_| "span overflow")?),
        )
        .ok_or("invalid span")?;
        Ok(Passage {
            version: version.clone(),
            span,
        })
    };
    let mut fields = BTreeMap::new();
    for (k, v) in [
        ("publication", slice(stamp_row, stamp_row)?),
        (
            "product",
            slice(
                unique(lines().filter(|l| *l == product), "series")?,
                product,
            )?,
        ),
        (
            "party",
            slice(unique(lines().filter(|l| *l == party), "publisher")?, party)?,
        ),
        ("subject", slice(title_row, name)?),
        ("period", slice(day, day)?),
        ("quantity", slice(table, field("quantity")?)?),
        ("unit", slice(table, field("unit")?)?),
        ("basis", slice(record, basis)?),
    ] {
        fields.insert(k.into(), v);
    }
    let series = Series {
        party: party.into(),
        quantity: field("quantity")?.into(),
        subject: name.into(),
        period: day.into(),
        unit: field("unit")?.into(),
    };
    Ok(Observation {
        seq,
        stamp,
        series,
        fields,
        value: slice(literal, literal)?,
        aliases: vec![],
        literal: literal.into(),
        official: None,
        status: None,
        numeric: exact::decimal::read(literal.as_bytes(), exact::decimal::Exponents::None),
        published_at: Some(published_at),
        valid_at: None,
        revision_seq: None,
        supersedes: None,
        scale: None,
    })
}
/// Only public SourceServed bodies verified in this fold can be decoded.
pub fn decode(event: &Event, seq: u64, stamp: Stamp) -> Result<Vec<Observation>, String> {
    let Event::SourceServed {
        source,
        digest,
        body: Some(bytes),
        supersedes,
        published_at,
        ..
    } = event
    else {
        return Ok(vec![]);
    };
    if source.id().registry() != b"url" {
        return Ok(vec![]);
    }
    let Ok(url) = std::str::from_utf8(source.id().code()) else {
        return Ok(vec![]);
    };
    static SCHEMAS: OnceLock<Vec<Value>> = OnceLock::new();
    let schemas = SCHEMAS
        .get_or_init(|| serde_json::from_str(include_str!("release.json")).expect("table schemas"));
    let mut out = columns::decode(
        url,
        bytes,
        &SourceVersion {
            source: source.clone(),
            digest: digest.clone(),
        },
        seq,
        stamp,
    )?;
    for row in &mut out {
        row.supersedes = supersedes.clone();
        row.published_at = published_at.clone();
    }
    for schema in schemas {
        let prefix = schema["prefix"].as_str().ok_or("no archive")?;
        let suffix = schema["suffix"].as_str().ok_or("no product")?;
        let Some((base, token)) = url.rsplit_once('/') else {
            continue;
        };
        let root = &url[..base.len() + 1];
        let direct = (schema["json_prefix"].as_str() == Some(root))
            .then_some(token)
            .filter(|id| {
                id.len() == 36
                    && id.bytes().enumerate().all(|(i, c)| {
                        if matches!(i, 8 | 13 | 18 | 23) {
                            c == b'-'
                        } else {
                            c.is_ascii_hexdigit()
                        }
                    })
            });
        let archive = token
            .get(..12)
            .filter(|_| root == prefix && token.get(12..) == Some(suffix));
        if direct.is_none() && archive.is_none() {
            continue;
        }
        if &view::source::sha256_digest(bytes) != digest {
            return Err("release digest mismatch".into());
        }
        let version = SourceVersion {
            source: source.clone(),
            digest: digest.clone(),
        };
        let wire = std::str::from_utf8(bytes).map_err(|e| e.to_string())?;
        let mut item = if let Some(id) = direct {
            let v: Value = serde_json::from_str(wire).map_err(|e| e.to_string())?;
            if v["id"] != id || v["@id"] != url {
                return Err("issuer identity differs from document address".into());
            }
            let body = v["productText"].as_str().ok_or("no product text")?;
            if !body.lines().any(|l| schema["product"] == l.trim()) {
                continue;
            }
            if v["productCode"] != schema["productCode"]
                || v["issuingOffice"] != schema["issuingOffice"]
                || v["wmoCollectiveId"] != schema["wmoCollectiveId"]
            {
                return Err("conflicting release header".into());
            }
            let encoded = serde_json::to_string(body).map_err(|e| e.to_string())?;
            let mut fields = wire.split("\"productText\"");
            let before = fields.next().ok_or("invalid document")?;
            let field = fields.next().ok_or("missing text")?;
            let (gap, value) = field.split_once(':').ok_or("unbound product text")?;
            let value = value.trim_start();
            if fields.next().is_some()
                || !gap.trim().is_empty()
                || value.get(..encoded.len()) != Some(encoded.as_str())
                || before.trim_end().is_empty()
            {
                return Err("ambiguous or noncanonical product text".into());
            }
            let offset = value.as_ptr().addr() - wire.as_ptr().addr();
            let ts = v["issuanceTime"].as_str().ok_or("no publication time")?;
            if !(ts.get(19..) == Some("+00:00") || ts.get(19..) == Some("Z"))
                || crate::num::parse_rfc3339("release", ts).is_none()
            {
                return Err("invalid publication UTC".into());
            }
            let date: String = ts.chars().filter(char::is_ascii_digit).take(12).collect();
            projection(
                schema,
                Layer {
                    stamp: &date,
                    body,
                    wire,
                    base: Some(offset + 1),
                },
                &version,
                seq,
                stamp,
            )?
        } else {
            let address = archive.ok_or("invalid publication locator")?;
            projection(
                schema,
                Layer {
                    stamp: address,
                    body: wire,
                    wire,
                    base: None,
                },
                &version,
                seq,
                stamp,
            )?
        };
        if published_at
            .as_ref()
            .zip(item.published_at.as_ref())
            .is_some_and(|(a, b)| a.strictly_before(b) || b.strictly_before(a))
        {
            return Err("conflicting publication instants".into());
        }
        item.supersedes = supersedes.clone();
        out.push(item);
    }
    Ok(out)
}
