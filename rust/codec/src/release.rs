//! Versioned text table projections. Wire schemas are data; recognizing a
//! column does not say which legal provision consumes it or in which vintage.
use exact::{
    instant::{Precision, UtcInstant},
    name::{Clock, Scoped},
    num::PosMag,
    schema::{Passage, SourceVersion},
};
use serde_json::Value;
mod columns;
use std::{collections::BTreeMap, sync::OnceLock};
use view::{
    release::{Bulletin, Observation, Series},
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
fn projection(spec: &Value, bulletin: &Bulletin, stamp: Stamp) -> Result<Observation, String> {
    let raw = &bulletin.text;
    let field = |key: &str| {
        spec[key]
            .as_str()
            .ok_or_else(|| format!("missing schema {key}"))
    };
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
    if stamp_row.split_whitespace().nth(2)
        != Some(bulletin.issue_label.get(6..).ok_or("invalid date")?)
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
        bulletin.cite(index..index + body.len())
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
        seq: bulletin.seq,
        stamp,
        series,
        fields,
        value: slice(literal, literal)?,
        aliases: vec![],
        literal: literal.into(),
        official: None,
        status: None,
        numeric: exact::decimal::read(literal.as_bytes(), exact::decimal::Exponents::None),
        published_at: Some(bulletin.issued.clone()),
        valid_at: None,
        revision_seq: None,
        supersedes: None,
        scale: None,
    })
}
/// A decoded publication and its wire fields share one byte index. The
/// bulletin travels only on its receipt; the versioned source retains bytes.
#[derive(Default)]
pub struct Publication {
    pub observations: Vec<Observation>,
    pub bulletin: Option<Bulletin>,
}
pub fn decode(event: &Event, seq: u64, stamp: Stamp) -> Result<Vec<Observation>, String> {
    Ok(publication(event, seq, stamp)?.observations)
}
pub fn publication(event: &Event, seq: u64, stamp: Stamp) -> Result<Publication, String> {
    let Event::SourceServed {
        source,
        digest,
        body: Some(bytes),
        supersedes,
        published_at,
        ..
    } = event
    else {
        return Ok(Publication::default());
    };
    if source.id().registry() != b"url" {
        return Ok(Publication::default());
    }
    let url = std::str::from_utf8(source.id().code()).map_err(|e| e.to_string())?;
    let version = SourceVersion {
        source: source.clone(),
        digest: digest.clone(),
    };
    let mut observations = columns::decode(url, bytes, &version, seq, stamp)?;
    for row in &mut observations {
        row.supersedes = supersedes.clone();
        row.published_at = published_at.clone();
    }
    static SCHEMAS: OnceLock<Vec<Value>> = OnceLock::new();
    let schemas = SCHEMAS
        .get_or_init(|| serde_json::from_str(include_str!("release.json")).expect("table schemas"));
    let mut bulletin = None;
    for spec in schemas {
        if bulletin.is_none() {
            bulletin = envelope(spec, url, &version, bytes, seq)?;
        }
        let Some(b) = &bulletin else { continue };
        if spec["product"] != b.product {
            continue;
        }
        if spec["issuingOffice"] != b.office || spec["wmoCollectiveId"] != b.heading {
            return Err("conflicting release header".into());
        }
        let mut item = projection(spec, b, stamp)?;
        if published_at
            .as_ref()
            .is_some_and(|a| a.strictly_before(&b.issued) || b.issued.strictly_before(a))
        {
            return Err("conflicting publication instants".into());
        }
        item.supersedes = supersedes.clone();
        observations.push(item);
    }
    Ok(Publication {
        observations,
        bulletin,
    })
}

fn envelope(
    spec: &Value,
    url: &str,
    v: &SourceVersion,
    bytes: &[u8],
    seq: u64,
) -> Result<Option<Bulletin>, String> {
    let Some((base, token)) = url.rsplit_once('/') else {
        return Ok(None);
    };
    let root = &url[..base.len() + 1];
    let direct = spec["json_prefix"].as_str() == Some(root)
        && token.len() == 36
        && token.bytes().enumerate().all(|(i, c)| {
            if matches!(i, 8 | 13 | 18 | 23) {
                c == b'-'
            } else {
                c.is_ascii_hexdigit()
            }
        });
    if !direct && spec["prefix"].as_str() != Some(root) {
        return Ok(None);
    }
    if view::source::sha256_digest(bytes) != v.digest {
        return Err("publication digest mismatch".into());
    }
    let wire = std::str::from_utf8(bytes).map_err(|e| e.to_string())?;
    let (text, boundaries, issue, heading, office, product) = if direct {
        let doc: Value = serde_json::from_str(wire).map_err(|e| e.to_string())?;
        let field = |k: &str| {
            doc[k]
                .as_str()
                .ok_or_else(|| format!("missing publication {k}"))
        };
        if field("id")? != token || field("@id")? != url {
            return Err("issuer identity differs from document address".into());
        }
        let body = field("productText")?;
        let stamp = field("issuanceTime")?;
        if !matches!(stamp.get(19..), Some("+00:00" | "Z"))
            || crate::num::parse_rfc3339("release", stamp).is_none()
        {
            return Err("invalid publication UTC".into());
        }
        let label = stamp
            .chars()
            .filter(char::is_ascii_digit)
            .take(12)
            .collect::<String>();
        (
            body.to_owned(),
            columns::text_offsets(bytes, &doc, "/productText")?,
            label,
            field("wmoCollectiveId")?.to_owned(),
            field("issuingOffice")?.to_owned(),
            field("productCode")?.to_owned(),
        )
    } else {
        let mut fields = token.split('-');
        let (Some(label), Some(office), Some(heading), Some(product)) =
            (fields.next(), fields.next(), fields.next(), fields.next())
        else {
            return Err("invalid archived bulletin address".into());
        };
        (
            wire.to_owned(),
            (0..=wire.len()).collect(),
            label.into(),
            heading.into(),
            office.into(),
            product.into(),
        )
    };
    if issue.len() != 12 || !issue.bytes().all(|b| b.is_ascii_digit()) {
        return Err("invalid release stamp".into());
    }
    let utc = format!(
        "{}-{}-{}T{}:{}:00Z",
        &issue[..4],
        &issue[4..6],
        &issue[6..8],
        &issue[8..10],
        &issue[10..]
    );
    let instant = crate::num::parse_rfc3339(&office, &utc).ok_or("invalid publication date")?;
    let issued = UtcInstant::on(
        Clock::of(Scoped::of(b"clock", office.as_bytes())),
        instant.ticks_ns().clone(),
        Precision::of(PosMag::from_u64(60_000_000_000).expect("minute")),
    );
    let mut body = text.lines().map(str::trim).filter(|s| !s.is_empty());
    let Some(header) = body.find(|line| line.split_whitespace().next() == Some(&heading)) else {
        return Err("publication heading absent".into());
    };
    let pil = body.next().ok_or("no product identifier")?;
    if header.split_whitespace().nth(1) != Some(&office)
        || (direct && pil.get(..product.len()) != Some(&product))
        || (!direct && pil != product)
    {
        return Err("publication and archive disagree".into());
    }
    let product = pil.to_owned();
    Ok(Some(Bulletin {
        version: v.clone(),
        seq,
        text,
        boundaries,
        office,
        heading,
        issued,
        issue_label: issue,
        product,
    }))
}
