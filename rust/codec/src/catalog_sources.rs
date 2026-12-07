//! Authoritative external catalog and primary-source document grammars:
//! - ForecastEx public S3 (`forecastex-public-data.s3.amazonaws.com`)
//! - CME Group anonymous FTP (`ftp.cmegroup.com/fprf/csv/`)
//! - Primary issuer documentation / external agency HTTP GET fetches.

use std::collections::BTreeMap;

use crate::json::parse_object;
use crate::tree::{member, node_flag, node_refused, node_text, parse_json_node, Node};
use crate::{EncodedHttpRequest, PullReference, Refusal, SourceInstant, SubjectKey};

pub const GRAMMAR_FORECASTEX_S3: &str = "forecastex/public-s3";
pub const GRAMMAR_CME_FTP: &str = "cmegroup/fprf-ftp";

pub const FORECASTEX_S3_HOST: &str = "forecastex-public-data.s3.amazonaws.com";
pub const CME_FTP_HOST: &str = "ftp.cmegroup.com";

fn validate_yyyymmdd(date: &str) -> Result<(), Refusal> {
    if date.len() != 8 || !date.bytes().all(|b| b.is_ascii_digit()) {
        return Err(Refusal::RequestBound {
            parameter: "date_yyyymmdd",
            detail: format!("expected 8 ASCII digits YYYYMMDD, got `{date}`"),
        });
    }
    Ok(())
}

/// Typed read-only HTTP GET requests for ForecastEx public S3 artifacts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ForecastExRequest {
    DailyPrices {
        date_yyyymmdd: String,
    },
    DailySummary {
        date_yyyymmdd: String,
    },
    Pairs {
        date_yyyymmdd: String,
    },
    ProductFilingsIndex,
    ListPrefix {
        prefix: String,
        continuation_token: Option<String>,
    },
    RulebookPdf,
    ObjectPath {
        key: String,
    },
}

impl ForecastExRequest {
    pub fn to_http(&self) -> Result<EncodedHttpRequest, Refusal> {
        match self {
            ForecastExRequest::DailyPrices { date_yyyymmdd } => {
                validate_yyyymmdd(date_yyyymmdd)?;
                Ok(EncodedHttpRequest::get(
                    FORECASTEX_S3_HOST,
                    format!("/prices/daily_prices_{date_yyyymmdd}.csv"),
                    None,
                    false,
                ))
            }
            ForecastExRequest::DailySummary { date_yyyymmdd } => {
                validate_yyyymmdd(date_yyyymmdd)?;
                Ok(EncodedHttpRequest::get(
                    FORECASTEX_S3_HOST,
                    format!("/daily_summary/daily_summary_{date_yyyymmdd}.csv"),
                    None,
                    false,
                ))
            }
            ForecastExRequest::Pairs { date_yyyymmdd } => {
                validate_yyyymmdd(date_yyyymmdd)?;
                Ok(EncodedHttpRequest::get(
                    FORECASTEX_S3_HOST,
                    format!("/pairs/pairs_{date_yyyymmdd}.csv"),
                    None,
                    false,
                ))
            }
            ForecastExRequest::ProductFilingsIndex => Ok(EncodedHttpRequest::get(
                FORECASTEX_S3_HOST,
                "/",
                Some("list-type=2&prefix=product_filings/".to_owned()),
                false,
            )),
            ForecastExRequest::ListPrefix {
                prefix,
                continuation_token,
            } => {
                let mut pairs = vec![("list-type", "2".to_owned()), ("prefix", prefix.clone())];
                if let Some(tok) = continuation_token {
                    pairs.push(("continuation-token", tok.clone()));
                }
                Ok(EncodedHttpRequest::get(
                    FORECASTEX_S3_HOST,
                    "/",
                    crate::encode_query(&pairs),
                    false,
                ))
            }
            ForecastExRequest::RulebookPdf => Ok(EncodedHttpRequest::get(
                FORECASTEX_S3_HOST,
                "/regulatory/ForecastEx_LLC_Rulebook.pdf",
                None,
                false,
            )),
            ForecastExRequest::ObjectPath { key } => {
                if key.is_empty() || key.contains("..") {
                    return Err(Refusal::RequestBound {
                        parameter: "key",
                        detail: format!("invalid S3 object key `{key}`"),
                    });
                }
                let path = if key.starts_with('/') {
                    key.clone()
                } else {
                    format!("/{key}")
                };
                Ok(EncodedHttpRequest::get(
                    FORECASTEX_S3_HOST,
                    path,
                    None,
                    false,
                ))
            }
        }
    }
}

/// Typed read-only FTP requests for CME Group public product reference files.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CmeFtpRequest {
    ListCsvDirectory,
    EventContractsCsv { date_yyyymmdd: String },
    FuturesPrfZip,
    OptionsPrfZip,
}

impl CmeFtpRequest {
    /// Target path on `ftp.cmegroup.com`.
    pub fn remote_path(&self) -> Result<String, Refusal> {
        match self {
            CmeFtpRequest::ListCsvDirectory => Ok("/fprf/csv".to_owned()),
            CmeFtpRequest::EventContractsCsv { date_yyyymmdd } => {
                validate_yyyymmdd(date_yyyymmdd)?;
                Ok(format!("/fprf/csv/CME.EventContracts.{date_yyyymmdd}.csv"))
            }
            CmeFtpRequest::FuturesPrfZip => Ok("/fprf/csv/cmeg.fut.prf.csv.zip".to_owned()),
            CmeFtpRequest::OptionsPrfZip => Ok("/fprf/csv/cmeg.opt.prf.csv.zip".to_owned()),
        }
    }
}

/// ForecastEx `daily_prices_YYYYMMDD.csv` contract side (`YES` or `NO`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ForecastExSide {
    Yes,
    No,
}

impl ForecastExSide {
    fn parse(raw: &str) -> Result<Self, Refusal> {
        match raw {
            "YES" => Ok(ForecastExSide::Yes),
            "NO" => Ok(ForecastExSide::No),
            other => Err(Refusal::UnknownVariant {
                field: "subtype",
                value: other.to_owned(),
            }),
        }
    }
}

/// Wire projection of one ForecastEx S3 daily price/settlement catalog row.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForecastExDailyPriceRow {
    pub event_contract: String,
    pub subtype: ForecastExSide,
    pub date: String,
    pub expiration_date: SourceInstant,
    pub settlement_price: Option<String>,
    pub open_interest: Option<String>,
    pub subject_keys: Vec<SubjectKey>,
}

/// Wire projection of one ForecastEx S3 executed pair trade row.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForecastExPairRow {
    pub pair_id: String,
    pub event_contract: String,
    pub pair_time: SourceInstant,
    pub yes_price: String,
    pub no_price: String,
    pub quantity: String,
    pub subject_keys: Vec<SubjectKey>,
}

/// Wire projection of one CME Group `CME.EventContracts.YYYYMMDD.csv` row.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CmeEventContractRow {
    pub exchange: String,
    pub pf_code: String,
    pub gbx_id: String,
    pub period: String,
    pub call_put: String,
    pub last_delivery_date: Option<String>,
    pub subject_keys: Vec<SubjectKey>,
    pub pull_references: Vec<PullReference>,
}

fn decode_row_map(bytes: &[u8]) -> Result<BTreeMap<String, String>, Refusal> {
    let root = parse_object(bytes)?;
    let mut out = BTreeMap::new();
    for (key, val) in root.iter() {
        match val {
            crate::json::JsonValue::String(s) => {
                out.insert(key.to_owned(), s.clone());
            }
            crate::json::JsonValue::Null => {}
            crate::json::JsonValue::Bool(_)
            | crate::json::JsonValue::Number(_)
            | crate::json::JsonValue::Array(_)
            | crate::json::JsonValue::Object(_) => {
                return Err(Refusal::BadFieldType {
                    field: "catalog_row",
                    expected: "string or null",
                });
            }
        }
    }
    Ok(out)
}

/// Parse one RFC 4180 CSV line (handling quoted fields and doubled quotes) without regexes.
pub fn parse_csv_line(line: &str) -> Result<Vec<String>, Refusal> {
    let stripped = match line.strip_suffix('\r') {
        Some(s) => s,
        None => line,
    };
    let mut out = Vec::new();
    let mut current = String::new();
    let mut chars = stripped.chars().peekable();
    let mut in_quotes = false;
    while let Some(ch) = chars.next() {
        if in_quotes {
            if ch == '"' {
                if chars.peek() == Some(&'"') {
                    let _ = chars.next();
                    current.push('"');
                } else {
                    in_quotes = false;
                }
            } else {
                current.push(ch);
            }
        } else if ch == ',' {
            out.push(std::mem::take(&mut current));
        } else if ch == '"' && current.is_empty() {
            in_quotes = true;
        } else {
            current.push(ch);
        }
    }
    if in_quotes {
        return Err(Refusal::BadFraming {
            part: "csv_line",
            detail: "unterminated quoted CSV field".to_owned(),
        });
    }
    out.push(current);
    Ok(out)
}

/// Map a CSV data line against its parsed header columns.
pub fn csv_row_map(headers: &[String], line: &str) -> Result<BTreeMap<String, String>, Refusal> {
    let values = parse_csv_line(line)?;
    if values.len() != headers.len() {
        return Err(Refusal::BadFraming {
            part: "csv_row",
            detail: format!(
                "column count mismatch: header has {}, row has {}",
                headers.len(),
                values.len()
            ),
        });
    }
    let mut map = BTreeMap::new();
    for (k, v) in headers.iter().zip(values) {
        map.insert(k.clone(), v);
    }
    Ok(map)
}

fn map_req<'a>(map: &'a BTreeMap<String, String>, field: &'static str) -> Result<&'a str, Refusal> {
    match map.get(field) {
        Some(v) if !v.is_empty() => Ok(v.as_str()),
        Some(_) | None => Err(Refusal::MissingField { field }),
    }
}

pub fn project_forecastex_daily_price(
    map: &BTreeMap<String, String>,
) -> Result<ForecastExDailyPriceRow, Refusal> {
    let event_contract = map_req(map, "event_contract")?.to_owned();
    let subtype = ForecastExSide::parse(map_req(map, "subtype")?)?;
    let date = map_req(map, "date")?.to_owned();
    let expiration_date = SourceInstant::Rfc3339(map_req(map, "expiration_date")?.to_owned());
    let settlement_price = map
        .get("settlement_price")
        .filter(|s| !s.is_empty())
        .cloned();
    let open_interest = map.get("open_interest").filter(|s| !s.is_empty()).cloned();
    let subject_keys = vec![SubjectKey::new(
        "forecastex.event_contract",
        event_contract.clone(),
    )];
    Ok(ForecastExDailyPriceRow {
        event_contract,
        subtype,
        date,
        expiration_date,
        settlement_price,
        open_interest,
        subject_keys,
    })
}

pub fn decode_forecastex_daily_price_json(
    bytes: &[u8],
) -> Result<ForecastExDailyPriceRow, Refusal> {
    let map = decode_row_map(bytes)?;
    project_forecastex_daily_price(&map)
}

pub fn project_forecastex_pair(
    map: &BTreeMap<String, String>,
) -> Result<ForecastExPairRow, Refusal> {
    let pair_id = map_req(map, "pair_id")?.to_owned();
    let event_contract = map_req(map, "event_contract")?.to_owned();
    let pair_time = SourceInstant::Rfc3339(map_req(map, "pair_time")?.to_owned());
    let yes_price = map_req(map, "yes_price")?.to_owned();
    let no_price = map_req(map, "no_price")?.to_owned();
    let quantity = map_req(map, "quantity")?.to_owned();
    let subject_keys = vec![
        SubjectKey::new("forecastex.pair_id", pair_id.clone()),
        SubjectKey::new("forecastex.event_contract", event_contract.clone()),
    ];
    Ok(ForecastExPairRow {
        pair_id,
        event_contract,
        pair_time,
        yes_price,
        no_price,
        quantity,
        subject_keys,
    })
}

pub fn decode_forecastex_pair_json(bytes: &[u8]) -> Result<ForecastExPairRow, Refusal> {
    let map = decode_row_map(bytes)?;
    project_forecastex_pair(&map)
}

pub fn project_cme_event_contract(
    map: &BTreeMap<String, String>,
) -> Result<CmeEventContractRow, Refusal> {
    let exchange = map_req(map, "Exch")?.to_owned();
    let pf_code = map_req(map, "PFCode")?.to_owned();
    let gbx_id = map_req(map, "GBX_ID")?.to_owned();
    let period = map_req(map, "Period")?.to_owned();
    let call_put = map_req(map, "CallPut")?.to_owned();
    let last_delivery_date = map.get("LDT").filter(|s| !s.is_empty()).cloned();

    let subject_keys = vec![SubjectKey::new("cme.gbx_id", gbx_id.clone())];
    let mut pull_references = vec![PullReference::new(
        "product_family",
        "cme.pf_code",
        format!("{exchange}:{pf_code}"),
    )];
    if let Some(und) = map.get("UndCode") {
        if !und.is_empty() {
            pull_references.push(PullReference::new(
                "underlying_code",
                "cme.und_code",
                und.clone(),
            ));
        }
    }
    Ok(CmeEventContractRow {
        exchange,
        pf_code,
        gbx_id,
        period,
        call_put,
        last_delivery_date,
        subject_keys,
        pull_references,
    })
}

pub fn decode_cme_event_contract_json(bytes: &[u8]) -> Result<CmeEventContractRow, Refusal> {
    let map = decode_row_map(bytes)?;
    project_cme_event_contract(&map)
}

/// Decode XML character entities inside an S3 `<Key>` element without regex.
fn decode_xml_entities(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut rest = raw;
    while let Some(amp) = rest.find('&') {
        out.push_str(&rest[..amp]);
        let after = &rest[amp..];
        if let Some(stripped) = after.strip_prefix("&amp;") {
            out.push('&');
            rest = stripped;
        } else if let Some(stripped) = after.strip_prefix("&lt;") {
            out.push('<');
            rest = stripped;
        } else if let Some(stripped) = after.strip_prefix("&gt;") {
            out.push('>');
            rest = stripped;
        } else if let Some(stripped) = after.strip_prefix("&quot;") {
            out.push('"');
            rest = stripped;
        } else if let Some(stripped) = after.strip_prefix("&apos;") {
            out.push('\'');
            rest = stripped;
        } else {
            out.push('&');
            rest = &after[1..];
        }
    }
    out.push_str(rest);
    out
}

/// Parsed S3 `ListBucketResult` XML response (keys + optional pagination `NextContinuationToken`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct S3ListBucketResult {
    pub keys: Vec<String>,
    pub is_truncated: bool,
    pub next_continuation_token: Option<String>,
}

/// Extract `<Key>`, `<IsTruncated>`, and `<NextContinuationToken>` from an S3 XML listing
/// response without regex.
pub fn parse_s3_list_bucket_xml(bytes: &[u8]) -> Result<S3ListBucketResult, Refusal> {
    let text = std::str::from_utf8(bytes).map_err(|_| Refusal::InvalidUtf8)?;
    if !text.contains("<ListBucketResult") {
        return Err(Refusal::BadFraming {
            part: "s3_xml",
            detail: "missing <ListBucketResult root element".to_owned(),
        });
    }
    let mut keys = Vec::new();
    let mut cursor = text;
    while let Some(open) = cursor.find("<Key>") {
        let after_open = &cursor[open + 5..];
        let close = after_open
            .find("</Key>")
            .ok_or_else(|| Refusal::BadFraming {
                part: "s3_xml_key",
                detail: "unterminated <Key> element".to_owned(),
            })?;
        let key = decode_xml_entities(&after_open[..close]);
        if !key.is_empty() {
            keys.push(key);
        }
        cursor = &after_open[close + 6..];
    }

    let is_truncated = match text.find("<IsTruncated>") {
        Some(open) => {
            let after = &text[open + 13..];
            match after.find("</IsTruncated>") {
                Some(close) => after[..close].trim().eq_ignore_ascii_case("true"),
                None => false,
            }
        }
        None => false,
    };

    let next_continuation_token = match text.find("<NextContinuationToken>") {
        Some(open) => {
            let after = &text[open + 23..];
            let close =
                after
                    .find("</NextContinuationToken>")
                    .ok_or_else(|| Refusal::BadFraming {
                        part: "s3_xml_token",
                        detail: "unterminated <NextContinuationToken> element".to_owned(),
                    })?;
            let tok = decode_xml_entities(after[..close].trim());
            if tok.is_empty() {
                None
            } else {
                Some(tok)
            }
        }
        None => None,
    };

    Ok(S3ListBucketResult {
        keys,
        is_truncated,
        next_continuation_token,
    })
}

/// Parse an FTP `NLST` directory listing into clean non-empty entry names (zero regex).
pub fn parse_ftp_nlst_entries(bytes: &[u8]) -> Result<Vec<String>, Refusal> {
    let text = std::str::from_utf8(bytes).map_err(|_| Refusal::InvalidUtf8)?;
    let mut entries = Vec::new();
    for line in text.lines() {
        let trimmed = line.trim();
        if !trimmed.is_empty() {
            entries.push(trimmed.to_owned());
        }
    }
    Ok(entries)
}

/// Select the latest `CME.EventContracts.YYYYMMDD.csv` file from an FTP `NLST` directory listing.
pub fn select_latest_cme_event_contracts(entries: &[String]) -> Option<String> {
    let mut best: Option<(&str, &str)> = None;
    for entry in entries {
        let basename = match entry.rsplit_once('/') {
            Some((_, tail)) => tail,
            None => entry.as_str(),
        };
        let rest = match basename.strip_prefix("CME.EventContracts.") {
            Some(r) => r,
            None => continue,
        };
        let date = match rest.strip_suffix(".csv") {
            Some(d) if d.len() == 8 && d.bytes().all(|b| b.is_ascii_digit()) => d,
            Some(_) | None => continue,
        };
        match best {
            None => best = Some((date, entry.as_str())),
            Some((best_date, _)) if date > best_date => best = Some((date, entry.as_str())),
            Some(_) => {}
        }
    }
    best.map(|(_, entry)| entry.to_owned())
}

/// Project one parsed CSV row `(headers, values)` directly into [`Node`].
pub fn csv_row_to_node(headers: &[String], values: &[String]) -> Node {
    if headers.len() != values.len() {
        let r = format!(
            "csv_column_mismatch:headers_{}_values_{}",
            headers.len(),
            values.len()
        );
        return node_refused(r.as_bytes());
    }
    let members = headers
        .iter()
        .zip(values.iter())
        .map(|(h, v)| member(h.as_bytes(), node_text(v.as_bytes())))
        .collect();
    Node::Object { members }
}

/// Project a complete UTF-8 RFC 4180 CSV document (`headers` + `rows` array) directly into [`Node`].
pub fn project_csv_node(bytes: &[u8]) -> Node {
    let text = match std::str::from_utf8(bytes) {
        Ok(t) => t,
        Err(_) => return node_refused(b"csv_invalid_utf8"),
    };
    let mut lines = text.lines().filter(|l| !l.trim().is_empty());
    let Some(header_line) = lines.next() else {
        return node_refused(b"csv_empty");
    };
    let headers = match parse_csv_line(header_line) {
        Ok(h) => h,
        Err(e) => return node_refused(e.to_string().as_bytes()),
    };
    let mut row_nodes = Vec::new();
    for line in lines {
        match parse_csv_line(line) {
            Ok(vals) if vals.len() == headers.len() => {
                row_nodes.push(csv_row_to_node(&headers, &vals));
            }
            Ok(vals) => {
                let r = format!(
                    "csv_column_mismatch:headers_{}_values_{}",
                    headers.len(),
                    vals.len()
                );
                return node_refused(r.as_bytes());
            }
            Err(e) => return node_refused(e.to_string().as_bytes()),
        }
    }
    let header_items = headers.iter().map(|h| node_text(h.as_bytes())).collect();
    Node::Object {
        members: vec![
            member(
                b"headers",
                Node::Array {
                    items: header_items,
                },
            ),
            member(b"rows", Node::Array { items: row_nodes }),
        ],
    }
}

/// Project an S3 `ListObjectsV2` XML response directly into [`Node`].
pub fn project_s3_list_xml_node(bytes: &[u8]) -> Node {
    let list = match parse_s3_list_bucket_xml(bytes) {
        Ok(l) => l,
        Err(e) => return node_refused(e.to_string().as_bytes()),
    };
    let mut members = vec![member(b"isTruncated", node_flag(list.is_truncated))];
    if let Some(ref tok) = list.next_continuation_token {
        members.push(member(b"nextContinuationToken", node_text(tok.as_bytes())));
    }
    members.push(member(
        b"keys",
        Node::Array {
            items: list.keys.iter().map(|k| node_text(k.as_bytes())).collect(),
        },
    ));
    Node::Object { members }
}

/// Project an RFC 959 FTP `NLST` directory listing directly into [`Node`].
pub fn project_ftp_nlst_node(bytes: &[u8]) -> Node {
    let entries = match parse_ftp_nlst_entries(bytes) {
        Ok(e) => e,
        Err(e) => return node_refused(e.to_string().as_bytes()),
    };
    Node::Object {
        members: vec![member(
            b"entries",
            Node::Array {
                items: entries.iter().map(|e| node_text(e.as_bytes())).collect(),
            },
        )],
    }
}

/// Project a JSON-encoded catalog row directly into [`Node`], slicing ForecastEx RFC 3339
/// timestamps (`expiration_date`, `pair_time`) into verbatim calendar field tokens (§3.3).
pub fn project_json_node(bytes: &[u8]) -> Node {
    use crate::tree::{slice_datetime_fields, DateTimeGrammar, SliceStep};
    const DT_PATHS: &[(&[SliceStep], DateTimeGrammar)] = &[
        (
            &[SliceStep::Key(b"expiration_date")],
            DateTimeGrammar::Rfc3339,
        ),
        (&[SliceStep::Key(b"pair_time")], DateTimeGrammar::Rfc3339),
    ];
    let mut node = parse_json_node(bytes);
    slice_datetime_fields(&mut node, DT_PATHS);
    node
}

/// Project one ForecastEx public S3 wire payload (S3 `ListObjectsV2` XML, RFC 4180 CSV with
/// RFC 3339 `expiration_date`/`pair_time` slicing on every row, or a JSON-encoded catalog row)
/// directly into [`Node`].
pub fn project_forecastex_node(bytes: &[u8]) -> Node {
    use crate::tree::{slice_datetime_fields, DateTimeGrammar, SliceStep};
    let Some(first) = bytes.iter().copied().find(|b| !b.is_ascii_whitespace()) else {
        return node_refused(b"forecastex_empty_payload");
    };
    if first == b'<' {
        return project_s3_list_xml_node(bytes);
    }
    if first == b'{' || first == b'[' {
        return project_json_node(bytes);
    }
    const CSV_DT_PATHS: &[(&[SliceStep], DateTimeGrammar)] = &[
        (
            &[
                SliceStep::Key(b"rows"),
                SliceStep::EachElement,
                SliceStep::Key(b"expiration_date"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[
                SliceStep::Key(b"rows"),
                SliceStep::EachElement,
                SliceStep::Key(b"pair_time"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
    ];
    let mut node = project_csv_node(bytes);
    slice_datetime_fields(&mut node, CSV_DT_PATHS);
    node
}

/// Project one CME Group FTP wire payload (JSON catalog row, RFC 4180 CSV, or RFC 959 `NLST`
/// directory listing) directly into [`Node`].
pub fn project_cme_ftp_node(bytes: &[u8]) -> Node {
    let Some(first) = bytes.iter().copied().find(|b| !b.is_ascii_whitespace()) else {
        return node_refused(b"cme_ftp_empty_payload");
    };
    if first == b'{' || first == b'[' {
        return parse_json_node(bytes);
    }
    let text = match std::str::from_utf8(bytes) {
        Ok(t) => t,
        Err(_) => return node_refused(b"cme_ftp_invalid_utf8"),
    };
    let Some(first_line) = text.lines().find(|l| !l.trim().is_empty()) else {
        return node_refused(b"cme_ftp_empty_payload");
    };
    if first_line.contains(',') {
        project_csv_node(bytes)
    } else {
        project_ftp_nlst_node(bytes)
    }
}
