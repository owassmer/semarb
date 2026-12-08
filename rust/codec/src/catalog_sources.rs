//! Authoritative external catalog and primary-source document grammars:
//! - ForecastEx public S3 (`forecastex-public-data.s3.amazonaws.com`)
//! - CME Group anonymous FTP (`ftp.cmegroup.com/fprf/csv/`)
//! - Primary issuer documentation / external agency HTTP GET fetches.

use std::collections::BTreeMap;

use crate::tree::{member, node_text, Node};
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
                // The key is cut at its separators. A segment `.` or `..` is one a server may
                // resolve away, so the request would not be for this key; a key that begins with
                // the separator is its own path.
                let segments: Vec<&str> = key.split('/').collect();
                if key.is_empty() || segments.iter().any(|s| *s == "." || *s == "..") {
                    return Err(Refusal::RequestBound {
                        parameter: "key",
                        detail: format!("invalid S3 object key `{key}`"),
                    });
                }
                let path = match segments.first() {
                    Some(&"") => key.clone(),
                    Some(_) | None => format!("/{key}"),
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

/// Parse one RFC 4180 CSV record (handling quoted fields and doubled quotes), given as a line
/// without its terminator (`str::lines` takes CRLF and LF off).
pub fn parse_csv_line(line: &str) -> Result<Vec<String>, Refusal> {
    let mut out = Vec::new();
    let mut current = String::new();
    let mut chars = line.chars().peekable();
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
        // The file name's grammar is `CME.EventContracts.<YYYYMMDD>.csv`, cut at its dots and
        // each token compared whole.
        let tokens: Vec<&str> = basename.split('.').collect();
        let date = match tokens.as_slice() {
            ["CME", "EventContracts", date, "csv"]
                if date.len() == 8 && date.bytes().all(|b| b.is_ascii_digit()) =>
            {
                *date
            }
            _ => continue,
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
pub fn csv_row_to_node(headers: &[String], values: &[String]) -> Result<Node, Refusal> {
    if headers.len() != values.len() {
        return Err(Refusal::BadFraming {
            part: "csv_row",
            detail: format!(
                "column count mismatch: header has {}, row has {}",
                headers.len(),
                values.len()
            ),
        });
    }
    let members = headers
        .iter()
        .zip(values.iter())
        .map(|(h, v)| member(h.as_bytes(), node_text(v.as_bytes())))
        .collect();
    Ok(Node::Object { members })
}

/// Project a complete UTF-8 RFC 4180 CSV document (`headers` + `rows` array) directly into [`Node`].
pub fn project_csv_node(bytes: &[u8]) -> Result<Node, Refusal> {
    let text = std::str::from_utf8(bytes).map_err(|_| Refusal::InvalidUtf8)?;
    let mut lines = text.lines().filter(|l| !l.trim().is_empty());
    let Some(header_line) = lines.next() else {
        return Err(Refusal::BadFraming {
            part: "csv",
            detail: "empty CSV document".to_owned(),
        });
    };
    let headers = parse_csv_line(header_line)?;
    let mut row_nodes = Vec::new();
    for line in lines {
        let vals = parse_csv_line(line)?;
        row_nodes.push(csv_row_to_node(&headers, &vals)?);
    }
    let header_items = headers.iter().map(|h| node_text(h.as_bytes())).collect();
    Ok(Node::Object {
        members: vec![
            member(
                b"headers",
                Node::Array {
                    items: header_items,
                },
            ),
            member(b"rows", Node::Array { items: row_nodes }),
        ],
    })
}

/// Project an RFC 959 FTP `NLST` directory listing directly into [`Node`].
pub fn project_ftp_nlst_node(bytes: &[u8]) -> Result<Node, Refusal> {
    let entries = parse_ftp_nlst_entries(bytes)?;
    Ok(Node::Object {
        members: vec![member(
            b"entries",
            Node::Array {
                items: entries.iter().map(|e| node_text(e.as_bytes())).collect(),
            },
        )],
    })
}

/// Project one ForecastEx daily CSV file (RFC 4180, with the RFC 3339 `expiration_date` and
/// `pair_time` of every row sliced into their calendar fields) into a whole [`Node`]. The
/// bucket's listing is another endpoint, read by [`crate::aws_s3`].
pub fn project_forecastex_node(bytes: &[u8]) -> Result<Node, Refusal> {
    use crate::tree::{slice_datetime_fields, DateTimeGrammar, SliceStep};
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
    let mut node = project_csv_node(bytes)?;
    slice_datetime_fields(&mut node, CSV_DT_PATHS)?;
    Ok(node)
}

/// Project one CME Group FTP transfer into a whole [`Node`], by the command that opened it: an
/// `NLST` is an RFC 959 directory listing, and a `RETR` is the file its argument names, read by
/// the file's type, which is the last token of its name cut at its dots (`csv`, RFC 4180). A
/// command or a file type this grammar has no reader of is refused.
pub fn project_cme_ftp_transfer_node(
    verb: &str,
    argument: &str,
    bytes: &[u8],
) -> Result<Node, Refusal> {
    match verb {
        "NLST" => project_ftp_nlst_node(bytes),
        "RETR" => {
            let name = match argument.rsplit_once('/') {
                Some((_, name)) => name,
                None => argument,
            };
            match name.rsplit_once('.') {
                Some((_, "csv")) => project_csv_node(bytes),
                Some(_) | None => Err(Refusal::UnknownVariant {
                    field: "cme_ftp_file_type",
                    value: argument.to_owned(),
                }),
            }
        }
        other => Err(Refusal::UnknownVariant {
            field: "ftp_transfer_command",
            value: other.to_owned(),
        }),
    }
}
