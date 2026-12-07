//! Authoritative external catalog and primary-source document grammars:
//! - ForecastEx public S3 (`forecastex-public-data.s3.amazonaws.com`)
//! - CME Group anonymous FTP (`ftp.cmegroup.com/fprf/csv/`)
//! - Primary issuer documentation / external agency HTTP GET fetches.

use std::collections::BTreeMap;

use crate::json::parse_object;
use crate::{HttpGetRequest, PullReference, Refusal, SourceInstant, SubjectKey};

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
    DailyPrices { date_yyyymmdd: String },
    DailySummary { date_yyyymmdd: String },
    Pairs { date_yyyymmdd: String },
    ProductFilingsIndex,
    RulebookPdf,
    ObjectPath { key: String },
}

impl ForecastExRequest {
    pub fn to_http_get(&self) -> Result<HttpGetRequest, Refusal> {
        match self {
            ForecastExRequest::DailyPrices { date_yyyymmdd } => {
                validate_yyyymmdd(date_yyyymmdd)?;
                Ok(HttpGetRequest {
                    host: FORECASTEX_S3_HOST,
                    path: format!("/prices/daily_prices_{date_yyyymmdd}.csv"),
                    query: None,
                    auth_required: false,
                })
            }
            ForecastExRequest::DailySummary { date_yyyymmdd } => {
                validate_yyyymmdd(date_yyyymmdd)?;
                Ok(HttpGetRequest {
                    host: FORECASTEX_S3_HOST,
                    path: format!("/daily_summary/daily_summary_{date_yyyymmdd}.csv"),
                    query: None,
                    auth_required: false,
                })
            }
            ForecastExRequest::Pairs { date_yyyymmdd } => {
                validate_yyyymmdd(date_yyyymmdd)?;
                Ok(HttpGetRequest {
                    host: FORECASTEX_S3_HOST,
                    path: format!("/pairs/pairs_{date_yyyymmdd}.csv"),
                    query: None,
                    auth_required: false,
                })
            }
            ForecastExRequest::ProductFilingsIndex => Ok(HttpGetRequest {
                host: FORECASTEX_S3_HOST,
                path: "/".to_owned(),
                query: Some("list-type=2&prefix=product_filings/".to_owned()),
                auth_required: false,
            }),
            ForecastExRequest::RulebookPdf => Ok(HttpGetRequest {
                host: FORECASTEX_S3_HOST,
                path: "/regulatory/ForecastEx_LLC_Rulebook.pdf".to_owned(),
                query: None,
                auth_required: false,
            }),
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
                Ok(HttpGetRequest {
                    host: FORECASTEX_S3_HOST,
                    path,
                    query: None,
                    auth_required: false,
                })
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
