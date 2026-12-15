//! Broker-published contract identities. A complex quote may combine exchanges;
//! only its constituent declarations, never its prices, reach native listings.
use crate::{
    ibkr::contract_agreement,
    num::{parse_q_value, unix_secs_instant},
    DecodeError,
};
use exact::{
    name::{Agreement, Quantity, Scoped, Source},
    num::Q,
    schema::{Param, ParamValue},
};
use serde_json::Value;
use std::collections::BTreeSet;
use view::{Event, RetainedSourceDocument};

const ORIGIN: &str = "ibkr-public";
pub const ROOT: &str = "/tws.proxy/public/forecasttrader/prediction/";
pub const CATALOG: &str = "rest/prediction/catalog";

pub fn is_index(path: &str) -> bool {
    path == format!("{ROOT}contract/marketing")
        || path.split_once("?prefix=").is_some_and(|(base, query)| {
            base == format!("{ROOT}product/search")
                && !query.is_empty()
                && query.split_once('&').is_none()
        })
}

fn product(row: &Value, field: &str, links: &mut BTreeSet<i32>) -> Result<(), String> {
    let venue = row["exchange"].as_str().ok_or("missing product exchange")?;
    if venue == "FORECASTX" {
        let raw = row[field]
            .as_i64()
            .filter(|i| *i > 0)
            .ok_or("invalid product conid")?;
        let id = i32::try_from(raw).map_err(|e| e.to_string())?;
        links.insert(id);
    }
    Ok(())
}
pub struct Index {
    pub products: BTreeSet<i32>,
    pub names: BTreeSet<String>,
}

pub fn index(body: &[u8]) -> Result<Index, String> {
    let j: Value = serde_json::from_slice(body).map_err(|e| e.to_string())?;
    let mut found = BTreeSet::new();
    let mut names = BTreeSet::new();
    match (j.get("complex_products"), j.get("contracts")) {
        (Some(Value::Array(groups)), None) => {
            for g in groups {
                let rows = g["products"].as_array().ok_or("no component products")?;
                for row in rows {
                    product(row, "conid", &mut found)?;
                }
                names.insert(g["name"].as_str().ok_or("missing product name")?.to_owned());
            }
        }
        (None, Some(Value::Array(contracts))) => {
            for c in contracts {
                product(c, "product_conid", &mut found)?;
                names.insert(
                    c["product_name"]
                        .as_str()
                        .ok_or("missing marketed name")?
                        .to_owned(),
                );
            }
        }
        _ => return Err("unknown or ambiguous public index layout".into()),
    }
    if names.iter().any(|name| name.trim().is_empty()) {
        return Err("empty product label".into());
    }
    Ok(Index {
        products: found,
        names,
    })
}
const CONTRACT_SOURCE: &[u8] = b"ibkr public contract list";

/// One side of one broker-published constituent. This is a discovery
/// identity, not a TWS subscription or an attestation of trading permission.
/// Different source documents can cite the same native key: keep each
/// occurrence for provenance and coalesce only the actual detail requests.
pub struct NativeContract {
    pub conid: i32,
    /// Publisher's exchange label, not a routing instruction.
    pub exchange: String,
    pub broker_exchange: Option<String>,
    pub paired_conid: i32,
    pub side: &'static str,
    pub product_conid: i32,
    pub underlying_conid: i32,
    pub expiry: String,
    pub last_trade_time: i64,
    pub measured_period: Option<String>,
    pub question: String,
    pub strike_label: String,
    pub event: Agreement,
}

struct Component<'a> {
    exchange: &'a str,
    product: i32,
    underlying: i32,
    expiry: &'a str,
    measured: Option<&'a str>,
    last: i64,
    question: &'a str,
    strike: &'a str,
    yes: i32,
    no: i32,
    key: Vec<u8>,
}

fn component<'a>(row: &'a Value, c: &'a Value) -> Result<Component<'a>, &'static str> {
    let exchange = c["exchange"]
        .as_str()
        .filter(|s| !s.is_empty())
        .ok_or("missing exchange")?;
    let id = |field: &'static str| {
        let n = c[field].as_i64().filter(|n| *n > 0).ok_or(field)?;
        i32::try_from(n).map_err(|_| field)
    };
    let product = id("product_conid")?;
    let underlying = id("underlying_conid")?;
    let last = c["last_trade_time"]
        .as_i64()
        .filter(|v| *v > 0)
        .ok_or("invalid last trade time")?;
    let question = c["question"]
        .as_str()
        .filter(|q| !q.trim().is_empty())
        .ok_or("missing question")?;
    let expiry = row["expiration"]
        .as_str()
        .filter(|s| !s.is_empty())
        .ok_or("missing expiry")?;
    let measured = match &row["measured_period"] {
        Value::Null => None,
        Value::String(value) => Some(value.as_str()).filter(|s| !s.is_empty()),
        Value::Bool(_) | Value::Number(_) | Value::Array(_) | Value::Object(_) => {
            return Err("invalid measured period");
        }
    };
    let strike = c["strike_label"]
        .as_str()
        .ok_or("missing native strike label")?;
    let key = serde_json::to_vec(&(
        exchange,
        product,
        underlying,
        expiry,
        measured,
        last,
        &row["condition_conid"],
        &row["settlement_conid"],
    ))
    .map_err(|_| "calendar identity")?;
    Ok(Component {
        exchange,
        product,
        underlying,
        expiry,
        measured,
        last,
        question,
        strike,
        yes: id("conid_yes")?,
        no: id("conid_no")?,
        key,
    })
}

pub struct PublishedContract<'a> {
    pub contract: NativeContract,
    pub revision: &'a view::SourceRevision,
    pub lineage: &'a view::SourceLineage,
}

pub struct ContractPage {
    pub contracts: std::vec::IntoIter<NativeContract>,
    pub declaration: exact::schema::SourceVersion,
    pub receipt: exact::schema::SourceVersion,
}

struct Document<'a> {
    venue: &'a str,
    raw: &'a str,
    product: i32,
    page: Value,
    declaration: RetainedSourceDocument,
    receipt: RetainedSourceDocument,
}

fn document<'a>(
    channel: &'a str,
    account: &str,
    payload: &[u8],
) -> Result<Document<'a>, DecodeError> {
    let error = |why: &str| DecodeError::new(ORIGIN, channel, why);
    let tokens = channel.split(':').collect::<Vec<_>>();
    let [ROUTE, venue @ "FORECASTX", raw] = tokens.as_slice() else {
        return Err(error("expected public ForecastEx product route"));
    };
    let product = raw
        .parse::<i32>()
        .map_err(|_| error("invalid product id"))?;
    if product <= 0 || product.to_string() != *raw || !account.is_empty() {
        return Err(error("invalid public identity"));
    }
    let mut page: Value =
        serde_json::from_slice(payload).map_err(|_| error("invalid contract-list JSON"))?;
    // Only these fields on the merged quote row are transient. Never strip
    // names recursively: an issuer condition can itself refer to a price.
    for row in page["complex_contracts"]
        .as_array_mut()
        .ok_or_else(|| error("missing complex_contracts"))?
    {
        let fields = row
            .as_object_mut()
            .ok_or_else(|| error("invalid quote row"))?;
        for name in ["ask_yes", "ask_no", "bid_yes", "bid_no", "open_interest"] {
            fields.remove(name);
        }
    }
    let declaration = serde_json::to_vec(&page).map_err(|_| error("contract projection"))?;
    let url=format!("https://www.interactivebrokers.com/tws.proxy/public/forecasttrader/prediction/contract/list?conid={product}&exchange=FORECASTX");
    let source = Source::of(Scoped::of(CONTRACT_SOURCE, url.as_bytes()));
    // Co-received at the same original sequence. Only the structural
    // document is cited by contracts. Raw quote revisions are independent
    // immutable receipts, not an unordered amendment of that document.
    let mut receipt_key = url.into_bytes();
    receipt_key.extend_from_slice(view::source::sha256_digest(payload).bytes());
    let receipt = Source::of(Scoped::of(b"ibkr public contract receipt", &receipt_key));
    Ok(Document {
        venue,
        raw,
        product,
        page,
        declaration: RetainedSourceDocument::from_bytes(source, declaration),
        receipt: RetainedSourceDocument::from_bytes(receipt, payload.to_vec()),
    })
}

fn constituents(page: &Value) -> Result<Vec<NativeContract>, &'static str> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for row in page["complex_contracts"]
        .as_array()
        .ok_or("missing complex_contracts")?
    {
        for c in row["contracts"].as_array().ok_or("missing contracts")? {
            let item = component(row, c)?;
            for (conid, paired_conid, side) in
                [(item.yes, item.no, "YES"), (item.no, item.yes, "NO")]
            {
                if !seen.insert((item.exchange, conid)) {
                    return Err("duplicate native conid");
                }
                out.push(NativeContract {
                    conid,
                    paired_conid,
                    side,
                    exchange: item.exchange.to_owned(),
                    broker_exchange: None,
                    product_conid: item.product,
                    underlying_conid: item.underlying,
                    expiry: item.expiry.to_owned(),
                    last_trade_time: item.last,
                    measured_period: item.measured.map(str::to_owned),
                    question: item.question.to_owned(),
                    strike_label: item.strike.to_owned(),
                    event: Agreement::of(Scoped::of(b"ibkr event", &item.key)),
                });
            }
        }
    }
    Ok(out)
}

/// Acquisition only: the publisher names exchanges, not TWS routing codes.
pub fn contract_page(
    channel: &str,
    account: &str,
    payload: &[u8],
) -> Result<ContractPage, DecodeError> {
    let doc = document(channel, account, payload)?;
    let contracts = constituents(&doc.page).map_err(|e| DecodeError::new(ORIGIN, channel, e))?;
    if contracts
        .iter()
        .any(|c| c.exchange == doc.venue && c.product_conid != doc.product)
        || (!contracts.is_empty() && !contracts.iter().any(|c| c.exchange == doc.venue))
    {
        return Err(DecodeError::new(ORIGIN, channel, "wrong native product"));
    }
    Ok(ContractPage {
        contracts: contracts.into_iter(),
        declaration: doc.declaration.version().clone(),
        receipt: doc.receipt.version().clone(),
    })
}

// The native conid, never a symbol or a publisher label, binds a TWS detail.
// Competing reported routes leave routing unbound; discovery still proceeds.
fn routes(view: &view::View) -> std::collections::BTreeMap<i32, Option<String>> {
    use exact::num::{Mag, Sign};
    let mut routes = std::collections::BTreeMap::new();
    let tws = Source::of(Scoped::of(b"ibkr", b"tws"));
    for listing in view
        .resolved_listings()
        .filter(|l| l.constituting_source == tws)
    {
        let field = |name: &[u8]| {
            listing
                .params
                .iter()
                .find(|p| p.quantity.id().registry() == b"term" && p.quantity.id().code() == name)
                .map(|p| &p.value)
        };
        let (
            Some(ParamValue::Scalar {
                value:
                    Q::Of {
                        sign: Sign::Pos,
                        size,
                    },
            }),
            Some(ParamValue::Quantity { quantity }),
        ) = (field(b"con_id"), field(b"exchange"))
        else {
            continue;
        };
        let (Mag::Small { value: id }, Mag::Small { value: 1 }) =
            (size.numer().as_mag(), size.denom().as_mag())
        else {
            continue;
        };
        let (Ok(id), Ok(exchange)) = (
            i32::try_from(*id),
            std::str::from_utf8(quantity.id().code()),
        ) else {
            continue;
        };
        routes
            .entry(id)
            .and_modify(|old: &mut Option<String>| {
                if old.as_deref() != Some(exchange) {
                    *old = None;
                }
            })
            .or_insert_with(|| Some(exchange.to_owned()));
    }
    routes
}

fn current(
    lineage: &view::SourceLineage,
) -> Result<(&view::SourceRevision, Vec<NativeContract>), String> {
    if lineage.has_conflict() || lineage.unavailable.is_some() {
        return Err("no unique current declaration".into());
    }
    let revision = lineage.active().ok_or("missing active revision")?;
    let doc = revision.body.as_ref().ok_or("missing contract list body")?;
    if doc.version() != &revision.version {
        return Err("misbound contract list".into());
    }
    // IBKR's contract list is made from the frame's own bytes, so the view holds it whole.
    let page: Value = serde_json::from_slice(&doc.bytes(None)?).map_err(|e| e.to_string())?;
    Ok((revision, constituents(&page)?))
}

/// All sides of all active documents, including restricted, expired, unquoted
/// and foreign constituents. One error per conflicted document, without
/// hiding any other product or inventing temporal priority.
pub fn published_contracts(
    view: &view::View,
) -> impl Iterator<Item = Result<PublishedContract<'_>, String>> {
    let routes = routes(view);
    view.source_lineages()
        .iter()
        .filter(|((registry, _), _)| registry == CONTRACT_SOURCE)
        .flat_map(move |((_, locator), lineage)| {
            let mut batch = Vec::new();
            match current(lineage) {
                Err(e) => batch.push(Err(format!("{}: {e}", String::from_utf8_lossy(locator)))),
                Ok((revision, contracts)) => {
                    for mut contract in contracts {
                        contract.broker_exchange = routes.get(&contract.conid).cloned().flatten();
                        batch.push(Ok(PublishedContract {
                            contract,
                            revision,
                            lineage,
                        }));
                    }
                }
            }
            batch
        })
}

pub const ROUTE: &str = "rest/prediction/contract/list";

fn param(key: &str, value: ParamValue) -> Param {
    Param {
        quantity: Quantity::of(Scoped::of(b"term", key.as_bytes())),
        value,
    }
}
fn label(key: &str, value: &str) -> Param {
    param(
        key,
        ParamValue::Quantity {
            quantity: Quantity::of(Scoped::of(key.as_bytes(), value.as_bytes())),
        },
    )
}
fn integer(key: &str, v: i32) -> Param {
    param(
        key,
        ParamValue::Scalar {
            value: Q::from_u64(u64::from(v.unsigned_abs())),
        },
    )
}

/// The messages an IBKR public channel carries, bound by declaration (`"ibkr-public.<name>"`,
/// [`crate::Codecs`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Reader {
    /// A discovery index page; the declared channel grammar binds its URL.
    CatalogIndex,
    /// One product's public contract list.
    ContractList,
}

impl Reader {
    pub fn named(name: &str) -> Option<Self> {
        Some(match name {
            "catalog_index" => Self::CatalogIndex,
            "contract_list" => Self::ContractList,
            _ => return None,
        })
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::CatalogIndex => "catalog_index",
            Self::ContractList => "contract_list",
        }
    }
}

/// Decode one public ForecastTrader payload as the message its declaration names.
pub(crate) fn read(
    reader: Reader,
    parameter: Option<&str>,
    channel: &str,
    account: &str,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    let error = |why: &str| DecodeError::new(ORIGIN, channel, why);
    if reader == Reader::CatalogIndex {
        let url = parameter.ok_or_else(|| error("no index URL bound"))?;
        let Some(("https", locator)) = url.split_once("://") else {
            return Err(error("invalid index URL"));
        };
        let Some((host, path)) = locator.split_once('/') else {
            return Err(error("missing index path"));
        };
        if !account.is_empty() || host.is_empty() || !is_index(&format!("/{path}")) {
            return Err(error("invalid index identity"));
        }
        // The original URL, bytes, status, sequence and clocks stay together
        // on the permanent Frame. Only traversal consumes these links; an
        // index hit is not a listing, a quote or an issuer amendment.
        index(payload).map_err(|why| error(&why))?;
        return Ok(Vec::new());
    }
    let Document {
        venue,
        raw,
        product,
        mut page,
        declaration,
        receipt,
    } = document(channel, account, payload)?;
    let membership = page["complex_contracts"].take();
    let rows = membership.as_array().expect("validated rows");
    let mut events = vec![declaration.into_event(), receipt.into_event()];
    let series = Agreement::of(Scoped::of(b"ibkr FORECASTX product", raw.as_bytes()));
    events.push(Event::AgreementTerms {
        agreement: series.clone(),
        params: vec![integer("product_conid", product), label("exchange", venue)],
    });
    let mut ids = BTreeSet::new();
    let mut groups = BTreeSet::new();
    for row in rows {
        let mut terms = row.clone();
        let constituents = terms["contracts"].take();
        let contracts = constituents.as_array().ok_or_else(|| error("missing contracts"))?;
        for c in contracts {
            let exchange = c["exchange"]
                .as_str()
                .ok_or_else(|| error("missing exchange"))?;
            if exchange != "FORECASTX" {
                continue;
            }
            let Component {
                product: native_product,
                underlying,
                expiry,
                measured,
                last,
                question,
                strike,
                yes,
                no,
                key,
                ..
            } = component(row, c).map_err(error)?;
            if native_product != product {
                return Err(error("wrong native product"));
            }
            let measured = measured.ok_or_else(|| error("missing measured period"))?;
            let group = Agreement::of(Scoped::of(b"ibkr event", &key));
            if groups.insert(key) {
                events.push(Event::AgreementTerms {
                    agreement: group.clone(),
                    params: vec![
                        param(
                            "series",
                            ParamValue::Agreement {
                                agreement: series.clone(),
                            },
                        ),
                        label("exchange", exchange),
                        integer("product_conid", product),
                        integer("underlying_conid", underlying),
                        label("measured period", measured),
                        label("expiration", expiry),
                        param(
                            "close time",
                            ParamValue::Instant {
                                value: unix_secs_instant("ibkr", last),
                            },
                        ),
                    ],
                });
            }
            // The membership of a calendar changes as other contracts
            // open and expire. A conId is governed by the enclosing product,
            // this quote row's terms and its own constituent, all co-received
            // with the intact page. Changes to any of those fields compete
            // on the same identity, including changes to its paired conId.
            let body = serde_json::to_vec(&(&page, &terms, c))
                .map_err(|_| error("native contract projection"))?;
            for (native, other, side) in [(yes, no, "YES"), (no, yes, "NO")] {
                if !ids.insert(native) {
                    return Err(error("duplicate native conid"));
                }
                let source = Source::of(Scoped::of(
                    b"ibkr native contract",
                    native.to_string().as_bytes(),
                ));
                events.push(
                    RetainedSourceDocument::from_bytes(source.clone(), body.clone()).into_event(),
                );
                let mut params = vec![
                    integer("paired conid", other),
                    param("contract list", ParamValue::Source { source }),
                    label("side", side),
                    param(
                        "event",
                        ParamValue::Agreement {
                            agreement: group.clone(),
                        },
                    ),
                    param(
                        "publication restricted",
                        ParamValue::Flag {
                            value: c["restricted"]
                                .as_bool()
                                .ok_or_else(|| error("missing restriction"))?,
                        },
                    ),
                    param(
                        "publication ready",
                        ParamValue::Flag {
                            value: row["ready"]
                                .as_bool()
                                .ok_or_else(|| error("missing readiness"))?,
                        },
                    ),
                ];
                params.extend(crate::ibkr::question_terms(native, question));
                if !strike.is_empty() {
                    params.push(label("strike label", strike));
                }
                let value = parse_q_value(ORIGIN, channel, "strike", &row["strike"])?;
                let (field, mode) = match strike.split_whitespace().collect::<Vec<_>>().as_slice() {
                    ["Above", _, ..] => ("floor strike", Some("greater")),
                    ["Below", _, ..] => ("cap strike", Some("less")),
                    ["At", "Least", _, ..] => ("floor strike", Some("greater_or_equal")),
                    _ => ("strike", None),
                };
                params.push(param(field, ParamValue::Scalar { value }));
                if let Some(tag) = mode {
                    params.push(label("strike type", tag));
                }
                events.push(Event::AgreementTerms {
                    agreement: contract_agreement(native),
                    params,
                });
            }
        }
    }
    // A merged page also lists strikes offered exclusively elsewhere.
    // Retain the complete document, but only bind its native constituents.
    if ids.is_empty() && !rows.is_empty() {
        return Err(error("page lacks requested venue"));
    }
    Ok(events)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Read a standalone payload as the checked-in declarations bind its channel.
    fn decode(channel: &str, account: &str, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
        crate::declared_frame(ORIGIN, channel, account, 1, payload)
    }

    #[test]
    fn discovery_index_is_not_a_governing_revision() {
        let url =
            format!("{CATALOG}:https://www.interactivebrokers.com{ROOT}product/search?prefix=New");
        for body in [br#"{"complex_products":[]}"#.as_slice(), br#"{"complex_products":[{"name":"New Home Sales","products":[{"exchange":"FORECASTX","conid":751047542}]}]}"#] {
            assert!(decode(&url, "", body).expect("discovery receipt").is_empty());
            assert!(decode(&url, "foreign", body).is_err());
            assert!(decode(&format!("{url}&other=1"), "", body).is_err());
        }
        assert!(decode(&url, "", br#"{"complex_products":[],"contracts":[]}"#).is_err());
        assert!(decode(&url, "", br#"{"complex_contracts":[]}"#).is_err());
    }

    #[test]
    fn quote_changes_are_receipts_not_amendments() {
        let raw = br#"{"product_name":"Daily High Temperature in Atlanta","category_id":"g138136","complex_contracts":[{"strike_label":"Above 50","expiration":"20261212","measured_period":"Dec12'26 10:59 PM ET","strike":50.0,"interval_type":"Daily","restricted":false,"ready":true,"ask_no":0.02,"bid_yes":0.98,"open_interest":0,"contracts":[{"conid_yes":954591520,"conid_no":954591525,"exchange":"FORECASTX","strike_label":"Above 50","underlying_conid":853047096,"product_conid":853047310,"restricted":false,"start_trade_time":1797026400,"last_trade_time":1797134340,"question":"Will the highest temperature in Atlanta exceed 50 F on December 12, 2026?"}]}]}"#;
        let read = |bytes: &[u8]| {
            let events = decode(
                "rest/prediction/contract/list:FORECASTX:853047310",
                "",
                bytes,
            )
            .expect("page");
            let Event::SourceServed { source, digest, .. } = &events[0] else {
                panic!("declaration")
            };
            let Event::SourceServed {
                source: receipt,
                body: Some(original),
                ..
            } = &events[1]
            else {
                panic!("receipt")
            };
            assert_eq!(original, bytes);
            (source.clone(), digest.clone(), receipt.clone())
        };
        let channel = "rest/prediction/contract/list:FORECASTX:853047310";
        let first = read(raw);
        let wire = contract_page(channel, "", raw).expect("wire page");
        assert!(wire.declaration.digest == first.1 && wire.receipt.source == first.2);
        let mut view = view::Folded::default();
        let apply = |v: &mut view::Folded, cut, bytes: &[u8]| {
            for event in decode(channel, "", bytes).expect("valid declaration") {
                v.apply(
                    cut,
                    view::Stamp {
                        monotonic_ns: cut,
                        wall_ns: cut,
                    },
                    &event,
                );
            }
        };
        apply(&mut view, 0, raw);
        let native = published_contracts(&view)
            .collect::<Result<Vec<_>, _>>()
            .expect("active");
        assert_eq!(native.len(), 2);
        assert_eq!(wire.contracts.len(), 2);
        for (item, expected) in native.iter().zip(wire.contracts) {
            assert_eq!(item.contract.conid, expected.conid);
            assert_eq!(item.contract.exchange, "FORECASTX");
            assert!(item.contract.broker_exchange.is_none());
            assert_eq!(item.contract.expiry, "20261212");
            assert_eq!(item.contract.last_trade_time, 1797134340);
            assert!(item.contract.event == expected.event);
            assert!(item.revision.version == wire.declaration);
        }
        let mut page: Value = serde_json::from_slice(raw).expect("original");
        page["complex_contracts"][0]["bid_yes"] = Value::from(0.45);
        page["complex_contracts"][0]["ask_yes"] = Value::from(0.50);
        let second = read(&serde_json::to_vec(&page).expect("quote update"));
        assert!(first.0 == second.0 && first.1 == second.1 && first.2 != second.2);
        let native_source = Source::of(Scoped::of(b"ibkr native contract", b"954591520"));
        let mut expanded = page.clone();
        let mut sibling = expanded["complex_contracts"][0].clone();
        sibling["contracts"][0]["conid_yes"] = 954591530.into();
        sibling["contracts"][0]["conid_no"] = 954591535.into();
        expanded["complex_contracts"].as_array_mut().unwrap().push(sibling);
        apply(&mut view, 1, &serde_json::to_vec(&expanded).unwrap());
        let native = view.source_lineage(&native_source).unwrap();
        assert_eq!(native.revisions.len(), 1);
        assert!(!native.has_conflict());
        page["complex_contracts"][0]["contracts"][0]["restricted"] = Value::Bool(true);
        let third = read(&serde_json::to_vec(&page).expect("restriction"));
        assert!(first.0 == third.0 && first.1 != third.1 && second.2 != third.2);
        apply(
            &mut view,
            2,
            &serde_json::to_vec(&page).expect("restriction"),
        );
        assert!(view.source_lineage(&native_source).unwrap().has_conflict());
        assert!(!view.source_lineage(&Source::of(Scoped::of(
            b"ibkr native contract", b"954591530"
        ))).unwrap().has_conflict());
        let second_source = Source::of(Scoped::of(CONTRACT_SOURCE, b"independent"));
        view.apply(
            2,
            view::Stamp {
                monotonic_ns: 2,
                wall_ns: 2,
            },
            &RetainedSourceDocument::from_bytes(second_source, raw.to_vec()).into_event(),
        );
        let result = published_contracts(&view).collect::<Vec<_>>();
        assert_eq!(result.iter().filter(|r| r.is_err()).count(), 1);
        assert_eq!(result.iter().filter(|r| r.is_ok()).count(), 2);
        assert!(contract_page(channel, "foreign", raw).is_err());
    }
}
