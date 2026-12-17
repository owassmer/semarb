//! Pure declarative loader for `rows/sources/<origin>.json` venue term files.
//!
//! Emits canonical [`view::Event::VenueTermDeclared`] events carrying each term's archived
//! document SHA-256 digest, verbatim passage (`from..through`), and `[effective_from, effective_until)`
//! UTC validity window so document-stated venue terms enter [`view::View`] through the exact same
//! event path as live payload terms. Zero compiled catalog, zero runtime schema interpreter.

use std::fs;
use std::path::{Path, PathBuf};

use exact::amount::{Rounding, ScalarExpr};
use exact::num::{PosQ, Sign, Q};
use exact::schema::Digest;
use serde_json::Value;
use view::{
    BrokerageSessionSpec, CapitalEnvironmentSpec, CashHistorySpec, ContractDiscoveryQuery,
    ContractSpecRule, Event, FeeFormulaSpec, FeedManifestSpec, FeedPriority, GoverningRootKind,
    GoverningRootSpec, NtpServerSpec, OrderEndpointConfig, OrderEndpointRule, OrderFeeFoldSpec, OrderTransport,
    PaginationSpec, PostingFormulaSpec, RateQuotaSpec, RateSource, RebateSpec, RebateTiming,
    RestEndpointSpec, RestHostKind, SharedBookMirrorRule, SymbolExtractSpec, TermCitation,
    TermCondition, TermRole, TermScope, VenueTermRecord, VenueTermRule, WsAuthMode, WsStreamSpec,
    WsNumbered, WsSubscribe,
};

use crate::num::{parse_q_str, parse_q_value, parse_rfc3339};
use crate::DecodeError;

fn parse_hex_digest(origin: &str, field: &str, hex: &str) -> Result<Digest, DecodeError> {
    Digest::from_lower_hex(hex.as_bytes()).ok_or_else(|| {
        DecodeError::new(
            origin,
            "venue/terms",
            format!("{field} must be 64 lower-hex chars"),
        )
    })
}

fn parse_pos_q(origin: &str, field: &str, v: &Value) -> Result<PosQ, DecodeError> {
    let q = parse_q_value(origin, "venue/terms", field, v)?;
    match q {
        Q::Of {
            sign: Sign::Pos,
            size,
        } => Ok(size),
        Q::Zero
        | Q::Of {
            sign: Sign::Neg, ..
        } => Err(DecodeError::new(
            origin,
            "venue/terms",
            format!("{field} must be strictly positive"),
        )),
    }
}

fn parse_rounding(origin: &str, field: &str, s: &str) -> Result<Rounding, DecodeError> {
    match s {
        "up" => Ok(Rounding::Up),
        "down" => Ok(Rounding::Down),
        "half_up" => Ok(Rounding::HalfUp),
        "half_even" => Ok(Rounding::HalfEven),
        other => Err(DecodeError::new(
            origin,
            "venue/terms",
            format!("unsupported rounding {other:?} in {field}"),
        )),
    }
}

fn parse_rate_source(origin: &str, v: &Value) -> Result<RateSource, DecodeError> {
    let obj = v
        .as_object()
        .ok_or_else(|| DecodeError::new(origin, "venue/terms", "rate must be an object"))?;
    let src = obj
        .get("source")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new(origin, "venue/terms", "rate missing source"))?;
    match src {
        "const" => {
            let val = obj.get("value").ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "const rate missing value")
            })?;
            Ok(RateSource::Const(parse_q_value(
                origin,
                "venue/terms",
                "rate.value",
                val,
            )?))
        }
        "listing_param" => {
            let p = obj.get("param").and_then(Value::as_str).ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "listing_param missing param")
            })?;
            Ok(RateSource::ListingParam(p.to_owned()))
        }
        "listing_param_scaled" => {
            let p = obj.get("param").and_then(Value::as_str).ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "listing_param_scaled missing param")
            })?;
            let f = obj.get("factor").ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "listing_param_scaled missing factor")
            })?;
            Ok(RateSource::ListingParamScaled {
                param: p.to_owned(),
                factor: parse_q_value(origin, "venue/terms", "rate.factor", f)?,
            })
        }
        "account_param" | "account_listing_param" => {
            let p = obj.get("param").and_then(Value::as_str).filter(|s| !s.is_empty())
                .ok_or_else(|| DecodeError::new(origin, "venue/terms", "missing account rate parameter"))?;
            if src == "account_listing_param" {
                let scope = obj.get("scope").and_then(Value::as_str).filter(|s| !s.is_empty())
                    .ok_or_else(|| DecodeError::new(origin, "venue/terms", "missing private rate scope"))?;
                Ok(RateSource::AccountListingParam { scope: scope.to_owned(), param: p.to_owned() })
            } else {
                Ok(RateSource::AccountParam(p.to_owned()))
            }
        }
        other => Err(DecodeError::new(
            origin,
            "venue/terms",
            format!("unsupported rate source {other:?}"),
        )),
    }
}

fn account_routes(origin: &str, raw: Option<&Value>) -> Result<Vec<view::terms::AccountRoute>, DecodeError> {
    let Some(raw) = raw else {
        return Ok(Vec::new());
    };
    let invalid = || DecodeError::new(origin, "venue/terms", "invalid clearing account route");
    let routes = raw.as_array().filter(|r| !r.is_empty()).ok_or_else(invalid)?;
    let mut out = Vec::new();
    for row in routes {
        let fields = row.as_object().ok_or_else(invalid)?;
        if fields.keys().any(|key| !matches!(key.as_str(), "when" | "subaccount")) {
            return Err(invalid());
        }
        let listings = parse_scope(origin, row)?;
        if listings.when.is_empty() || listings.when.iter().any(|c| {
            c.term.is_empty() || c.values.is_empty() || c.values.iter().any(String::is_empty)
        }) {
            return Err(invalid());
        }
        let subaccount = match row.get("subaccount") {
            Some(Value::Null) => None,
            Some(Value::Object(role)) if role.len() == 4 => {
                let required = |key: &str| {
                    role.get(key).and_then(Value::as_str).filter(|s| !s.is_empty())
                        .map(str::to_owned).ok_or_else(invalid)
                };
                Some(view::terms::AccountRole {
                    registry: required("registry")?,
                    code: required("code")?,
                    field: required("field")?,
                    value: required("value")?,
                })
            }
            _ => return Err(invalid()),
        };
        out.push(view::terms::AccountRoute { listings, subaccount });
    }
    Ok(out)
}

fn parse_scope(origin: &str, v: &Value) -> Result<TermScope, DecodeError> {
    let obj = v
        .as_object()
        .ok_or_else(|| DecodeError::new(origin, "venue/terms", "scope must be an object"))?;
    let role = match obj.get("role") {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) => match s.as_str() {
            "taker" => Some(TermRole::Taker),
            "maker" => Some(TermRole::Maker),
            other => {
                return Err(DecodeError::new(
                    origin,
                    "venue/terms",
                    format!("unsupported scope role {other:?}"),
                ))
            }
        },
        Some(_) => {
            return Err(DecodeError::new(
                origin,
                "venue/terms",
                "scope.role must be string or null",
            ))
        }
    };
    let mut when = Vec::new();
    if let Some(arr) = obj.get("when").and_then(Value::as_array) {
        for item in arr {
            let term = item
                .get("term")
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(origin, "venue/terms", "when item missing term"))?;
            let vals_arr = item
                .get("in")
                .and_then(Value::as_array)
                .ok_or_else(|| DecodeError::new(origin, "venue/terms", "when item missing in"))?;
            let mut values = Vec::with_capacity(vals_arr.len());
            for sv in vals_arr {
                let s = sv.as_str().ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "when.in entries must be strings")
                })?;
                values.push(s.to_owned());
            }
            when.push(TermCondition {
                term: term.to_owned(),
                values,
            });
        }
    }
    Ok(TermScope { role, when })
}

/// One citation of a declared passage: the document by its key and digest, its archived file,
/// the first and last text of the passage, and for a workbook the cells it spans.
fn citation(origin: &str, id: &str, c: &Value) -> Result<TermCitation, DecodeError> {
    let doc_key = c.get("doc_key").and_then(Value::as_str).filter(|s| !s.is_empty()).ok_or_else(|| {
        DecodeError::new(
            origin,
            "venue/terms",
            format!("{id}: citation missing doc_key"),
        )
    })?;
    let sha_str = c.get("sha256").and_then(Value::as_str).ok_or_else(|| {
        DecodeError::new(
            origin,
            "venue/terms",
            format!("{id}: citation missing sha256"),
        )
    })?;
    let file = c.get("file").and_then(Value::as_str).ok_or_else(|| {
        DecodeError::new(
            origin,
            "venue/terms",
            format!("{id}: citation missing file"),
        )
    })?;
    let from = c.get("from").and_then(Value::as_str).ok_or_else(|| {
        DecodeError::new(
            origin,
            "venue/terms",
            format!("{id}: citation missing from"),
        )
    })?;
    let through = c.get("through").and_then(Value::as_str).ok_or_else(|| {
        DecodeError::new(
            origin,
            "venue/terms",
            format!("{id}: citation missing through"),
        )
    })?;
    if from.is_empty() || through.is_empty() {
        return Err(DecodeError::new(
            origin,
            "venue/terms",
            format!("{id}: citation from/through must be non-empty"),
        ));
    }
    let cells = if let Some(cells) = c.get("cells") {
        let cell = |name: &str| cells.get(name)
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .map(str::to_owned)
            .ok_or_else(|| DecodeError::new(origin, "venue/terms", format!("{id}: invalid cell {name}")));
        Some(view::terms::CellRange {
            sheet: cell("sheet")?,
            from: cell("from")?,
            through: cell("through")?,
        })
    } else {
        None
    };
    Ok(TermCitation {
        cells,
        version: crate::provenance::document_version(
            doc_key,
            parse_hex_digest(origin, "provenance.sha256", sha_str)?,
        ),
        file: file.to_owned(),
        from: from.to_owned(),
        through: through.to_owned(),
    })
}

/// What a measured award pays on, as a declaration states it: the publisher's series, then each
/// operator the governing text applies to it, in order, each with its parameters and the passages
/// that state it (ukdah #2436; view::terms::ObservationTerm).
/// What a measured award pays on, as a declaration states it: a published observation, or the
/// name "determination" for the value the listing's venue determines for that listing.
#[derive(serde::Deserialize)]
#[serde(untagged)]
enum ObservedDecl {
    Published(ObservationDecl),
    Named(String),
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct ObservationDecl {
    source: SeriesDecl,
    operators: Vec<OperatorDecl>,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct SeriesDecl {
    publisher: String,
    /// The series' name, or {"from_listing": <parameter>} where each listing names its own.
    series: Value,
    provenance: Vec<Value>,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct OperatorDecl {
    op: String,
    params: std::collections::BTreeMap<String, Value>,
    provenance: Vec<Value>,
}

/// Whether a JSON value holds the whole string `token` anywhere within it.
fn holds_token(value: &Value, token: &str) -> bool {
    match value {
        Value::String(text) => text == token,
        Value::Array(items) => items.iter().any(|item| holds_token(item, token)),
        Value::Object(members) => members.values().any(|member| holds_token(member, token)),
        Value::Null | Value::Bool(_) | Value::Number(_) => false,
    }
}

/// A stream's declared subscription ([`view::WsSubscribe`]): its messages kept as JSON text, and
/// each checked to hold the places its part of the subscription fills.
fn ws_subscribe(origin: &str, stated: Option<&Value>) -> Result<WsSubscribe, DecodeError> {
    let refuse = |why: String| DecodeError::new(origin, "venue/terms", format!("ws subscribe: {why}"));
    let map = stated
        .and_then(Value::as_object)
        .ok_or_else(|| refuse("a stream states how it subscribes".into()))?;
    if let Some(key) = map.keys().find(|key| {
        !matches!(
            key.as_str(),
            "connect" | "fixed_topics" | "symbols" | "symbol_topics" | "symbols_need_auth" | "remove" | "numbered" | "refused" | "keepalive"
        )
    }) {
        return Err(refuse(format!("unknown member {key:?}")));
    }
    let list = |key: &str| -> Result<&[Value], DecodeError> {
        match map.get(key) {
            None => Ok(&[]),
            Some(Value::Array(items)) => Ok(items.as_slice()),
            Some(_) => Err(refuse(format!("{key} is not a list"))),
        }
    };
    let messages = |key: &str| -> Result<Vec<String>, DecodeError> {
        let items = list(key)?;
        if items.iter().any(|message| !message.is_object()) {
            return Err(refuse(format!("{key}: a message is a JSON object")));
        }
        Ok(items.iter().map(Value::to_string).collect())
    };
    // A symbol topic names its symbol as the whole string "$symbol", alone or among the parts of
    // a {"$join": separator, "parts": [...]}; a fixed topic names none.
    let topics = |key: &str, symbol: bool| -> Result<Vec<String>, DecodeError> {
        let items = list(key)?;
        if items.iter().any(|topic| holds_token(topic, "$symbol") != symbol) {
            return Err(refuse(format!("{key}: a symbol topic names \"$symbol\" and a fixed one does not")));
        }
        Ok(items.iter().map(Value::to_string).collect())
    };
    let fixed_topics = topics("fixed_topics", false)?;
    let symbol_topics = topics("symbol_topics", true)?;
    let connect = messages("connect")?;
    let symbols = messages("symbols")?;
    let per_topic = |key: &str| list(key).map(|items| items.iter().any(|message| holds_token(message, "$topics")));
    if fixed_topics.is_empty() == per_topic("connect")? {
        return Err(refuse("fixed_topics are stated where a connect message holds \"$topics\", and only there".into()));
    }
    if symbol_topics.is_empty() == per_topic("symbols")? {
        return Err(refuse("symbol_topics are stated where a symbols message holds \"$topics\", and only there".into()));
    }
    if list("symbols")?
        .iter()
        .any(|message| !holds_token(message, "$topics") && !holds_token(message, "$symbols"))
    {
        return Err(refuse("a symbols message holds \"$topics\" or \"$symbols\"".into()));
    }
    if list("connect")?.iter().any(|message| holds_token(message, "$symbols") || holds_token(message, "$sid")) {
        return Err(refuse("a connect message names no symbols and no subscription number".into()));
    }
    let path = |stated: Option<&Value>, what: &str| -> Result<Vec<String>, DecodeError> {
        let mut steps = stated.and_then(Value::as_str).into_iter().flat_map(|text| text.split('.'));
        let rooted = steps.next() == Some("$");
        let steps: Vec<String> = steps.map(str::to_owned).collect();
        if !rooted || steps.is_empty() || steps.iter().any(String::is_empty) {
            return Err(refuse(format!("{what} is a path of member names from \"$.\"")));
        }
        Ok(steps)
    };
    let numbered = match map.get("numbered") {
        None => None,
        Some(stated) => {
            let stated = stated.as_object().ok_or_else(|| refuse("numbered is an object".into()))?;
            if let Some(key) = stated.keys().find(|key| {
                !matches!(
                    key.as_str(),
                    "id" | "kind" | "opened" | "opened_channel" | "opened_number" | "amended" | "amended_number" | "roster"
                )
            }) {
                return Err(refuse(format!("numbered: unknown member {key:?}")));
            }
            let text = |key: &str| -> Result<String, DecodeError> {
                stated
                    .get(key)
                    .and_then(Value::as_str)
                    .filter(|text| !text.is_empty())
                    .map(str::to_owned)
                    .ok_or_else(|| refuse(format!("numbered states no {key}")))
            };
            let channel = stated.get("opened_channel");
            Some(WsNumbered {
                id: path(stated.get("id"), "id")?,
                kind: path(stated.get("kind"), "kind")?,
                opened: text("opened")?,
                opened_channel: (
                    path(channel.and_then(|c| c.get("at")), "opened_channel at")?,
                    channel
                        .and_then(|c| c.get("is"))
                        .and_then(Value::as_str)
                        .filter(|text| !text.is_empty())
                        .map(str::to_owned)
                        .ok_or_else(|| refuse("numbered opened_channel states the channel it is".into()))?,
                ),
                opened_number: path(stated.get("opened_number"), "opened_number")?,
                amended: text("amended")?,
                amended_number: path(stated.get("amended_number"), "amended_number")?,
                roster: path(stated.get("roster"), "roster")?,
            })
        }
    };
    let remove = match map.get("remove") {
        None => None,
        Some(message) => {
            if numbered.is_none() || !message.is_object() || !holds_token(message, "$sid") || !holds_token(message, "$symbols") {
                return Err(refuse(
                    "remove is a message of a numbered subscription that holds \"$sid\" and \"$symbols\"".into(),
                ));
            }
            Some(message.to_string())
        }
    };
    let refused = match map.get("refused") {
        None => None,
        Some(stated) => {
            let kinds = parse_str_array(origin, "refused kinds", stated.get("kinds"))?;
            if kinds.is_empty() || kinds.iter().any(String::is_empty) {
                return Err(refuse("refused states the kinds that refuse".into()));
            }
            Some((path(stated.get("kind"), "refused kind")?, kinds))
        }
    };
    let keepalive = match map.get("keepalive") {
        None => None,
        Some(stated) => {
            let text = stated.get("text").and_then(Value::as_str).filter(|t| !t.is_empty());
            let every = stated.get("every_secs").and_then(Value::as_u64).filter(|s| *s > 0);
            match (text, every) {
                (Some(text), Some(every)) => Some((text.to_owned(), every)),
                (Some(_), None) | (None, Some(_)) | (None, None) => {
                    return Err(refuse("a keepalive states its text and every_secs".into()))
                }
            }
        }
    };
    Ok(WsSubscribe {
        connect,
        fixed_topics,
        symbols,
        symbol_topics,
        symbols_need_auth: map.get("symbols_need_auth").and_then(Value::as_bool) == Some(true),
        remove,
        numbered,
        refused,
        keepalive,
    })
}

/// A name the observation form takes from a registry: printable, not empty, no outer space.
fn observation_name(text: &str) -> bool {
    !text.is_empty() && text.trim() == text && !text.chars().any(char::is_control)
}

/// One parameter of a declared operator, each in the one canonical form its kind has, so that two
/// declarations of the same observation are equal term for term: {"decimal": "0.2"} a number (a
/// duration is a number of seconds, named so by its parameter), {"name": "simple_mean"} a name in
/// the registry of observation values, {"date": "2026-12-14"} a calendar date, {"instant":
/// "2026-12-14T21:00:00Z"} an instant in UTC, and {"from_listing": "expiration date"} the listing's
/// own parameter of that name, filled for each listing.
fn observation_bound(origin: &str, stated: &Value) -> Result<view::terms::Bound, DecodeError> {
    use exact::name::{Quantity, Scoped};
    use exact::schema::ParamValue;
    use view::terms::Bound;
    let invalid = |why: &str| {
        DecodeError::new(origin, "venue/terms", format!("observation parameter {stated}: {why}"))
    };
    if let Some(map) = stated.as_object().filter(|m| m.len() == 2) {
        let field = |name: &str| {
            map.get(name).and_then(Value::as_str).filter(|s| observation_name(s))
                .map(|s| (b"term".to_vec(), s.as_bytes().to_vec()))
                .ok_or_else(|| invalid("expected a listing field"))
        };
        let parameter = field("from_listing")?;
        if let Some(expected) = map.get("equals") {
            let Bound::Value(expected) = observation_bound(origin, expected)? else {
                return Err(invalid("expected a constant"));
            };
            return Ok(Bound::Checked { parameter, expected });
        }
        return Ok(Bound::Cited { parameter, source: field("cited_by")? });
    }
    let (form, text) = stated
        .as_object()
        .filter(|map| map.len() == 1)
        .and_then(|map| map.iter().next())
        .and_then(|(form, text)| text.as_str().map(|text| (form.as_str(), text)))
        .ok_or_else(|| invalid("one form and its text"))?;
    if !observation_name(text) {
        return Err(invalid("not a name"));
    }
    Ok(match form {
        "from_listing" => Bound::FromListing((b"term".to_vec(), text.as_bytes().to_vec())),
        "decimal" => Bound::Value(ParamValue::Scalar {
            value: parse_q_str(origin, "venue/terms", "observation.decimal", text)?,
        }),
        "name" => Bound::Value(ParamValue::Quantity {
            quantity: Quantity::of(Scoped::of(b"observation value", text.as_bytes())),
        }),
        "date" => {
            let digits = |range: std::ops::Range<usize>| {
                text.get(range).is_some_and(|part| part.bytes().all(|b| b.is_ascii_digit()))
            };
            if text.len() != 10
                || !digits(0..4)
                || text.as_bytes()[4] != b'-'
                || !digits(5..7)
                || text.as_bytes()[7] != b'-'
                || !digits(8..10)
            {
                return Err(invalid("a calendar date is YYYY-MM-DD"));
            }
            Bound::Value(ParamValue::Quantity {
                quantity: Quantity::of(Scoped::of(b"calendar date", text.as_bytes())),
            })
        }
        "instant" => Bound::Value(ParamValue::Instant {
            value: parse_rfc3339(origin, text).ok_or_else(|| invalid("not an RFC 3339 instant"))?,
        }),
        _ => return Err(invalid("no such form")),
    })
}

fn observation(
    origin: &str,
    stated: &ObservationDecl,
) -> Result<view::terms::ObservationTerm, DecodeError> {
    let label = "contract_spec.measured.observation";
    let cited = |list: &[Value]| -> Result<Vec<TermCitation>, DecodeError> {
        if list.is_empty() {
            return Err(DecodeError::new(origin, "venue/terms", format!("{label}: cites no passage")));
        }
        list.iter().map(|c| citation(origin, label, c)).collect()
    };
    let named = |text: &str| -> Result<(), DecodeError> {
        if observation_name(text) {
            Ok(())
        } else {
            Err(DecodeError::new(origin, "venue/terms", format!("{label}: {text:?} is not a name")))
        }
    };
    named(&stated.source.publisher)?;
    let publisher = (b"publisher".to_vec(), stated.source.publisher.as_bytes().to_vec());
    let series = match &stated.source.series {
        Value::String(id) => {
            named(id)?;
            view::terms::SeriesBound::Stated(view::terms::PublishedSeries { publisher, id: id.clone() })
        }
        Value::Object(_) => match observation_bound(origin, &stated.source.series)? {
            view::terms::Bound::FromListing(parameter) => view::terms::SeriesBound::FromListing { publisher, parameter },
            view::terms::Bound::Value(_) | view::terms::Bound::Checked { .. } | view::terms::Bound::Cited { .. } => {
                return Err(DecodeError::new(
                    origin,
                    "venue/terms",
                    format!("{label}: a series is a name or a listing's parameter"),
                ));
            }
        },
        Value::Null | Value::Bool(_) | Value::Number(_) | Value::Array(_) => {
            return Err(DecodeError::new(
                origin,
                "venue/terms",
                format!("{label}: a series is a name or a listing's parameter"),
            ));
        }
    };
    let mut operators = Vec::with_capacity(stated.operators.len());
    for op in &stated.operators {
        named(&op.op)?;
        let mut params = std::collections::BTreeMap::new();
        for (name, value) in &op.params {
            named(name)?;
            params.insert(
                (b"parameter".to_vec(), name.as_bytes().to_vec()),
                observation_bound(origin, value)?,
            );
        }
        operators.push(view::terms::DeclaredOperator {
            op: (b"operator".to_vec(), op.op.as_bytes().to_vec()),
            params,
            provenance: cited(&op.provenance)?,
        });
    }
    Ok(view::terms::ObservationTerm {
        series,
        provenance: cited(&stated.source.provenance)?,
        operators,
    })
}

fn measurement(origin: &str, v: &Value) -> Result<Box<view::terms::MeasurementRule>, DecodeError> {
    use exact::payout::measured::Shape;
    use view::terms::MeasurementRule;

    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Measurement {
        observation: ObservedDecl,
        threshold: Value,
        unit_registry: Option<String>,
        domain: String,
        scale: Value,
        below_slope: Value,
        below: Value,
        at: Value,
        above: Value,
        above_slope: Value,
        payment_business_days: Option<u32>,
        delayed: Option<(u32, Value)>,
        determination: Option<(Value, Value)>,
        #[serde(default)]
        further: Vec<FurtherDecl>,
    }

    /// A further leg: its knot's listing parameter and its shape there.
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct FurtherDecl {
        threshold: Value,
        below_slope: Value,
        below: Value,
        at: Value,
        above: Value,
        above_slope: Value,
    }

    let invalid = || DecodeError::new(origin, "venue/terms", "invalid measured award");
    let m: Measurement = serde_json::from_value(v.clone()).map_err(|_| invalid())?;
    // What the award pays on is stated either way, never left out: a published observation, or
    // "determination", the value the listing's venue determines for that listing.
    let observation = match &m.observation {
        ObservedDecl::Published(stated) => Some(observation(origin, stated)?),
        ObservedDecl::Named(name) if name == "determination" => None,
        ObservedDecl::Named(_) => return Err(invalid()),
    };
    // The knot is either a listing parameter (`{"from_listing": ...}`) or a declared constant
    // decimal (`{"decimal": "0"}`, e.g. for linear cash-settled futures paying `contract_size * S`).
    let threshold = match observation_bound(origin, &m.threshold)? {
        view::terms::Bound::FromListing(parameter) => parameter,
        view::terms::Bound::Value(exact::schema::ParamValue::Scalar { .. }) => {
            let text = m
                .threshold
                .get("decimal")
                .and_then(Value::as_str)
                .ok_or_else(invalid)?;
            (b"const".to_vec(), text.as_bytes().to_vec())
        }
        view::terms::Bound::Value(_)
        | view::terms::Bound::Checked { .. }
        | view::terms::Bound::Cited { .. } => return Err(invalid()),
    };
    if m.unit_registry.as_ref().is_some_and(|s| {
        s.is_empty() || s.trim() != s.as_str() || s.chars().any(char::is_control)
    }) {
        return Err(invalid());
    }
    let number = |value| parse_q_value(origin, "venue/terms", "contract_spec.measured", value);
    let delayed = match &m.delayed {
        Some((days, value)) => Some((*days, number(value)?)),
        None => None,
    };
    let determination = match &m.determination {
        Some((from, through)) => {
            let lo = number(from)?;
            let hi = number(through)?;
            if lo.is_negative() || hi.sub(&lo).is_negative() {
                return Err(invalid());
            }
            Some((lo, hi))
        }
        None => None,
    };
    Ok(Box::new(MeasurementRule {
        observation,
        threshold,
        unit_registry: m.unit_registry,
        domain: match m.domain.as_str() {
            "rational" => exact::certificate::UnderlyingDomain::FullLine,
            "nonnegative" => exact::certificate::UnderlyingDomain::NonNegative,
            _ => return Err(invalid()),
        },
        scale: parse_pos_q(origin, "contract_spec.measured.scale", &m.scale)?,
        shape: Shape {
            below_slope: number(&m.below_slope)?,
            below: number(&m.below)?,
            at_knot: number(&m.at)?,
            above: number(&m.above)?,
            above_slope: number(&m.above_slope)?,
        },
        payment_business_days: m.payment_business_days,
        delayed,
        determination,
        further: m.further.iter().map(|leg| {
            let threshold = match observation_bound(origin, &leg.threshold)? {
                view::terms::Bound::FromListing(parameter) => parameter,
                view::terms::Bound::Value(_)
                | view::terms::Bound::Checked { .. }
                | view::terms::Bound::Cited { .. } => return Err(invalid()),
            };
            Ok(view::terms::FurtherLeg {
                threshold,
                shape: Shape {
                    below_slope: number(&leg.below_slope)?,
                    below: number(&leg.below)?,
                    at_knot: number(&leg.at)?,
                    above: number(&leg.above)?,
                    above_slope: number(&leg.above_slope)?,
                },
            })
        }).collect::<Result<Vec<_>, DecodeError>>()?,
    }))
}

fn parse_fee_formula(
    origin: &str,
    obj: &serde_json::Map<String, Value>,
    allow_sum: bool,
) -> Result<FeeFormulaSpec, DecodeError> {
    let formula = obj.get("formula").and_then(Value::as_str).ok_or_else(|| {
        DecodeError::new(origin, "venue/terms", "fee_formula missing formula")
    })?;
    match formula {
        "zero" => Ok(FeeFormulaSpec::Zero),
        "quadratic" => {
            let rate = parse_rate_source(
                origin,
                obj.get("rate").ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "quadratic missing rate")
                })?,
            )?;
            let trade_rounding = match obj.get("trade_rounding") {
                None | Some(Value::Null) => None,
                Some(tr) => {
                    let mode = tr.get("mode").and_then(Value::as_str).ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "trade_rounding missing mode")
                    })?;
                    let qv = tr.get("quantum").ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "trade_rounding missing quantum")
                    })?;
                    Some((
                        parse_rounding(origin, "trade_rounding.mode", mode)?,
                        parse_pos_q(origin, "trade_rounding.quantum", qv)?,
                    ))
                }
            };
            Ok(FeeFormulaSpec::Quadratic {
                rate,
                trade_rounding,
            })
        }
        "notional" => {
            let rate = parse_rate_source(
                origin,
                obj.get("rate").ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "notional missing rate")
                })?,
            )?;
            let r_str = obj.get("rounding").and_then(Value::as_str).ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "notional missing rounding")
            })?;
            let qv = obj.get("quantum").ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "notional missing quantum")
            })?;
            Ok(FeeFormulaSpec::Notional {
                rate,
                rounding: parse_rounding(origin, "rounding", r_str)?,
                quantum: parse_pos_q(origin, "quantum", qv)?,
            })
        }
        "per_contract" => {
            let rate = parse_rate_source(
                origin,
                obj.get("rate").ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "per_contract missing rate")
                })?,
            )?;
            let r_str = obj.get("rounding").and_then(Value::as_str).ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "per_contract missing rounding")
            })?;
            let qv = obj.get("quantum").ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "per_contract missing quantum")
            })?;
            Ok(FeeFormulaSpec::PerContract {
                rate,
                rounding: parse_rounding(origin, "rounding", r_str)?,
                quantum: parse_pos_q(origin, "quantum", qv)?,
            })
        }
        "min_ticket_per_contract" => {
            let rate = parse_rate_source(
                origin,
                obj.get("rate").ok_or_else(|| {
                    DecodeError::new(
                        origin,
                        "venue/terms",
                        "min_ticket_per_contract missing rate",
                    )
                })?,
            )?;
            let min_fee = parse_q_value(
                origin,
                "venue/terms",
                "min_fee",
                obj.get("min_fee")
                    .ok_or_else(|| DecodeError::new(origin, "venue/terms", "missing min_fee"))?,
            )?;
            let r_str = obj
                .get("rounding")
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(origin, "venue/terms", "missing rounding"))?;
            let qv = obj
                .get("quantum")
                .ok_or_else(|| DecodeError::new(origin, "venue/terms", "missing quantum"))?;
            Ok(FeeFormulaSpec::MinTicketPerContract {
                rate,
                min_fee,
                rounding: parse_rounding(origin, "rounding", r_str)?,
                quantum: parse_pos_q(origin, "quantum", qv)?,
            })
        }
        "min_ticket_notional" => {
            let rate = parse_rate_source(
                origin,
                obj.get("rate")
                    .ok_or_else(|| DecodeError::new(origin, "venue/terms", "missing rate"))?,
            )?;
            let min_fee = parse_q_value(
                origin,
                "venue/terms",
                "min_fee",
                obj.get("min_fee")
                    .ok_or_else(|| DecodeError::new(origin, "venue/terms", "missing min_fee"))?,
            )?;
            let r_str = obj
                .get("rounding")
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(origin, "venue/terms", "missing rounding"))?;
            let qv = obj
                .get("quantum")
                .ok_or_else(|| DecodeError::new(origin, "venue/terms", "missing quantum"))?;
            Ok(FeeFormulaSpec::MinTicketNotional {
                rate,
                min_fee,
                rounding: parse_rounding(origin, "rounding", r_str)?,
                quantum: parse_pos_q(origin, "quantum", qv)?,
            })
        }
        "flat_ticket" => {
            let fee = parse_q_value(
                origin,
                "venue/terms",
                "fee",
                obj.get("fee").ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "flat_ticket missing fee")
                })?,
            )?;
            Ok(FeeFormulaSpec::FlatTicket { fee })
        }
        "sum" => {
            if !allow_sum {
                return Err(DecodeError::new(
                    origin,
                    "venue/terms",
                    "nested sum fee_formula is not allowed",
                ));
            }
            let raw_parts = obj
                .get("parts")
                .and_then(Value::as_array)
                .ok_or_else(|| DecodeError::new(origin, "venue/terms", "sum missing parts array"))?;
            if raw_parts.is_empty() {
                return Err(DecodeError::new(
                    origin,
                    "venue/terms",
                    "sum fee_formula requires at least one part",
                ));
            }
            let mut parts = Vec::with_capacity(raw_parts.len());
            for part_val in raw_parts {
                let part_obj = part_val.as_object().ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "sum part must be an object")
                })?;
                parts.push(parse_fee_formula(origin, part_obj, false)?);
            }
            let rounding = match obj.get("rounding") {
                None | Some(Value::Null) => None,
                Some(r) => {
                    let mode = r.get("mode").and_then(Value::as_str).ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "sum rounding missing mode")
                    })?;
                    let qv = r.get("quantum").ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "sum rounding missing quantum")
                    })?;
                    Some((
                        parse_rounding(origin, "rounding.mode", mode)?,
                        parse_pos_q(origin, "rounding.quantum", qv)?,
                    ))
                }
            };
            Ok(FeeFormulaSpec::Sum { parts, rounding })
        }
        other => Err(DecodeError::new(
            origin,
            "venue/terms",
            format!("unsupported fee formula {other:?}"),
        )),
    }
}

fn quote_form(origin: &str, v: &Value) -> Result<Box<view::QuoteForm>, DecodeError> {
    let invalid = || DecodeError::new(origin, "venue/terms", "invalid quote field mapping");
    let field = |key: &str| v[key].as_str().filter(|s| !s.is_empty()).map(str::to_owned).ok_or_else(invalid);
    let optional = |key: &str| v.get(key).map(|_| field(key)).transpose();
    let form = view::QuoteForm {
        solicitation: field("solicitation")?,
        receipt: field("receipt")?,
        long_bid: field("long_bid")?,
        short_bid: field("short_bid")?,
        rest: field("rest")?,
        post_only: field("post_only")?,
        requires_post_only: v["requires_post_only"].as_bool().ok_or_else(invalid)?,
        subaccount: optional("subaccount")?,
        leg_misses: optional("leg_misses")?,
        short_as_ask: v["short_as_ask"].as_bool().ok_or_else(invalid)?,
        cash_at_limit: v["cash_at_limit"].as_bool().ok_or_else(invalid)?,
        decimals: v.get("decimals").map(|digits| {
            u32::try_from(digits.as_u64().ok_or_else(invalid)?).map_err(|_| invalid())
        }).transpose()?,
    };
    let mut keys = std::collections::BTreeSet::new();
    for key in [&form.solicitation, &form.long_bid, &form.short_bid, &form.rest, &form.post_only]
        .into_iter().chain(&form.subaccount).chain(&form.leg_misses)
    {
        if !keys.insert(key) {
            return Err(invalid());
        }
    }
    Ok(Box::new(form))
}

fn parse_rule(origin: &str, v: &Value) -> Result<VenueTermRule, DecodeError> {
    let obj = v
        .as_object()
        .ok_or_else(|| DecodeError::new(origin, "venue/terms", "rule must be an object"))?;
    let kind = obj
        .get("kind")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new(origin, "venue/terms", "rule missing kind"))?;
    let name = |key: &str| {
        obj.get(key)
            .map(|v| {
                v.as_str()
                    .filter(|s| {
                        !s.is_empty() && s.trim() == *s && !s.chars().any(char::is_control)
                    })
                    .ok_or_else(|| {
                        DecodeError::new(
                            origin,
                            "venue/terms",
                            format!("invalid contract {key}"),
                        )
                    })
            })
            .transpose()
    };
    match kind {
        "posting_formula" => {
            let posting_kind = obj
                .get("posting_kind")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .ok_or_else(|| {
                    DecodeError::new(
                        origin,
                        "venue/terms",
                        "posting formula missing posting_kind",
                    )
                })?;
            let inputs = parse_str_array(origin, "inputs", obj.get("inputs"))?;
            if inputs.is_empty()
                || inputs
                    .iter()
                    .enumerate()
                    .any(|(i, name)| name.is_empty() || inputs[..i].contains(name))
            {
                return Err(DecodeError::new(
                    origin,
                    "venue/terms",
                    "posting formula inputs must be nonempty and unique",
                ));
            }
            let expression = parse_posting_expression(
                origin,
                obj.get("expression").ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "posting formula missing expression")
                })?,
                &inputs,
            )?;
            Ok(VenueTermRule::PostingFormula(PostingFormulaSpec {
                posting_kind: posting_kind.to_owned(),
                inputs,
                expression,
            }))
        }
        "fee_formula" => Ok(VenueTermRule::FeeFormula(parse_fee_formula(origin, obj, true)?)),
        "order_fee_fold" => {
            let mode = obj.get("mode").and_then(Value::as_str).ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "order_fee_fold missing mode")
            })?;
            let spec = match mode {
                "per_fill" => OrderFeeFoldSpec::PerFill,
                "per_fill_netted" => OrderFeeFoldSpec::PerFillNetted,
                "fee_accumulator" => OrderFeeFoldSpec::FeeAccumulator,
                "cumulative_cap" => {
                    let r_str = obj.get("rounding").and_then(Value::as_str).ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "cumulative_cap missing rounding")
                    })?;
                    let qv = obj.get("quantum").ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "cumulative_cap missing quantum")
                    })?;
                    let empirical = obj
                        .get("empirical_buy_per_price_level")
                        .and_then(Value::as_bool)
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "cumulative_cap missing empirical_buy_per_price_level bool",
                            )
                        })?;
                    OrderFeeFoldSpec::CumulativeCap {
                        rounding: parse_rounding(origin, "rounding", r_str)?,
                        quantum: parse_pos_q(origin, "quantum", qv)?,
                        empirical_buy_per_price_level: empirical,
                    }
                }
                other => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        format!("unsupported order_fee_fold mode {other:?}"),
                    ))
                }
            };
            Ok(VenueTermRule::OrderFeeFold(spec))
        }
        "rebate" => {
            let rate = parse_q_value(
                origin,
                "venue/terms",
                "rebate.rate",
                obj.get("rate").ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "rebate missing rate")
                })?,
            )?;
            let r_str = obj.get("rounding").and_then(Value::as_str).ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "rebate missing rounding")
            })?;
            let qv = obj
                .get("quantum")
                .ok_or_else(|| DecodeError::new(origin, "venue/terms", "rebate missing quantum"))?;
            let timing_str = obj
                .get("timing")
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(origin, "venue/terms", "rebate missing timing"))?;
            let timing = match timing_str {
                "in_arrears_daily" => RebateTiming::InArrearsDaily,
                "at_fill" => RebateTiming::AtFill,
                other => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        format!("unsupported rebate timing {other:?}"),
                    ))
                }
            };
            Ok(VenueTermRule::Rebate(RebateSpec {
                rate,
                rounding: parse_rounding(origin, "rebate.rounding", r_str)?,
                quantum: parse_pos_q(origin, "rebate.quantum", qv)?,
                timing,
            }))
        }
        "balance_precision" => {
            let asset = obj.get("asset").and_then(Value::as_str).ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "balance_precision missing asset")
            })?;
            let qv = obj.get("quantum").ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "balance_precision missing quantum")
            })?;
            Ok(VenueTermRule::BalancePrecision {
                asset: asset.to_owned(),
                quantum: parse_pos_q(origin, "balance_precision.quantum", qv)?,
            })
        }
        "least_fill" => {
            let qv = obj.get("quantum").ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "least_fill missing quantum")
            })?;
            Ok(VenueTermRule::LeastFill {
                quantum: parse_pos_q(origin, "least_fill.quantum", qv)?,
            })
        }
        "price_tick" => {
            let qv = obj.get("quantum").ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "price_tick missing quantum")
            })?;
            Ok(VenueTermRule::PriceTick {
                quantum: parse_pos_q(origin, "price_tick.quantum", qv)?,
            })
        }
        "trading_close" => {
            let field = name("field")?
                .ok_or_else(|| DecodeError::new(origin, "venue/terms", "missing close field"))?;
            Ok(VenueTermRule::TradingClose {
                field: field.to_owned(),
                fixing_underlier: name("fixing_underlier")?.map(str::to_owned),
            })
        }
        "contract_spec" => {
            let is_binary = obj
                .get("is_binary")
                .and_then(Value::as_bool)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "contract_spec missing is_binary")
                })?;
            let full_payout = match obj.get("full_payout") {
                None | Some(Value::Null) => None,
                Some(fp) => Some(parse_q_value(
                    origin,
                    "venue/terms",
                    "contract_spec.full_payout",
                    fp,
                )?),
            };
            let contract_size = match obj.get("contract_size") {
                None | Some(Value::Null) => None,
                Some(cs) => Some(parse_q_value(
                    origin,
                    "venue/terms",
                    "contract_spec.contract_size",
                    cs,
                )?),
            };
            let short_unbounded = obj
                .get("short_unbounded")
                .and_then(Value::as_bool)
                .ok_or_else(|| {
                    DecodeError::new(
                        origin,
                        "venue/terms",
                        "contract_spec missing short_unbounded",
                    )
                })?;
            let admits_sell = obj
                .get("admits_sell")
                .and_then(Value::as_bool)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "contract_spec missing admits_sell")
                })?;
            let exchange = match obj.get("exchange") {
                None => None,
                Some(value) => {
                    let invalid = || {
                        DecodeError::new(
                            origin,
                            "venue/terms",
                            "invalid asset exchange declaration",
                        )
                    };
                    let map = value.as_object().ok_or_else(invalid)?;
                    let name = |key| {
                        map.get(key)
                            .and_then(Value::as_str)
                            .filter(|s| {
                                !s.is_empty() && s.trim() == *s && !s.chars().any(char::is_control)
                            })
                            .map(str::to_owned)
                            .ok_or_else(invalid)
                    };
                    if map
                        .keys()
                        .any(|k| !matches!(k.as_str(), "base" | "fee" | "quote_increment"))
                        || is_binary
                        || short_unbounded
                        || !contract_size.as_ref().is_some_and(Q::is_positive)
                    {
                        return Err(invalid());
                    }
                    let rule = view::ExchangeRule {
                        base: name("base")?,
                        fee: name("fee")?,
                        quote_increment: map
                            .get("quote_increment")
                            .map(|_| name("quote_increment"))
                            .transpose()?,
                    };
                    if rule.base == "quote_currency" {
                        return Err(invalid());
                    }
                    Some(rule)
                }
            };
            let clauses = |key: &str, attribute: &str| {
                let mut entries = Vec::new();
                let Some(rules) = obj.get(key) else {
                    return Ok(entries);
                };
                let invalid = || {
                    DecodeError::new(origin, "venue/terms", format!("invalid {key} clause"))
                };
                for clause in rules
                    .as_array()
                    .filter(|a| !a.is_empty())
                    .ok_or_else(invalid)?
                {
                    let scope = parse_scope(origin, clause)?;
                    if scope.role.is_some() || !clause.get("when").is_some_and(Value::is_array) {
                        return Err(invalid());
                    }
                    let value = clause
                        .get(attribute)
                        .and_then(Value::as_str)
                        .filter(|s| {
                            !s.is_empty() && s.trim() == *s && !s.chars().any(char::is_control)
                        })
                        .ok_or_else(invalid)?;
                    entries.push((scope, value.to_owned()));
                }
                Ok(entries)
            };
            let answer_side = clauses("answer_side", "value")?;
            if !answer_side.is_empty() && !is_binary {
                return Err(DecodeError::new(origin, "venue/terms", "nonbinary answer side"));
            }
            let measured = obj.get("measured").map(|m| measurement(origin, m)).transpose()?;
            if measured.is_some()
                && (exchange.is_some()
                    || contract_size.as_ref().is_some_and(|q| !q.is_positive())
                    || name("settlement_currency")?.is_none()
                    || (short_unbounded && full_payout.is_some())
                    || (is_binary && full_payout.is_none()))
            {
                return Err(DecodeError::new(origin, "venue/terms", "inconsistent measured specification"));
            }
            Ok(VenueTermRule::ContractSpec(ContractSpecRule {
                measured,
                exchange,
                is_binary,
                full_payout,
                settlement_currency: name("settlement_currency")?.map(crate::num::asset),
                trading_close: clauses("trading_close", "field")?,
                answer_side,
                contract_size,
                short_unbounded,
                admits_sell,
            }))
        }
        "order_endpoints" => {
            let transport_str = obj
                .get("transport")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "order_endpoints missing transport")
                })?;
            let transport = match transport_str {
                "http1_tls" => OrderTransport::Http1Tls,
                "tws_proto" => OrderTransport::TwsProto,
                other => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        format!("unsupported order transport {other:?}"),
                    ))
                }
            };
            let default_host = obj
                .get("default_host")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(
                        origin,
                        "venue/terms",
                        "order_endpoints missing default_host",
                    )
                })?
                .to_owned();
            let ack_channel = match obj.get("ack_channel") {
                None | Some(Value::Null) => None,
                Some(Value::String(s)) if !s.is_empty() => Some(s.clone()),
                Some(_) => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        "order_endpoints ack_channel must be non-empty string or null",
                    ))
                }
            };
            let mut idempotency_body_keys = Vec::new();
            if let Some(k_arr) = obj.get("idempotency_body_keys").and_then(Value::as_array) {
                for kv in k_arr {
                    let s = kv.as_str().ok_or_else(|| {
                        DecodeError::new(
                            origin,
                            "venue/terms",
                            "idempotency_body_keys entries must be strings",
                        )
                    })?;
                    idempotency_body_keys.push(s.to_owned());
                }
            }
            let mut reply_order_id_path = Vec::new();
            if let Some(raw_path) = obj.get("reply_order_id_path").filter(|v| !v.is_null()) {
                let p_arr = raw_path.as_array().ok_or_else(|| {
                    DecodeError::new(
                        origin,
                        "venue/terms",
                        "reply_order_id_path must be an array of non-empty strings",
                    )
                })?;
                for seg in p_arr {
                    let s = seg
                        .as_str()
                        .filter(|s| !s.is_empty())
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "reply_order_id_path entries must be non-empty strings",
                            )
                        })?;
                    reply_order_id_path.push(s.to_owned());
                }
            }
            let arr = obj
                .get("endpoints")
                .and_then(Value::as_array)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "order_endpoints missing endpoints")
                })?;
            let mut out = Vec::with_capacity(arr.len());
            for ep in arr {
                let method = ep.get("method").and_then(Value::as_str).ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "endpoint missing method")
                })?;
                let path = ep.get("path").and_then(Value::as_str).ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "endpoint missing path")
                })?;
                let is_cancel = ep
                    .get("is_cancel")
                    .and_then(Value::as_bool)
                    .ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "endpoint missing is_cancel")
                    })?;
                let mut allowed_query_keys = Vec::new();
                if let Some(q_arr) = ep.get("allowed_query_keys").and_then(Value::as_array) {
                    for qk in q_arr {
                        let s = qk.as_str().ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "endpoint allowed_query_keys entries must be strings",
                            )
                        })?;
                        allowed_query_keys.push(s.to_owned());
                    }
                }
                let cancel = match ep.get("cancel") {
                    None => None,
                    Some(form) if is_cancel => Some(cancel_form(origin, form)?),
                    Some(_) => {
                        return Err(DecodeError::new(
                            origin,
                            "venue/terms",
                            "a cancel form is declared only on a cancel endpoint",
                        ))
                    }
                };
                let quote = ep.get("quote").map(|v| quote_form(origin, v)).transpose()?;
                if quote.is_some() && (is_cancel || out.iter().any(|e: &OrderEndpointRule| e.quote.is_some())) {
                    return Err(DecodeError::new(origin, "venue/terms", "ambiguous quote endpoint"));
                }
                out.push(OrderEndpointRule {
                    method: method.to_owned(),
                    path: path.to_owned(),
                    is_cancel,
                    allowed_query_keys,
                    cancel,
                    quote,
                });
            }
            Ok(VenueTermRule::OrderEndpoints(OrderEndpointConfig {
                transport,
                default_host,
                ack_channel,
                idempotency_body_keys,
                reply_order_id_path,
                endpoints: out,
            }))
        }
        "rate_quota" => {
            let pps_u64 = obj
                .get("permits_per_sec")
                .and_then(Value::as_u64)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "rate_quota missing permits_per_sec")
                })?;
            let burst_u64 = obj.get("burst").and_then(Value::as_u64).ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "rate_quota missing burst")
            })?;
            let reserve_u64 = obj
                .get("cancel_reserve")
                .and_then(Value::as_u64)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "rate_quota missing cancel_reserve")
                })?;
            let permits_per_sec = u32::try_from(pps_u64).map_err(|_| {
                DecodeError::new(origin, "venue/terms", "rate_quota permits_per_sec overflow")
            })?;
            let burst = u32::try_from(burst_u64).map_err(|_| {
                DecodeError::new(origin, "venue/terms", "rate_quota burst overflow")
            })?;
            let cancel_reserve = u32::try_from(reserve_u64).map_err(|_| {
                DecodeError::new(origin, "venue/terms", "rate_quota cancel_reserve overflow")
            })?;
            if permits_per_sec == 0 || burst == 0 || cancel_reserve >= burst {
                return Err(DecodeError::new(
                    origin,
                    "venue/terms",
                    "rate_quota requires permits_per_sec >= 1, burst >= 1, cancel_reserve < burst",
                ));
            }
            Ok(VenueTermRule::RateQuota(RateQuotaSpec {
                permits_per_sec,
                burst,
                cancel_reserve,
            }))
        }
        "shared_book_mirror" => {
            let canonical_suffix = obj
                .get("canonical_suffix")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .ok_or_else(|| {
                    DecodeError::new(
                        origin,
                        "venue/terms",
                        "shared_book_mirror missing canonical_suffix",
                    )
                })?
                .to_owned();
            let mirror_suffix = obj
                .get("mirror_suffix")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .ok_or_else(|| {
                    DecodeError::new(
                        origin,
                        "venue/terms",
                        "shared_book_mirror missing mirror_suffix",
                    )
                })?
                .to_owned();
            let fp_v = obj.get("full_payout").ok_or_else(|| {
                DecodeError::new(
                    origin,
                    "venue/terms",
                    "shared_book_mirror missing full_payout",
                )
            })?;
            let full_payout = parse_q_value(
                origin,
                "venue/terms",
                "shared_book_mirror.full_payout",
                fp_v,
            )?;
            if !full_payout.is_positive() {
                return Err(DecodeError::new(
                    origin,
                    "venue/terms",
                    "shared_book_mirror full_payout must be positive",
                ));
            }
            Ok(VenueTermRule::SharedBookMirror(SharedBookMirrorRule {
                canonical_suffix,
                mirror_suffix,
                full_payout,
            }))
        }
        "cash_history_streams" => {
            let arr = obj
                .get("history_streams")
                .and_then(Value::as_array)
                .ok_or_else(|| {
                    DecodeError::new(
                        origin,
                        "venue/terms",
                        "cash_history_streams missing history_streams",
                    )
                })?;
            let mut history_streams = Vec::with_capacity(arr.len());
            for sv in arr {
                let s = sv.as_str().ok_or_else(|| {
                    DecodeError::new(
                        origin,
                        "venue/terms",
                        "history_streams entries must be strings",
                    )
                })?;
                history_streams.push(s.to_owned());
            }
            let named_stream = |value: &Value, error: &str| {
                value
                    .as_str()
                    .filter(|s| !s.is_empty())
                    .map(str::to_owned)
                    .ok_or_else(|| DecodeError::new(origin, "venue/terms", error))
            };
            let balance_stream = obj
                .get("balance_stream")
                .map(|v| named_stream(v, "invalid account history anchor"))
                .transpose()?;
            let position_inventory_stream = obj
                .get("position_inventory_stream")
                .filter(|v| !v.is_null())
                .map(|v| named_stream(v, "position inventory stream must be named"))
                .transpose()?;
            let mut unfiltered_paths = std::collections::BTreeMap::new();
            if let Some(paths) = obj.get("unfiltered_paths") {
                let paths = paths.as_object().ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "unfiltered_paths must be an object")
                })?;
                for (channel, value) in paths {
                    let path = value
                        .as_str()
                        .filter(|p| p.as_bytes().first() == Some(&b'/'))
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "history requires an absolute path",
                            )
                        })?;
                    unfiltered_paths.insert(channel.clone(), path.to_owned());
                }
            }
            Ok(VenueTermRule::CashHistoryStreams(CashHistorySpec {
                balance_stream,
                history_streams,
                unfiltered_paths,
                position_inventory_stream,
            }))
        }
        "feed_manifest" => parse_feed_manifest(origin, obj).map(VenueTermRule::FeedManifest),
        "capital_environment" => {
            let account_routes = account_routes(origin, obj.get("account_routes"))?;
            let domain = obj
                .get("domain")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .ok_or_else(|| {
                    DecodeError::new(
                        origin,
                        "venue/terms",
                        "capital_environment missing domain",
                    )
                })?
                .to_owned();
            if let Some(value) = obj.get("statement_entity") {
                let entity = value.as_str().filter(|s| !s.trim().is_empty() && !obj.contains_key("hosts"))
                    .ok_or_else(|| DecodeError::new(origin,"venue/terms","ambiguous clearing identity"))?;
                return Ok(VenueTermRule::CapitalEnvironment(CapitalEnvironmentSpec {
                    account_routes, domain, statement_entity: Some(entity.to_owned()), hosts: std::collections::BTreeMap::new(),
                }));
            }
            let hosts_obj = obj
                .get("hosts")
                .and_then(Value::as_object)
                .filter(|m| !m.is_empty())
                .ok_or_else(|| {
                    DecodeError::new(
                        origin,
                        "venue/terms",
                        "capital_environment missing non-empty hosts map",
                    )
                })?;
            let mut hosts = std::collections::BTreeMap::new();
            for (host, entry) in hosts_obj {
                let environment = entry
                    .as_str()
                    .filter(|s| matches!(*s, "production" | "sandbox"))
                    .ok_or_else(|| {
                        DecodeError::new(
                            origin,
                            "venue/terms",
                            "capital_environment host environment must be production|sandbox",
                        )
                    })?
                    .to_owned();
                hosts.insert(host.clone(), environment);
            }
            Ok(VenueTermRule::CapitalEnvironment(CapitalEnvironmentSpec {
                statement_entity: None,
                account_routes,
                hosts,
                domain,
            }))
        }
        "conversion_endpoint" => {
            let invalid = || DecodeError::new(origin, "venue/terms", "invalid conversion route");
            let text = |field| name(field)?.ok_or_else(invalid);
            let pairs: Vec<(String, String)> = serde_json::from_value(
                obj.get("pairs").ok_or_else(invalid)?.clone()
            ).map_err(|_| invalid())?;
            let safe = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_');
            let mut seen = std::collections::BTreeSet::new();
            if obj.len() != 12 || pairs.is_empty() || pairs.iter().any(|(a, b)| {
                a == b || !safe(a) || !safe(b) || !seen.insert((a, b))
            }) {
                return Err(invalid());
            }
            let route = view::ConversionEndpointSpec {
                pairs,
                quote_path: text("quote_path")?.to_owned(),
                trade_path: text("trade_path")?.to_owned(),
                source_field: text("source_field")?.to_owned(),
                target_field: text("target_field")?.to_owned(),
                amount_field: text("amount_field")?.to_owned(),
                scope_registry: text("scope_registry")?.to_owned(),
                quote_status: text("quote_status")?.to_owned(),
                quote_channel: text("quote_channel")?.to_owned(),
                commit_channel: text("commit_channel")?.to_owned(),
                status_channel: text("status_channel")?.to_owned(),
            };
            let mut keys = std::collections::BTreeSet::new();
            let mut channels = std::collections::BTreeSet::new();
            let path = |s: &str, trade: bool| {
                let mut parts = s.split('/');
                if parts.next() != Some("") {
                    return false;
                }
                let mut has_id = false;
                for part in parts {
                    if part == "{trade_id}" && !has_id {
                        has_id = true;
                    } else if part.is_empty() || !part.bytes().all(|b| b.is_ascii_alphanumeric() || b"-_".contains(&b)) {
                        return false;
                    }
                }
                has_id == trade
            };
            if !path(&route.quote_path, false) || !path(&route.trade_path, true)
                || [&route.source_field, &route.target_field, &route.amount_field].into_iter()
                    .any(|key| !safe(key) || !keys.insert(key))
                || [&route.quote_channel, &route.commit_channel, &route.status_channel].into_iter()
                    .any(|channel| !channels.insert(channel))
            {
                return Err(invalid());
            }
            Ok(VenueTermRule::ConversionEndpoint(Box::new(route)))
        }
        "transfer_endpoint" => {
            let refuse = |why: &str| DecodeError::new(origin, "venue/terms", format!("transfer_endpoint: {why}"));
            if let Some(key) = obj.keys().find(|k| {
                !matches!(
                    k.as_str(),
                    "kind" | "method" | "path" | "scope_registry" | "body" | "amount_per_unit" | "asset"
                        | "reply_channel" | "history_stream"
                )
            }) {
                return Err(refuse(&format!("unknown field {key:?}")));
            }
            let text = |field: &str| {
                obj.get(field)
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .map(str::to_owned)
                    .ok_or_else(|| refuse(&format!("{field} is not a non-empty string")))
            };
            // Each slot the venue's request needs is stated once, and no slot object names
            // anything else: a body that leaves the amount or either scope out moves nothing the
            // desk chose.
            fn slots(v: &Value, seen: &mut Vec<view::TransferSlot>) -> Result<(), String> {
                match v {
                    Value::Object(fields) => match fields.get(view::CANCEL_SLOT_KEY) {
                        Some(name) => {
                            if fields.len() != 1 {
                                return Err("a slot object holds only its $slot".to_owned());
                            }
                            let name = name.as_str().ok_or("a $slot names its slot by a string")?;
                            let slot = view::TransferSlot::slot(name)
                                .ok_or_else(|| format!("no slot is named {name:?}"))?;
                            if seen.contains(&slot) {
                                return Err(format!("slot {name:?} is stated twice"));
                            }
                            seen.push(slot);
                            Ok(())
                        }
                        None => fields.values().try_for_each(|field| slots(field, seen)),
                    },
                    Value::Array(items) => items.iter().try_for_each(|item| slots(item, seen)),
                    Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => Ok(()),
                }
            }
            let body = obj.get("body").filter(|b| b.is_object()).ok_or_else(|| refuse("body is not an object"))?;
            let mut seen = Vec::new();
            slots(body, &mut seen).map_err(|why| refuse(&why))?;
            for (slot, name) in [
                (view::TransferSlot::Amount, "amount"),
                (view::TransferSlot::Source, "source"),
                (view::TransferSlot::Destination, "destination"),
            ] {
                if !seen.contains(&slot) {
                    return Err(refuse(&format!("body states no {name} slot")));
                }
            }
            let amount_per_unit = parse_pos_q(
                origin,
                "transfer_endpoint amount_per_unit",
                obj.get("amount_per_unit").ok_or_else(|| refuse("missing amount_per_unit"))?,
            )?;
            Ok(VenueTermRule::TransferEndpoint(view::TransferEndpointSpec {
                method: text("method")?,
                path: text("path")?,
                scope_registry: text("scope_registry")?,
                body: body.to_string(),
                amount_per_unit,
                asset: text("asset")?,
                reply_channel: text("reply_channel")?,
                history_stream: text("history_stream")?,
            }))
        }
        "resting_reward" => {
            let refuse = |why: &str| DecodeError::new(origin, "venue/terms", format!("resting_reward: {why}"));
            if let Some(key) = obj.keys().find(|k| {
                !matches!(
                    k.as_str(),
                    "kind" | "program_registry" | "applies" | "market" | "asset" | "reward" | "start" | "end"
                        | "target_size" | "discount_factor" | "max_spread" | "max_reward_per_account"
                        | "snapshot_seconds" | "anchor_share_of_target" | "both_sides" | "side_share"
                        | "minimum_payout" | "credited_within_business_days" | "period_kind" | "period_ends" | "period_starts"
                        | "event_start"
                )
            }) {
                return Err(refuse(&format!("unknown field {key:?}")));
            }
            let text = |field: &str| {
                obj.get(field)
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .map(str::to_owned)
                    .ok_or_else(|| refuse(&format!("{field} is not a non-empty string")))
            };
            // A program parameter that counts in the venue's own unit: its name and how many of
            // that count are one.
            let counted = |field: &str, stated: &Value| -> Result<(String, PosQ), DecodeError> {
                let param = stated
                    .get("param")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| refuse(&format!("{field} names no param")))?;
                let per_unit = parse_pos_q(
                    origin,
                    "resting_reward per_unit",
                    stated.get("per_unit").ok_or_else(|| refuse(&format!("{field} states no per_unit")))?,
                )?;
                Ok((param.to_owned(), per_unit))
            };
            let required = |field: &str| obj.get(field).ok_or_else(|| refuse(&format!("missing {field}")));
            let applies = required("applies")?;
            let word = |stated: &Value, key: &str| {
                stated
                    .get(key)
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .map(str::to_owned)
                    .ok_or_else(|| refuse(&format!("applies states no {key}")))
            };
            let both_sides = match required("both_sides")? {
                Value::Bool(both) => *both,
                Value::Null | Value::Number(_) | Value::String(_) | Value::Array(_) | Value::Object(_) => {
                    return Err(refuse("both_sides is true or false"))
                }
            };
            let credited_within_business_days = match obj.get("credited_within_business_days") {
                None => None,
                Some(stated) => Some(
                    stated
                        .as_u64()
                        .filter(|days| *days > 0)
                        .ok_or_else(|| refuse("credited_within_business_days is a count of days"))?,
                ),
            };
            let max_spread = match obj.get("max_spread") {
                None => None,
                Some(_) => Some(text("max_spread")?),
            };
            let max_reward_per_account = match obj.get("max_reward_per_account") {
                None => None,
                Some(stated) => Some(counted("max_reward_per_account", stated)?),
            };
            let optional_text = |field: &str| match obj.get(field) {
                None => Ok(None),
                Some(_) => text(field).map(Some),
            };
            let mut period_ends = Vec::new();
            if let Some(stated) = obj.get("period_ends") {
                for (kind, end) in stated.as_object().ok_or_else(|| refuse("period_ends is an object of period kinds"))? {
                    let end = match end.get("ends").and_then(Value::as_str) {
                        Some("local_midnight") => view::PeriodEnd::LocalMidnight {
                            zone: end
                                .get("zone")
                                .and_then(Value::as_str)
                                .filter(|zone| !zone.is_empty())
                                .ok_or_else(|| refuse("a local midnight names its zone"))?
                                .to_owned(),
                        },
                        Some("before_event_start") => view::PeriodEnd::BeforeEventStart {
                            seconds: end
                                .get("seconds")
                                .and_then(Value::as_u64)
                                .ok_or_else(|| refuse("an end before the event's start states its seconds"))?,
                        },
                        Some("settlement") => view::PeriodEnd::Settlement,
                        Some(other) => return Err(refuse(&format!("no period end {other:?}"))),
                        None => return Err(refuse("a period kind states how it ends")),
                    };
                    period_ends.push((kind.clone(), end));
                }
            }
            let mut period_starts = Vec::new();
            if let Some(stated) = obj.get("period_starts") {
                for (kind, start) in stated.as_object().ok_or_else(|| refuse("period_starts is an object of period kinds"))? {
                    let start = match start.get("starts").and_then(Value::as_str) {
                        Some("local_midnight") => view::PeriodStart::LocalMidnight {
                            zone: start
                                .get("zone")
                                .and_then(Value::as_str)
                                .filter(|zone| !zone.is_empty())
                                .ok_or_else(|| refuse("a local midnight names its zone"))?
                                .to_owned(),
                        },
                        Some("before_event_start") => view::PeriodStart::BeforeEventStart {
                            seconds: start
                                .get("seconds")
                                .and_then(Value::as_u64)
                                .ok_or_else(|| refuse("a start before the event's start states its seconds"))?,
                        },
                        Some(other) => return Err(refuse(&format!("no period start {other:?}"))),
                        None => return Err(refuse("a period kind states how it starts")),
                    };
                    period_starts.push((kind.clone(), start));
                }
            }
            let period_kind = optional_text("period_kind")?;
            let event_start = optional_text("event_start")?;
            if period_ends.is_empty() != period_kind.is_none() {
                return Err(refuse("period_kind and period_ends are stated together"));
            }
            if period_kind.is_none() && !period_starts.is_empty() {
                return Err(refuse("period_starts needs period_kind"));
            }
            if event_start.is_none()
                && (period_ends.iter().any(|(_, end)| matches!(end, view::PeriodEnd::BeforeEventStart { .. }))
                    || period_starts.iter().any(|(_, start)| matches!(start, view::PeriodStart::BeforeEventStart { .. })))
            {
                return Err(refuse("a start or an end before the event's start needs event_start"));
            }
            let anchor_share_of_target = match obj.get("anchor_share_of_target") {
                None => None,
                Some(stated) => Some(parse_pos_q(origin, "resting_reward anchor_share_of_target", stated)?),
            };
            let side_share = match obj.get("side_share") {
                None => None,
                Some(stated) => Some(parse_pos_q(origin, "resting_reward side_share", stated)?),
            };
            Ok(VenueTermRule::RestingReward(Box::new(view::RestingRewardSpec {
                program_registry: text("program_registry")?,
                applies: (word(applies, "param")?, word(applies, "is")?),
                market: text("market")?,
                asset: text("asset")?,
                reward: counted("reward", required("reward")?)?,
                start: text("start")?,
                end: text("end")?,
                period_kind,
                period_ends,
                period_starts,
                event_start,
                target_size: text("target_size")?,
                discount_factor: counted("discount_factor", required("discount_factor")?)?,
                max_spread,
                max_reward_per_account,
                snapshot_seconds: parse_pos_q(origin, "resting_reward snapshot_seconds", required("snapshot_seconds")?)?,
                anchor_share_of_target,
                both_sides,
                side_share,
                minimum_payout: parse_pos_q(origin, "resting_reward minimum_payout", required("minimum_payout")?)?,
                credited_within_business_days,
            })))
        }
        other => Err(DecodeError::new(
            origin,
            "venue/terms",
            format!("unsupported rule kind {other:?}"),
        )),
    }
}

/// Decode the exact expression tree; names must resolve to the declaration's input inventory.
/// Arithmetic is evaluated only by `exact::conservation::check_posting_term`.
fn parse_posting_expression(
    origin: &str,
    value: &Value,
    inputs: &[String],
) -> Result<ScalarExpr<usize>, DecodeError> {
    let err = |detail: &str| DecodeError::new(origin, "venue/terms", detail);
    let object = value
        .as_object()
        .filter(|obj| obj.len() == 1)
        .ok_or_else(|| err("posting expression must contain exactly one operator"))?;
    let (operator, arg) = object.iter().next().expect("one operator");
    if operator == "const" {
        return Ok(ScalarExpr::Const {
            value: parse_q_value(origin, "venue/terms", "constant", arg)?,
        });
    }
    if operator == "input" {
        let name = arg
            .as_str()
            .ok_or_else(|| err("posting input must be a name"))?;
        return inputs
            .iter()
            .position(|input| input == name)
            .map(|name| ScalarExpr::Input { name })
            .ok_or_else(|| err("posting expression references undeclared input"));
    }
    if operator == "neg" {
        return Ok(ScalarExpr::Neg {
            a: Box::new(parse_posting_expression(origin, arg, inputs)?),
        });
    }
    if operator == "round" {
        let mode = arg
            .get("mode")
            .and_then(Value::as_str)
            .ok_or_else(|| err("round missing mode"))?;
        let quantum = arg
            .get("quantum")
            .ok_or_else(|| err("round missing quantum"))?;
        let value = arg.get("value").ok_or_else(|| err("round missing value"))?;
        return Ok(ScalarExpr::Round {
            mode: parse_rounding(origin, "round.mode", mode)?,
            quantum: parse_pos_q(origin, "round.quantum", quantum)?,
            a: Box::new(parse_posting_expression(origin, value, inputs)?),
        });
    }
    let args = arg
        .as_array()
        .ok_or_else(|| err("posting operator expects an argument array"))?;
    let arity = match operator.as_str() {
        "add" | "mul" | "least" | "greatest" => 2,
        "div_or" => 3,
        "if_le" => 4,
        _ => return Err(err("unsupported posting expression operator")),
    };
    if args.len() != arity {
        return Err(err("posting expression operator has wrong arity"));
    }
    let at = |index: usize| parse_posting_expression(origin, &args[index], inputs).map(Box::new);
    let a = at(0)?;
    let b = at(1)?;
    Ok(match operator.as_str() {
        "add" => ScalarExpr::Add { a, b },
        "mul" => ScalarExpr::Mul { a, b },
        "least" => ScalarExpr::Least { a, b },
        "greatest" => ScalarExpr::Greatest { a, b },
        "div_or" => ScalarExpr::DivOr {
            a,
            b,
            otherwise: at(2)?,
        },
        "if_le" => ScalarExpr::IfLe {
            a,
            b,
            when_le: at(2)?,
            otherwise: at(3)?,
        },
        _ => unreachable!("operator validated"),
    })
}

/// A declared single-order cancel form: `query`, an object whose values are strings or slot
/// objects, and `body`, any JSON with slot objects in it. A slot object is exactly
/// `{"$slot": name}` naming a slot the encoder fills; any other object holding that key is
/// refused here, so a misspelled slot never reaches the venue as a literal.
fn cancel_form(origin: &str, v: &Value) -> Result<view::CancelForm, DecodeError> {
    let refuse = |why: &str| DecodeError::new(origin, "venue/terms", format!("cancel form: {why}"));
    let obj = v.as_object().ok_or_else(|| refuse("not an object"))?;
    if let Some(key) = obj.keys().find(|k| !matches!(k.as_str(), "query" | "body")) {
        return Err(refuse(&format!("unknown field {key:?}")));
    }
    // The slot an object states, if it is a slot object; a slot object with anything else in it,
    // or naming no slot, is refused.
    fn slot_of(fields: &serde_json::Map<String, Value>) -> Result<Option<view::CancelValue>, String> {
        let Some(name) = fields.get(view::CANCEL_SLOT_KEY) else {
            return Ok(None);
        };
        if fields.len() != 1 {
            return Err("a slot object holds only its $slot".to_owned());
        }
        let name = name.as_str().ok_or("a $slot names its slot by a string")?;
        view::CancelValue::slot(name).map(Some).ok_or_else(|| format!("no slot is named {name:?}"))
    }
    fn slots_known(v: &Value) -> Result<(), String> {
        match v {
            Value::Object(fields) => match slot_of(fields)? {
                Some(_) => Ok(()),
                None => fields.values().try_for_each(slots_known),
            },
            Value::Array(items) => items.iter().try_for_each(slots_known),
            Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => Ok(()),
        }
    }
    let mut query = Vec::new();
    if let Some(q) = obj.get("query") {
        let pairs = q.as_object().ok_or_else(|| refuse("query is not an object"))?;
        for (key, value) in pairs {
            let value = match value {
                Value::String(literal) => view::CancelValue::Literal(literal.clone()),
                Value::Object(fields) => slot_of(fields)
                    .map_err(|why| refuse(&why))?
                    .ok_or_else(|| refuse(&format!("query value of {key:?} is neither a string nor a slot")))?,
                Value::Null | Value::Bool(_) | Value::Number(_) | Value::Array(_) => {
                    return Err(refuse(&format!("query value of {key:?} is neither a string nor a slot")))
                }
            };
            query.push(view::CancelQuery { key: key.clone(), value });
        }
    }
    let body = match obj.get("body") {
        None => None,
        Some(body) => {
            slots_known(body).map_err(|why| refuse(&why))?;
            Some(body.to_string())
        }
    };
    Ok(view::CancelForm { query, body })
}

fn parse_str_array(
    origin: &str,
    field: &str,
    val: Option<&Value>,
) -> Result<Vec<String>, DecodeError> {
    let mut out = Vec::new();
    let Some(v) = val else {
        return Ok(out);
    };
    if v.is_null() {
        return Ok(out);
    }
    let arr = v
        .as_array()
        .ok_or_else(|| DecodeError::new(origin, "venue/terms", format!("{field} must be array")))?;
    for item in arr {
        let s = item.as_str().ok_or_else(|| {
            DecodeError::new(
                origin,
                "venue/terms",
                format!("{field} entries must be strings"),
            )
        })?;
        out.push(s.to_owned());
    }
    Ok(out)
}

fn symbol_extraction(origin: &str, stated: Option<&Value>) -> Result<Option<SymbolExtractSpec>, DecodeError> {
    Ok(match stated {
        None | Some(Value::Null) => None,
        Some(es) => {
            let kind = es.get("kind").and_then(Value::as_str).ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "extract_symbols missing kind")
            })?;
            match kind {
                "nested_event_markets" => Some(SymbolExtractSpec::NestedEventMarkets {
                    events_field: es
                        .get("events_field")
                        .and_then(Value::as_str)
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "nested_event_markets missing events_field",
                            )
                        })?
                        .to_owned(),
                    markets_field: es
                        .get("markets_field")
                        .and_then(Value::as_str)
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "nested_event_markets missing markets_field",
                            )
                        })?
                        .to_owned(),
                    symbol_field: es
                        .get("symbol_field")
                        .and_then(Value::as_str)
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "nested_event_markets missing symbol_field",
                            )
                        })?
                        .to_owned(),
                }),
                "online_products" => Some(SymbolExtractSpec::OnlineProducts {
                    array_field: es
                        .get("array_field")
                        .and_then(Value::as_str)
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "online_products missing array_field",
                            )
                        })?
                        .to_owned(),
                    symbol_field: es
                        .get("symbol_field")
                        .and_then(Value::as_str)
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "online_products missing symbol_field",
                            )
                        })?
                        .to_owned(),
                    status_field: es
                        .get("status_field")
                        .and_then(Value::as_str)
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "online_products missing status_field",
                            )
                        })?
                        .to_owned(),
                    online_value: es
                        .get("online_value")
                        .and_then(Value::as_str)
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "online_products missing online_value",
                            )
                        })?
                        .to_owned(),
                    disabled_field: es
                        .get("disabled_field")
                        .and_then(Value::as_str)
                        .map(str::to_owned),
                    allowed_quotes: parse_str_array(
                        origin,
                        "allowed_quotes",
                        es.get("allowed_quotes"),
                    )?,
                    expiry: match es.get("expiry") {
                        None => None,
                        Some(stated) => {
                            let field = stated.get("field").and_then(Value::as_str).filter(|f| !f.is_empty());
                            let per_second = stated.get("per_second").and_then(Value::as_u64).filter(|n| *n > 0);
                            match (field, per_second) {
                                (Some(field), Some(per_second)) => Some((field.to_owned(), per_second)),
                                (Some(_), None) | (None, Some(_)) | (None, None) => {
                                    return Err(DecodeError::new(
                                        origin,
                                        "venue/terms",
                                        "online_products expiry states its field and per_second",
                                    ))
                                }
                            }
                        }
                    },
                }),
                other => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        format!("unsupported extract_symbols kind {other:?}"),
                    ))
                }
            }
        }
    })
}

fn parse_feed_manifest(
    origin: &str,
    obj: &serde_json::Map<String, Value>,
) -> Result<FeedManifestSpec, DecodeError> {
    let rest_host = match obj.get("rest_host") {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) if !s.is_empty() => Some(s.clone()),
        Some(_) => {
            return Err(DecodeError::new(
                origin,
                "venue/terms",
                "feed_manifest rest_host must be non-empty string or null",
            ))
        }
    };
    let public_rest_host = match obj.get("public_rest_host") {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) if !s.is_empty() => Some(s.clone()),
        Some(_) => {
            return Err(DecodeError::new(
                origin,
                "venue/terms",
                "feed_manifest public_rest_host must be non-empty string or null",
            ))
        }
    };
    let poll_interval_secs = match obj.get("poll_interval_secs").and_then(Value::as_u64) {
        Some(n) if n > 0 => n,
        None => 30,
        Some(_) => {
            return Err(DecodeError::new(
                origin,
                "venue/terms",
                "feed_manifest poll_interval_secs must be > 0",
            ))
        }
    };

    let mut rest_endpoints: Vec<RestEndpointSpec> = Vec::new();
    if let Some(arr) = obj.get("rest_endpoints").and_then(Value::as_array) {
        for ep in arr {
            let channel = ep
                .get("channel")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "rest_endpoint missing channel")
                })?
                .to_owned();
            let path = ep
                .get("path")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "rest_endpoint missing path")
                })?
                .to_owned();
            let host_kind = match ep.get("host_kind").and_then(Value::as_str) {
                None | Some("primary") => RestHostKind::Primary,
                Some("public") => RestHostKind::Public,
                Some(other) => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        format!("unsupported host_kind {other:?}"),
                    ))
                }
            };
            let require_auth = ep.get("require_auth").and_then(Value::as_bool) == Some(true);
            let auth_only =
                ep.get("auth_only").and_then(Value::as_bool) == Some(true) || require_auth;
            let priority = match ep.get("priority").and_then(Value::as_str) {
                None | Some("live_discovery") => FeedPriority::LiveDiscovery,
                Some("history_backfill") => FeedPriority::HistoryBackfill,
                Some(other) => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        format!("unsupported feed priority {other:?}"),
                    ))
                }
            };
            let pg = ep.get("pagination").ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "rest_endpoint missing pagination")
            })?;
            let pg_kind = pg.get("kind").and_then(Value::as_str).ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "pagination missing kind")
            })?;
            let reads: &[&str] = match pg_kind {
                "single" => &[],
                "cursor" => &["cursor_param", "cursor_field", "limit", "eof_field", "has_next_field", "end_cursor", "full_walk_once", "stamp_complete"],
                "offset" => &["limit", "array_field", "full_walk_once"],
                "page_token" => &["token_param", "token_field"],
                "per_account_wallet" => &["path_template", "cursor_param", "cursor_path", "limit", "stamp_complete"],
                other => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        format!("unsupported pagination kind {other:?}"),
                    ))
                }
            };
            // A pagination states only what its kind reads: a member it would leave unread (one
            // renamed, misspelled, or of another kind) is refused, never passed over.
            if let Some(member) = pg
                .as_object()
                .and_then(|stated| stated.keys().find(|member| member.as_str() != "kind" && !reads.contains(&member.as_str())))
            {
                return Err(DecodeError::new(
                    origin,
                    "venue/terms",
                    format!("{pg_kind} pagination states {member:?}, which it does not read"),
                ));
            }
            let pagination = match pg_kind {
                "single" => PaginationSpec::Single,
                "cursor" => {
                    let cursor_param = match pg.get("cursor_param").and_then(Value::as_str) {
                        Some(s) => s.to_owned(),
                        None => "cursor".to_owned(),
                    };
                    let cursor_field = match pg.get("cursor_field").and_then(Value::as_str) {
                        Some(s) => s.to_owned(),
                        None => "cursor".to_owned(),
                    };
                    let limit_u64 = pg.get("limit").and_then(Value::as_u64).ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "cursor pagination missing limit")
                    })?;
                    let limit = u32::try_from(limit_u64).map_err(|_| {
                        DecodeError::new(origin, "venue/terms", "cursor pagination limit overflow")
                    })?;
                    let eof_field = pg
                        .get("eof_field")
                        .and_then(Value::as_str)
                        .map(str::to_owned);
                    let has_next_field = pg
                        .get("has_next_field")
                        .and_then(Value::as_str)
                        .map(str::to_owned);
                    let end_cursor = match pg.get("end_cursor") {
                        None => None,
                        Some(stated) => Some(
                            stated
                                .as_str()
                                .filter(|text| !text.is_empty())
                                .ok_or_else(|| {
                                    DecodeError::new(origin, "venue/terms", "cursor pagination end_cursor is not a non-empty text")
                                })?
                                .to_owned(),
                        ),
                    };
                    let full_walk_once =
                        pg.get("full_walk_once").and_then(Value::as_bool) == Some(true);
                    let stamp_complete =
                        pg.get("stamp_complete").and_then(Value::as_bool) == Some(true);
                    PaginationSpec::Cursor {
                        cursor_param,
                        cursor_field,
                        limit,
                        eof_field,
                        has_next_field,
                        end_cursor,
                        full_walk_once,
                        stamp_complete,
                    }
                }
                "offset" => {
                    let limit_u64 = pg.get("limit").and_then(Value::as_u64).ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "offset pagination missing limit")
                    })?;
                    let limit = usize::try_from(limit_u64).map_err(|_| {
                        DecodeError::new(origin, "venue/terms", "offset pagination limit overflow")
                    })?;
                    let array_field = pg
                        .get("array_field")
                        .and_then(Value::as_str)
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "offset pagination missing array_field",
                            )
                        })?
                        .to_owned();
                    let full_walk_once =
                        pg.get("full_walk_once").and_then(Value::as_bool) == Some(true);
                    PaginationSpec::Offset {
                        limit,
                        array_field,
                        full_walk_once,
                    }
                }
                "page_token" => {
                    let token_param = pg
                        .get("token_param")
                        .and_then(Value::as_str)
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "page_token pagination missing token_param",
                            )
                        })?
                        .to_owned();
                    let token_field = pg
                        .get("token_field")
                        .and_then(Value::as_str)
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "page_token pagination missing token_field",
                            )
                        })?
                        .to_owned();
                    PaginationSpec::PageToken {
                        token_param,
                        token_field,
                    }
                }
                "per_account_wallet" => {
                    let path_template = pg
                        .get("path_template")
                        .and_then(Value::as_str)
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "per_account_wallet missing path_template",
                            )
                        })?
                        .to_owned();
                    let cursor_param = pg
                        .get("cursor_param")
                        .and_then(Value::as_str)
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "per_account_wallet missing cursor_param",
                            )
                        })?
                        .to_owned();
                    let cursor_path =
                        parse_str_array(origin, "cursor_path", pg.get("cursor_path"))?;
                    let limit_u64 = pg.get("limit").and_then(Value::as_u64).ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "per_account_wallet missing limit")
                    })?;
                    let limit = u32::try_from(limit_u64).map_err(|_| {
                        DecodeError::new(origin, "venue/terms", "per_account_wallet limit overflow")
                    })?;
                    let stamp_complete =
                        pg.get("stamp_complete").and_then(Value::as_bool) == Some(true);
                    PaginationSpec::PerAccountWallet {
                        path_template,
                        cursor_param,
                        cursor_path,
                        limit,
                        stamp_complete,
                    }
                }
                other => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        format!("unsupported pagination kind {other:?}"),
                    ))
                }
            };
            let every_n_cycles = match ep.get("every_n_cycles").and_then(Value::as_u64) {
                Some(n) if n > 0 => u32::try_from(n).map_err(|_| {
                    DecodeError::new(origin, "venue/terms", "every_n_cycles overflow")
                })?,
                None => 1,
                Some(_) => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        "every_n_cycles must be > 0",
                    ))
                }
            };
            let phase_offset = match ep.get("phase_offset").and_then(Value::as_u64) {
                Some(n) => u32::try_from(n).map_err(|_| {
                    DecodeError::new(origin, "venue/terms", "phase_offset overflow")
                })?,
                None => 0,
            };
            let mut accept_statuses = Vec::new();
            if let Some(st_arr) = ep.get("accept_statuses").and_then(Value::as_array) {
                for sv in st_arr {
                    let code_u64 = sv.as_u64().ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "accept_statuses must be ints")
                    })?;
                    let code = u16::try_from(code_u64).map_err(|_| {
                        DecodeError::new(origin, "venue/terms", "accept_statuses code overflow")
                    })?;
                    accept_statuses.push(code);
                }
            }
            let extract_governing_urls =
                ep.get("extract_governing_urls").and_then(Value::as_bool) == Some(true);
            let extract_wallet_uuids =
                ep.get("extract_wallet_uuids").and_then(Value::as_bool) == Some(true);
            let live_rate_limit_path = match ep.get("live_rate_limit_path") {
                None | Some(Value::Null) => ep
                    .get("live_rate_limit_field")
                    .and_then(Value::as_str)
                    .map(|s| vec![s.to_owned()]),
                Some(v) => Some(parse_str_array(origin, "live_rate_limit_path", Some(v))?),
            };
            let live_rate_limit_divisor =
                match ep.get("live_rate_limit_divisor").and_then(Value::as_u64) {
                    Some(n) if n > 0 => u32::try_from(n).map_err(|_| {
                        DecodeError::new(origin, "venue/terms", "live_rate_limit_divisor overflow")
                    })?,
                    None => 1,
                    Some(_) => {
                        return Err(DecodeError::new(
                            origin,
                            "venue/terms",
                            "live_rate_limit_divisor must be > 0",
                        ))
                    }
                };
            let dedup_unchanged = ep.get("dedup_unchanged").and_then(Value::as_bool) == Some(true);
            let states_whole_set = match ep.get("states_whole_set") {
                None | Some(Value::Null) => None,
                Some(Value::String(set)) if !set.is_empty() && set.trim() == set.as_str() => {
                    Some(set.clone())
                }
                Some(_) => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        "states_whole_set must name the set a complete walk states",
                    ))
                }
            };
            let dedicated_quota = match ep.get("dedicated_quota") {
                None | Some(Value::Null) => None,
                Some(dq) => {
                    let pps = dq
                        .get("permits_per_sec")
                        .and_then(Value::as_u64)
                        .filter(|&v| v > 0)
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "dedicated_quota permits_per_sec must be > 0",
                            )
                        })?;
                    let burst = dq
                        .get("burst")
                        .and_then(Value::as_u64)
                        .filter(|&v| v > 0)
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "dedicated_quota burst must be > 0",
                            )
                        })?;
                    let cancel_reserve = dq
                        .get("cancel_reserve")
                        .and_then(Value::as_u64)
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "dedicated_quota missing cancel_reserve",
                            )
                        })?;
                    Some(RateQuotaSpec {
                        permits_per_sec: u32::try_from(pps).map_err(|_| {
                            DecodeError::new(origin, "venue/terms", "dedicated_quota pps overflow")
                        })?,
                        burst: u32::try_from(burst).map_err(|_| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "dedicated_quota burst overflow",
                            )
                        })?,
                        cancel_reserve: u32::try_from(cancel_reserve).map_err(|_| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "dedicated_quota cancel_reserve overflow",
                            )
                        })?,
                    })
                }
            };
            let extract_symbols = symbol_extraction(origin, ep.get("extract_symbols"))?;
            let key_query = if let Some(query) = ep.get("key_query") {
                let invalid = || DecodeError::new(origin, "venue/terms", "invalid key query");
                let parameter = query["parameter"].as_str().ok_or_else(invalid)?;
                let batch_size = std::num::NonZeroUsize::try_from(
                    usize::try_from(query["batch_size"].as_u64().ok_or_else(invalid)?)
                        .map_err(|_| invalid())?,
                ).map_err(|_| invalid())?;
                let repeat_parameter = match query.get("repeat_parameter") {
                    None | Some(Value::Null) => false,
                    Some(Value::Bool(flag)) => *flag,
                    Some(_) => return Err(invalid()),
                };
                let item_path = matches!(pagination, PaginationSpec::Single)
                    && !repeat_parameter
                    && batch_size.get() == 1
                    && path.rsplit_once('/').is_some_and(|(_, segment)| segment == format!("{{{parameter}}}"));
                let repeat_single = matches!(pagination, PaginationSpec::Single) && repeat_parameter;
                let page_query = matches!(pagination, PaginationSpec::Cursor {
                    stamp_complete: false, full_walk_once: false, ..
                });
                if parameter.is_empty() || !parameter.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
                    || require_auth || extract_wallet_uuids || extract_symbols.is_some()
                    || !(item_path || repeat_single || page_query)
                {
                    return Err(invalid());
                }
                let mut inputs = Vec::new();
                for input in query["inputs"].as_array().ok_or_else(invalid)? {
                    let source = input["channel"].as_str().ok_or_else(invalid)?;
                    let array = input["array"].as_str().ok_or_else(invalid)?;
                    let fields = match input.get("fields") {
                        None | Some(Value::Null) => Vec::new(),
                        Some(v) => parse_str_array(origin, "fields", Some(v))?,
                    };
                    let pair = match input.get("pair") {
                        None | Some(Value::Null) => None,
                        Some(p) => {
                            let nested_array = match p.get("nested_array") {
                                None | Some(Value::Null) => None,
                                Some(v) => {
                                    let s = v.as_str().filter(|s| !s.is_empty()).ok_or_else(invalid)?;
                                    Some(s.to_owned())
                                }
                            };
                            let object_path = parse_str_array(origin, "object_path", p.get("object_path"))?;
                            let prefix_field = p["prefix_field"].as_str().filter(|s| !s.is_empty()).ok_or_else(invalid)?;
                            let strip_prefix = p["strip_prefix"].as_str().ok_or_else(invalid)?;
                            let value_field = p["value_field"].as_str().filter(|s| !s.is_empty()).ok_or_else(invalid)?;
                            let separator = p["separator"].as_str().ok_or_else(invalid)?;
                            let exclude_prefixes = match p.get("exclude_prefixes") {
                                None | Some(Value::Null) => Vec::new(),
                                Some(v) => parse_str_array(origin, "exclude_prefixes", Some(v))?,
                            };
                            if object_path.is_empty() || object_path.iter().any(String::is_empty) {
                                return Err(invalid());
                            }
                            Some(view::terms::KeyPair {
                                nested_array,
                                object_path,
                                prefix_field: prefix_field.to_owned(),
                                strip_prefix: strip_prefix.to_owned(),
                                value_field: value_field.to_owned(),
                                separator: separator.to_owned(),
                                exclude_prefixes,
                            })
                        }
                    };
                    let has_source = rest_endpoints.iter().any(|p| {
                        p.channel == source
                            && p.every_n_cycles > 0
                            && ((every_n_cycles.is_multiple_of(p.every_n_cycles)
                                && phase_offset % p.every_n_cycles
                                    == p.phase_offset % p.every_n_cycles)
                                || (every_n_cycles > 0
                                    && p.every_n_cycles.is_multiple_of(every_n_cycles)
                                    && p.phase_offset % every_n_cycles
                                        == phase_offset % every_n_cycles))
                    });
                    if !has_source
                        || array.is_empty()
                        || (fields.is_empty() && pair.is_none())
                        || fields.iter().any(String::is_empty)
                    {
                        return Err(invalid());
                    }
                    inputs.push(view::terms::KeyRows {
                        channel: source.to_owned(),
                        array: array.to_owned(),
                        fields,
                        pair,
                    });
                }
                let lifecycle = if let Some(source) = query.get("lifecycle") {
                    use view::terms::LifecycleQuery;
                    if !inputs.is_empty()
                        || auth_only
                        || !matches!(priority, FeedPriority::LiveDiscovery)
                    {
                        return Err(invalid());
                    }
                    let lookup = if matches!(source.as_str(), Some("symbol" | "unlisted_symbol")) {
                        LifecycleQuery::Symbol { unlisted_only: source.as_str() == Some("unlisted_symbol") }
                    } else {
                        let fields = source.as_object().filter(|m| m.len() == 2).ok_or_else(invalid)?;
                        let name = |key: &str| {
                            fields.get(key).and_then(Value::as_str)
                                .filter(|s| !s.is_empty()).map(str::to_owned).ok_or_else(invalid)
                        };
                        LifecycleQuery::Parent {
                            message: name("message")?,
                            field: name("parent")?,
                        }
                    };
                    if rest_endpoints
                        .iter()
                        .filter_map(|ep| ep.key_query.as_ref()?.lifecycle.as_ref())
                        .any(|other| other == &lookup)
                    {
                        return Err(invalid());
                    }
                    Some(lookup)
                } else {
                    if inputs.is_empty() {
                        return Err(invalid());
                    }
                    None
                };
                Some(view::terms::KeyQuery {
                    parameter: parameter.to_owned(),
                    batch_size,
                    repeat_parameter,
                    inputs,
                    lifecycle,
                })
            } else {
                None
            };
            let time_window = match ep.get("time_window") {
                None | Some(Value::Null) => None,
                Some(tw) => {
                    let parameter = tw
                        .get("parameter")
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty() && s.trim() == *s)
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "time_window parameter must be a non-empty query key",
                            )
                        })?;
                    let lookback_s = tw
                        .get("lookback_s")
                        .and_then(Value::as_u64)
                        .filter(|&v| v > 0)
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "time_window lookback_s must be > 0",
                            )
                        })?;
                    let initial_lookback_s = match tw.get("initial_lookback_s") {
                        None | Some(Value::Null) => None,
                        Some(v) => Some(v.as_u64().filter(|&n| n > 0).ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "time_window initial_lookback_s must be > 0",
                            )
                        })?),
                    };
                    Some(view::TimeWindowQuery {
                        parameter: parameter.to_owned(),
                        lookback_s,
                        initial_lookback_s,
                    })
                }
            };
            let enabled = match ep.get("enabled") {
                None => true,
                Some(Value::Bool(flag)) => *flag,
                Some(_) => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        "rest_endpoint enabled must be a boolean",
                    ));
                }
            };
            let every_n_cycles = if enabled { every_n_cycles } else { 0 };
            rest_endpoints.push(RestEndpointSpec {
                channel,
                path,
                key_query,
                time_window,
                host_kind,
                require_auth,
                auth_only,
                priority,
                pagination,
                every_n_cycles,
                phase_offset,
                accept_statuses,
                extract_governing_urls,
                extract_symbols,
                extract_wallet_uuids,
                live_rate_limit_path,
                live_rate_limit_divisor,
                dedup_unchanged,
                dedicated_quota,
                states_whole_set,
            });
        }
    }

    let mut ws_streams = Vec::new();
    if let Some(arr) = obj.get("ws_streams").and_then(Value::as_array) {
        for ws in arr {
            let channel = ws
                .get("channel")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "ws_stream missing channel")
                })?
                .to_owned();
            let default_hosts = parse_str_array(origin, "default_hosts", ws.get("default_hosts"))?;
            let server_override_key = ws
                .get("server_override_key")
                .and_then(Value::as_str)
                .map(str::to_owned);
            let path = ws
                .get("path")
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(origin, "venue/terms", "ws_stream missing path"))?
                .to_owned();
            let subprotocol = match ws.get("subprotocol") {
                None | Some(Value::Null) => None,
                Some(Value::String(s)) if !s.is_empty() => Some(s.clone()),
                Some(_) => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        "ws_stream subprotocol must be non-empty string or null",
                    ))
                }
            };
            let auth_mode = match ws.get("auth_mode").and_then(Value::as_str) {
                None | Some("none") => WsAuthMode::None,
                Some("optional_header") => WsAuthMode::OptionalHeader,
                Some("required_header") => WsAuthMode::RequiredHeader,
                Some("per_message_jwt") => WsAuthMode::PerMessageJwt,
                Some("required_per_message_jwt") => WsAuthMode::RequiredPerMessageJwt,
                Some(other) => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        format!("unsupported ws auth_mode {other:?}"),
                    ))
                }
            };
            let shards = match ws.get("shards").and_then(Value::as_u64) {
                Some(n) if n > 0 => usize::try_from(n)
                    .map_err(|_| DecodeError::new(origin, "venue/terms", "ws shards overflow"))?,
                None => 1,
                Some(_) => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        "ws shards must be > 0",
                    ))
                }
            };
            let chunk_size = match ws.get("chunk_size").and_then(Value::as_u64) {
                Some(n) if n > 0 => usize::try_from(n).map_err(|_| {
                    DecodeError::new(origin, "venue/terms", "ws chunk_size overflow")
                })?,
                None => 100,
                Some(_) => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        "ws chunk_size must be > 0",
                    ))
                }
            };
            let max_symbols_per_connection =
                match ws.get("max_symbols_per_connection").and_then(Value::as_u64) {
                    Some(n) if n > 0 => Some(usize::try_from(n).map_err(|_| {
                        DecodeError::new(
                            origin,
                            "venue/terms",
                            "ws max_symbols_per_connection overflow",
                        )
                    })?),
                    None => None,
                    Some(_) => {
                        return Err(DecodeError::new(
                            origin,
                            "venue/terms",
                            "ws max_symbols_per_connection must be > 0",
                        ))
                    }
                };
            let max_subs_per_connection = match ws
                .get("max_subs_per_connection")
                .and_then(Value::as_u64)
            {
                Some(n) if n > 0 => Some(usize::try_from(n).map_err(|_| {
                    DecodeError::new(origin, "venue/terms", "ws max_subs_per_connection overflow")
                })?),
                None => None,
                Some(_) => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        "ws max_subs_per_connection must be > 0",
                    ))
                }
            };
            let subscribe = ws_subscribe(origin, ws.get("subscribe"))?;
            let uses_discovered_symbols =
                ws.get("uses_discovered_symbols").and_then(Value::as_bool) == Some(true);
            let wait_for_symbols =
                ws.get("wait_for_symbols").and_then(Value::as_bool) == Some(true);
            let symbols_expiring_within_secs = match ws.get("symbols_expiring_within_secs") {
                None => None,
                Some(stated) => Some(stated.as_u64().filter(|secs| *secs > 0).ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "ws symbols_expiring_within_secs is a count of seconds")
                })?),
            };
            let symbol_source = match ws.get("symbol_source") {
                None => None,
                Some(source) => {
                    let invalid = || DecodeError::new(origin, "venue/terms", "invalid socket symbol source");
                    let channels = parse_str_array(origin, "channels", source.get("channels"))?;
                    let extract = symbol_extraction(origin, source.get("extract_symbols"))?.ok_or_else(invalid)?;
                    let mut seen = std::collections::BTreeSet::new();
                    if !uses_discovered_symbols || subscribe.symbols.is_empty() || channels.is_empty()
                        || source.as_object().map(|fields| fields.len()) != Some(2)
                        || channels.iter().any(|name| !seen.insert(name)
                            || !rest_endpoints.iter().any(|ep| &ep.channel == name && !ep.require_auth))
                    {
                        return Err(invalid());
                    }
                    Some((channels, extract))
                }
            };
            let enabled = match ws.get("enabled") {
                None => true,
                Some(Value::Bool(flag)) => *flag,
                Some(_) => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        "ws_stream enabled must be a boolean",
                    ));
                }
            };
            let shards = if enabled { shards } else { 0 };
            ws_streams.push(WsStreamSpec {
                symbol_source,
                channel,
                default_hosts,
                server_override_key,
                path,
                subprotocol,
                auth_mode,
                shards,
                chunk_size,
                max_symbols_per_connection,
                max_subs_per_connection,
                subscribe,
                symbols_expiring_within_secs,
                uses_discovered_symbols,
                wait_for_symbols,
            });
        }
    }

    let brokerage_session = match obj.get("brokerage_session") {
        None | Some(Value::Null) => None,
        Some(bs) => {
            let channel = bs
                .get("channel")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "brokerage_session missing channel")
                })?
                .to_owned();
            let max_depth_subs = usize::try_from(
                bs.get("max_depth_subs")
                    .and_then(Value::as_u64)
                    .ok_or_else(|| {
                        DecodeError::new(
                            origin,
                            "venue/terms",
                            "brokerage_session missing max_depth_subs",
                        )
                    })?,
            )
            .map_err(|_| DecodeError::new(origin, "venue/terms", "max_depth_subs overflow"))?;
            let max_top_subs =
                usize::try_from(bs.get("max_top_subs").and_then(Value::as_u64).ok_or_else(
                    || {
                        DecodeError::new(
                            origin,
                            "venue/terms",
                            "brokerage_session missing max_top_subs",
                        )
                    },
                )?)
                .map_err(|_| DecodeError::new(origin, "venue/terms", "max_top_subs overflow"))?;
            let market_data_type = u8::try_from(
                bs.get("market_data_type")
                    .and_then(Value::as_u64)
                    .ok_or_else(|| {
                        DecodeError::new(
                            origin,
                            "venue/terms",
                            "brokerage_session missing market_data_type",
                        )
                    })?,
            )
            .map_err(|_| DecodeError::new(origin, "venue/terms", "market_data_type overflow"))?;
            let account_summary_tags = bs
                .get("account_summary_tags")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(
                        origin,
                        "venue/terms",
                        "brokerage_session missing account_summary_tags",
                    )
                })?
                .to_owned();
            let execution_lookback_days = i32::try_from(
                bs.get("execution_lookback_days")
                    .and_then(Value::as_i64)
                    .ok_or_else(|| {
                        DecodeError::new(
                            origin,
                            "venue/terms",
                            "brokerage_session missing execution_lookback_days",
                        )
                    })?,
            )
            .map_err(|_| {
                DecodeError::new(origin, "venue/terms", "execution_lookback_days overflow")
            })?;
            let refresh_interval_secs = bs
                .get("refresh_interval_secs")
                .and_then(Value::as_u64)
                .ok_or_else(|| {
                    DecodeError::new(
                        origin,
                        "venue/terms",
                        "brokerage_session missing refresh_interval_secs",
                    )
                })?;
            let mut discovery_queries = Vec::new();
            if let Some(q_arr) = bs.get("discovery_queries").and_then(Value::as_array) {
                for q in q_arr {
                    discovery_queries.push(ContractDiscoveryQuery {
                        symbol: q
                            .get("symbol")
                            .and_then(Value::as_str)
                            .ok_or_else(|| {
                                DecodeError::new(
                                    origin,
                                    "venue/terms",
                                    "discovery_query missing symbol",
                                )
                            })?
                            .to_owned(),
                        sec_type: q
                            .get("sec_type")
                            .and_then(Value::as_str)
                            .ok_or_else(|| {
                                DecodeError::new(
                                    origin,
                                    "venue/terms",
                                    "discovery_query missing sec_type",
                                )
                            })?
                            .to_owned(),
                        exchange: q
                            .get("exchange")
                            .and_then(Value::as_str)
                            .ok_or_else(|| {
                                DecodeError::new(
                                    origin,
                                    "venue/terms",
                                    "discovery_query missing exchange",
                                )
                            })?
                            .to_owned(),
                        currency: q
                            .get("currency")
                            .and_then(Value::as_str)
                            .ok_or_else(|| {
                                DecodeError::new(
                                    origin,
                                    "venue/terms",
                                    "discovery_query missing currency",
                                )
                            })?
                            .to_owned(),
                        right: q.get("right").and_then(Value::as_str).map(str::to_owned),
                        expand_options: q.get("expand_options").and_then(Value::as_bool)
                            == Some(true),
                        canonical_suffix_filter: q
                            .get("canonical_suffix_filter")
                            .and_then(Value::as_str)
                            .map(str::to_owned),
                        subscribe_depth: q.get("subscribe_depth").and_then(Value::as_bool)
                            == Some(true),
                        subscribe_top: q.get("subscribe_top").and_then(Value::as_bool)
                            == Some(true),
                        whatif_preview: q.get("whatif_preview").and_then(Value::as_bool)
                            == Some(true),
                        whatif_bag_spread: q.get("whatif_bag_spread").and_then(Value::as_bool)
                            == Some(true),
                    });
                }
            }
            Some(BrokerageSessionSpec {
                channel,
                max_depth_subs,
                max_top_subs,
                market_data_type,
                account_summary_tags,
                execution_lookback_days,
                refresh_interval_secs,
                discovery_queries,
            })
        }
    };

    let mut governing_roots = Vec::new();
    match obj.get("governing_roots") {
        None | Some(Value::Null) => {}
        Some(Value::Array(roots_arr)) => {
            for r in roots_arr {
                let name = r
                    .get("name")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| {
                        DecodeError::new(
                            origin,
                            "venue/terms",
                            "governing_root missing non-empty name",
                        )
                    })?
                    .to_owned();
                let every_n_cycles = r
                    .get("every_n_cycles")
                    .and_then(Value::as_u64)
                    .filter(|&v| v >= 1)
                    .ok_or_else(|| {
                        DecodeError::new(
                            origin,
                            "venue/terms",
                            format!("governing_root {name}: missing every_n_cycles >= 1"),
                        )
                    })?;
                let min_interval_ms = r
                    .get("min_interval_ms")
                    .and_then(Value::as_u64)
                    .ok_or_else(|| {
                        DecodeError::new(
                            origin,
                            "venue/terms",
                            format!("governing_root {name}: missing min_interval_ms"),
                        )
                    })?;
                let kind_str = r
                    .get("kind")
                    .and_then(Value::as_str)
                    .ok_or_else(|| {
                        DecodeError::new(
                            origin,
                            "venue/terms",
                            format!("governing_root {name}: missing kind"),
                        )
                    })?;
                let kind = match kind_str {
                    "daily_documents" => {
                        let bad = || DecodeError::new(origin, "venue/terms", format!("invalid calendar root {name}"));
                        let url_template = r.get("url_template").and_then(Value::as_str).ok_or_else(bad)?;
                        let Some(("https", address)) = url_template.split_once("://") else {return Err(bad());};
                        let (host, path) = address.split_once('/').ok_or_else(bad)?;
                        let (prefix, suffix) = path.split_once("{date}").ok_or_else(bad)?;
                        let hostname = match host.split_once(':') {
                            Some((h, p)) if matches!(p.parse::<u16>(), Ok(1..)) => h,
                            Some(_) => return Err(bad()),
                            None => host,
                        };
                        if hostname.split('.').any(|label| label.is_empty() || label.len() > 63
                            || !label.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
                            || label.as_bytes().first() == Some(&b'-') || label.as_bytes().last() == Some(&b'-'))
                            || prefix.bytes().chain(suffix.bytes()).any(|b| !b.is_ascii_graphic()
                                || matches!(b, b'{' | b'}' | b'#' | b'\\')) {
                            return Err(bad());
                        }
                        GoverningRootKind::DailyDocuments {
                            url_template: url_template.into(),
                            first_unix_day: r.get("first_unix_day").and_then(Value::as_u64).ok_or_else(bad)?,
                        }
                    }
                    "json_index" => {
                        let field = |key: &str, prefix: &str| {
                            r.get(key).and_then(Value::as_str)
                                .filter(|s| s.len() > prefix.len() && s.as_bytes().get(..prefix.len()) == Some(prefix.as_bytes())
                                    && !s.chars().any(char::is_control))
                                .map(str::to_owned)
                                .ok_or_else(|| DecodeError::new(origin, "venue/terms", format!("invalid {key} for {name}")))
                        };
                        GoverningRootKind::JsonIndex {
                            index_url: field("index_url", "https://")?,
                            entries: field("entries", "/")?,
                            link: field("link", "/")?,
                            document_prefix: field("document_prefix", "https://")?,
                            continuation: r.get("continuation").map(|_| field("continuation", "/")).transpose()?,
                        }
                    }
                    "s3_list_v2" => {
                        let bucket_host = r
                            .get("bucket_host")
                            .and_then(Value::as_str)
                            .filter(|s| !s.is_empty())
                            .ok_or_else(|| {
                                DecodeError::new(
                                    origin,
                                    "venue/terms",
                                    format!("governing_root {name}: s3_list_v2 missing bucket_host"),
                                )
                            })?
                            .to_owned();
                        let prefix = match r.get("prefix") {
                            None | Some(Value::Null) => String::new(),
                            Some(Value::String(s)) => s.clone(),
                            Some(_) => {
                                return Err(DecodeError::new(
                                    origin,
                                    "venue/terms",
                                    format!("governing_root {name}: prefix must be string"),
                                ))
                            }
                        };
                        let allowed_suffixes = match r.get("allowed_suffixes") {
                            None | Some(Value::Null) => Vec::new(),
                            Some(v) => parse_str_array(origin, "allowed_suffixes", Some(v))?,
                        };
                        GoverningRootKind::S3ListV2 {
                            bucket_host,
                            prefix,
                            allowed_suffixes,
                        }
                    }
                    "html_index" => {
                        let index_url = r
                            .get("index_url")
                            .and_then(Value::as_str)
                            .filter(|s| match s.split_once("://") {
                                Some(("https", rest)) => !rest.is_empty(),
                                _ => false,
                            })
                            .ok_or_else(|| {
                                DecodeError::new(
                                    origin,
                                    "venue/terms",
                                    format!(
                                        "governing_root {name}: html_index missing https:// index_url"
                                    ),
                                )
                            })?
                            .to_owned();
                        let allowed_hosts =
                            parse_str_array(origin, "allowed_hosts", r.get("allowed_hosts"))?;
                        if allowed_hosts.is_empty() {
                            return Err(DecodeError::new(
                                origin,
                                "venue/terms",
                                format!("governing_root {name}: allowed_hosts must be non-empty"),
                            ));
                        }
                        let allowed_path_prefixes = parse_str_array(
                            origin,
                            "allowed_path_prefixes",
                            r.get("allowed_path_prefixes"),
                        )?;
                        if allowed_path_prefixes.is_empty()
                            || allowed_path_prefixes
                                .iter()
                                .any(|p| p.as_bytes().first() != Some(&b'/'))
                        {
                            return Err(DecodeError::new(
                                origin,
                                "venue/terms",
                                format!(
                                    "governing_root {name}: allowed_path_prefixes must be non-empty '/' paths"
                                ),
                            ));
                        }
                        let attachment_path_prefixes = match r.get("attachment_path_prefixes") {
                            None | Some(Value::Null) => Vec::new(),
                            Some(v) => {
                                let arr = parse_str_array(origin, "attachment_path_prefixes", Some(v))?;
                                if arr.iter().any(|p| p.as_bytes().first() != Some(&b'/')) {
                                    return Err(DecodeError::new(
                                        origin,
                                        "venue/terms",
                                        format!(
                                            "governing_root {name}: attachment_path_prefixes must start with '/'"
                                        ),
                                    ));
                                }
                                arr
                            }
                        };
                        let max_depth = u8::try_from(
                            r.get("max_depth").and_then(Value::as_u64).ok_or_else(|| {
                                DecodeError::new(
                                    origin,
                                    "venue/terms",
                                    format!("governing_root {name}: html_index missing max_depth"),
                                )
                            })?,
                        )
                        .map_err(|_| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                format!("governing_root {name}: max_depth overflow"),
                            )
                        })?;
                        GoverningRootKind::HtmlIndex {
                            index_url,
                            allowed_hosts,
                            allowed_path_prefixes,
                            attachment_path_prefixes,
                            max_depth,
                        }
                    }
                    other => {
                        return Err(DecodeError::new(
                            origin,
                            "venue/terms",
                            format!("governing_root {name}: unsupported kind {other:?}"),
                        ))
                    }
                };
                governing_roots.push(GoverningRootSpec {
                    name,
                    kind,
                    every_n_cycles,
                    min_interval_ms,
                });
            }
        }
        Some(_) => {
            return Err(DecodeError::new(
                origin,
                "venue/terms",
                "governing_roots must be array",
            ))
        }
    }

    let mut ntp_servers = Vec::new();
    match obj.get("ntp_servers") {
        None | Some(Value::Null) => {}
        Some(Value::Array(servers)) => {
            for server in servers {
                let text = |field: &str| {
                    server
                        .get(field)
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                        .map(str::to_owned)
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                format!("ntp_server missing {field}"),
                            )
                        })
                };
                ntp_servers.push(NtpServerSpec {
                    channel: text("channel")?,
                    host: text("host")?,
                });
            }
        }
        Some(_) => {
            return Err(DecodeError::new(
                origin,
                "venue/terms",
                "ntp_servers must be array",
            ))
        }
    }

    let unauthenticated_ws_messages_per_sec=obj.get("unauthenticated_ws_messages_per_sec").map(|v| {
        let n=v.as_u64().filter(|n|*n>0).ok_or_else(||DecodeError::new(origin,"venue/terms","invalid WS message quota"))?;
        u32::try_from(n).map_err(|_|DecodeError::new(origin,"venue/terms","WS message quota overflow"))
    }).transpose()?;
    Ok(FeedManifestSpec {
        unauthenticated_ws_messages_per_sec,
        rest_host,
        public_rest_host,
        poll_interval_secs,
        rest_endpoints,
        ws_streams,
        brokerage_session,
        governing_roots,
        ntp_servers,
    })
}

/// Decode one venue term JSON file (`rows/sources/<origin>.json`) into canonical
/// [`Event::VenueTermDeclared`] events.
pub fn decode_venue_terms(bytes: &[u8]) -> Result<Vec<Event>, DecodeError> {
    let val: Value = serde_json::from_slice(bytes)
        .map_err(|err| DecodeError::new("terms", "venue/terms", format!("json: {err}")))?;
    let version = val
        .get("schema_version")
        .and_then(Value::as_u64)
        .ok_or_else(|| DecodeError::new("terms", "venue/terms", "missing schema_version"))?;
    if version != 1 {
        return Err(DecodeError::new(
            "terms",
            "venue/terms",
            format!("unsupported schema_version {version}"),
        ));
    }
    let origin = val
        .get("origin")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new("terms", "venue/terms", "missing origin"))?;
    let terms = val
        .get("terms")
        .and_then(Value::as_array)
        .ok_or_else(|| DecodeError::new(origin, "venue/terms", "missing terms array"))?;

    let mut events = Vec::with_capacity(terms.len());
    for t in terms {
        let id = t
            .get("id")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(origin, "venue/terms", "term missing id"))?;
        if id.is_empty() {
            return Err(DecodeError::new(origin, "venue/terms", "empty term id"));
        }
        let effective_from = match t.get("effective_from") {
            None | Some(Value::Null) => None,
            Some(Value::String(s)) => Some(parse_rfc3339(origin, s).ok_or_else(|| {
                DecodeError::new(
                    origin,
                    "venue/terms",
                    format!("{id}: invalid effective_from {s:?}"),
                )
            })?),
            Some(_) => {
                return Err(DecodeError::new(
                    origin,
                    "venue/terms",
                    format!("{id}: effective_from must be RFC3339 string or null"),
                ))
            }
        };
        let effective_until = match t.get("effective_until") {
            None | Some(Value::Null) => None,
            Some(Value::String(s)) => Some(parse_rfc3339(origin, s).ok_or_else(|| {
                DecodeError::new(
                    origin,
                    "venue/terms",
                    format!("{id}: invalid effective_until {s:?}"),
                )
            })?),
            Some(_) => {
                return Err(DecodeError::new(
                    origin,
                    "venue/terms",
                    format!("{id}: effective_until must be RFC3339 string or null"),
                ))
            }
        };
        let prov_arr = t
            .get("provenance")
            .and_then(Value::as_array)
            .ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", format!("{id}: missing provenance"))
            })?;
        if prov_arr.is_empty() {
            return Err(DecodeError::new(
                origin,
                "venue/terms",
                format!("{id}: provenance must be non-empty"),
            ));
        }
        let mut provenance = Vec::with_capacity(prov_arr.len());
        for c in prov_arr {
            provenance.push(citation(origin, id, c)?);
        }
        let why = t
            .get("why")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(origin, "venue/terms", format!("{id}: missing why")))?;
        let scope = parse_scope(
            origin,
            t.get("scope").ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", format!("{id}: missing scope"))
            })?,
        )?;
        let rule = parse_rule(
            origin,
            t.get("rule").ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", format!("{id}: missing rule"))
            })?,
        )?;
        events.push(Event::VenueTermDeclared(VenueTermRecord {
            id: id.to_owned(),
            origin: origin.to_owned(),
            effective_from,
            effective_until,
            provenance,
            why: why.to_owned(),
            scope,
            rule,
        }));
    }
    Ok(events)
}

/// The venue terms this build's declarations state (`rows/sources`, compiled in), in the order
/// of their files: what a test or fixture puts in a view to stand for the build's declarations.
/// A tape is read by the terms it recorded.
pub fn declared_terms() -> Result<&'static [Event], DecodeError> {
    static TERMS: std::sync::OnceLock<Result<Vec<Event>, DecodeError>> = std::sync::OnceLock::new();
    TERMS
        .get_or_init(|| {
            let mut events = Vec::new();
            for (_, payload) in crate::codecs::SOURCES {
                events.extend(decode_venue_terms(payload)?);
            }
            Ok(events)
        })
        .as_ref()
        .map(Vec::as_slice)
        .map_err(Clone::clone)
}

/// Load and decode one venue term JSON file from disk.
pub fn load_venue_terms_file(path: &Path) -> Result<Vec<Event>, DecodeError> {
    let bytes = fs::read(path).map_err(|err| {
        DecodeError::new(
            "terms",
            "venue/terms",
            format!("read {}: {err}", path.display()),
        )
    })?;
    decode_venue_terms(&bytes)
}

/// Load and decode every `*.json` file under `dir` in deterministic filename order.
pub fn load_venue_terms_dir(dir: &Path) -> Result<Vec<Event>, DecodeError> {
    let entries = fs::read_dir(dir).map_err(|err| {
        DecodeError::new(
            "terms",
            "venue/terms",
            format!("read_dir {}: {err}", dir.display()),
        )
    })?;
    let mut paths: Vec<PathBuf> = Vec::new();
    for entry in entries {
        let entry = entry
            .map_err(|err| DecodeError::new("terms", "venue/terms", format!("dir entry: {err}")))?;
        let path = entry.path();
        if path.extension().and_then(|e| e.to_str()) == Some("json") {
            paths.push(path);
        }
    }
    paths.sort();
    let mut all = Vec::new();
    for path in paths {
        let mut evs = load_venue_terms_file(&path)?;
        all.append(&mut evs);
    }
    Ok(all)
}

/// Locate the workspace `rows/sources` directory (`SEMARB_SOURCES_DIR` first, else walking up from
/// `current_dir` / `CARGO_MANIFEST_DIR`).
pub fn locate_sources_dir() -> Option<PathBuf> {
    if let Ok(env_dir) = std::env::var("SEMARB_SOURCES_DIR") {
        let p = PathBuf::from(env_dir);
        if p.is_dir() {
            return Some(p);
        }
    }
    if let Ok(cwd) = std::env::current_dir() {
        let mut cur = Some(cwd.as_path());
        while let Some(dir) = cur {
            let cand = dir.join("rows/sources");
            if cand.is_dir() {
                return Some(cand);
            }
            cur = dir.parent();
        }
    }
    if let Ok(exe) = std::env::current_exe() {
        let mut cur = exe.parent();
        while let Some(dir) = cur {
            let cand = dir.join("rows/sources");
            if cand.is_dir() {
                return Some(cand);
            }
            cur = dir.parent();
        }
    }
    let manifest_rel = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    if manifest_rel.is_dir() {
        return Some(manifest_rel);
    }
    None
}

#[test]
fn embedded_declarations_match_the_checkout_running_cargo_test() {
    // Cargo runs tests in the package directory, even when the target came from another checkout.
    let dir = Path::new("../../rows/sources");
    let mut paths = fs::read_dir(dir).unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "json"))
        .collect::<Vec<_>>();
    paths.sort();
    assert_eq!(paths.len(), crate::codecs::SOURCES.len());
    for (path, &(name, bytes)) in paths.iter().zip(crate::codecs::SOURCES) {
        assert_eq!(path.file_name().unwrap(), name);
        assert!(fs::read(path).unwrap() == bytes, "embedded declaration differs from {}", path.display());
    }
    declared_terms().expect("embedded terms must decode");
}

#[test]
fn quote_mandate_is_independent_of_the_wire_key() {
    use view::encoding::Encoded as _;
    for name in ["kalshi", "polymarket-us"] {
        let path = locate_sources_dir().expect("source rows").join(format!("{name}.json"));
        let mut row: Value = serde_json::from_slice(&std::fs::read(path).expect("source")).expect("row");
        let quote = row["terms"].as_array_mut().expect("terms").iter_mut()
            .filter_map(|term| term.pointer_mut("/rule/endpoints")?.as_array_mut())
            .flatten()
            .find_map(|endpoint| endpoint.get_mut("quote"))
            .expect("published quote form");
        let optional = quote_form(name, quote).expect("mapped field");
        assert!(!optional.requires_post_only);
        quote["requires_post_only"] = Value::Bool(true);
        let required = quote_form(name, quote).expect("mandatory instruction");
        assert!(required.requires_post_only);
        assert_eq!(optional.post_only, required.post_only);
        let mut before = Vec::new();
        let mut after = Vec::new();
        optional.encode(&mut before);
        required.encode(&mut after);
        assert_ne!(before, after);
        quote["requires_post_only"] = Value::String("true".into());
        assert!(quote_form(name, quote).is_err());
        quote.as_object_mut().expect("mapping").remove("requires_post_only");
        assert!(quote_form(name, quote).is_err());
    }
}

#[cfg(test)]
mod composite_fee_tests {
    use super::*;
    use exact::decimal::{read as read_decimal, Exponents};
    use exact::funding::{spot_fill_fee, spot_reserve, OrderSpec};
    use exact::num::PosQ;
    use exact::opt::Opt;
    use exact::schema::Side;
    use serde_json::json;
    use view::terms::{instantiate_fee_schedule, OrderFeeFoldSpec, RateSource};

    fn dec(s: &str) -> Q {
        read_decimal(s.as_bytes(), Exponents::None).expect("decimal")
    }

    fn pos(s: &str) -> PosQ {
        match dec(s) {
            Q::Of { sign: Sign::Pos, size } => size,
            Q::Zero | Q::Of { sign: Sign::Neg, .. } => panic!("expected positive decimal {s}"),
        }
    }

    #[test]
    fn sum_fee_formula_decodes_instantiates_and_matches_coinbase_cde_cost_plus_components() {
        let rule_json = json!({
            "kind": "fee_formula",
            "formula": "sum",
            "parts": [
                {
                    "formula": "notional",
                    "rate": { "source": "account_param", "param": "taker_fee_rate" },
                    "rounding": "up",
                    "quantum": "0.0001"
                },
                {
                    "formula": "per_contract",
                    "rate": { "source": "const", "value": "0.10" },
                    "rounding": "up",
                    "quantum": "0.01"
                },
                {
                    "formula": "per_contract",
                    "rate": { "source": "const", "value": "0.01" },
                    "rounding": "up",
                    "quantum": "0.01"
                }
            ],
            "rounding": { "mode": "half_even", "quantum": "0.01" }
        });
        let VenueTermRule::FeeFormula(spec) = parse_rule("coinbase", &rule_json).expect("decode")
        else {
            panic!("expected FeeFormula");
        };
        let cent = pos("0.01");
        let inst = instantiate_fee_schedule(
            &spec,
            &OrderFeeFoldSpec::PerFill,
            &cent,
            None,
            &|src| match src {
                RateSource::Const(q) => Ok(q.clone()),
                RateSource::AccountParam(name) if name == "taker_fee_rate" => Ok(dec("0.001")),
                RateSource::ListingParam(_)
                | RateSource::ListingParamScaled { .. }
                | RateSource::AccountListingParam { .. } | RateSource::AccountParam(_) => Err("unexpected_rate_source"),
            },
        )
        .expect("instantiate composite schedule");

        // SHB-24DEC26-CDE: 1 contract, contract_size=10000, price=$0.00321 ($32.10 notional):
        // client 0.1% ($0.0321) + venue $0.10 + clearing $0.01 = $0.1421 -> HalfEven $0.01 = $0.14.
        let Opt::Some { value: fee_1 } = spot_fill_fee(
            &inst.schedule,
            &dec("1"),
            &dec("10000"),
            &dec("0.00321"),
        ) else {
            panic!("spot_fill_fee must succeed");
        };
        assert!(fee_1 == dec("0.14"), "expected $0.14 composite CDE fee");

        // Custody reserve conservatively rounds Up ($0.15) on 1-contract buy at $0.00321:
        // $32.10 principal + $0.15 worst-case fee = $32.25.
        let order = OrderSpec {
            side: Side::Buy,
            quantity: dec("1"),
            limit: dec("0.00321"),
            least_fill: pos("1"),
            price_tick: pos("0.00001"),
        };
        let Opt::Some { value: res } = spot_reserve(
            &order,
            &dec("10000"),
            &[inst.schedule],
            &cent,
            &Opt::None,
            false,
        ) else {
            panic!("spot_reserve must succeed");
        };
        assert!(res.quote == dec("32.25"), "expected $32.25 composite CDE reserve");
    }

    #[test]
    fn sum_fee_formula_rejects_empty_parts_and_nested_sums() {
        let empty = json!({
            "kind": "fee_formula",
            "formula": "sum",
            "parts": []
        });
        assert!(parse_rule("coinbase", &empty).is_err());

        let nested = json!({
            "kind": "fee_formula",
            "formula": "sum",
            "parts": [
                {
                    "formula": "sum",
                    "parts": [{ "formula": "zero" }]
                }
            ]
        });
        assert!(parse_rule("coinbase", &nested).is_err());
    }

    #[test]
    fn linked_key_query_accepts_parent_multiple_and_rejects_misaligned_cycles() {
        let manifest_with = |child_every: u64| {
            json!({
                "kind": "feed_manifest",
                "rest_host": "api.example.com",
                "poll_interval_secs": 30,
                "rest_endpoints": [
                    {
                        "channel": "rest/slow_parent",
                        "path": "/v1/parent",
                        "priority": "history_backfill",
                        "pagination": { "kind": "cursor", "cursor_param": "cursor", "cursor_field": "cursor", "limit": 100, "full_walk_once": false, "stamp_complete": false },
                        "every_n_cycles": 20,
                        "phase_offset": 0
                    },
                    {
                        "channel": "rest/child_lookup",
                        "path": "/v1/child",
                        "priority": "live_discovery",
                        "key_query": {
                            "parameter": "ids",
                            "batch_size": 50,
                            "inputs": [
                                { "channel": "rest/slow_parent", "array": "items", "fields": ["parent_id"] }
                            ]
                        },
                        "pagination": { "kind": "cursor", "cursor_param": "cursor", "cursor_field": "cursor", "limit": 100, "full_walk_once": false, "stamp_complete": false },
                        "every_n_cycles": child_every,
                        "phase_offset": 0
                    }
                ],
                "ws_streams": []
            })
        };
        // Positive: every-cycle child (1) runs on every cycle of a 20-cycle parent.
        assert!(parse_rule("example", &manifest_with(1)).is_ok());
        // Positive: 40-cycle child aligns with every second run of a 20-cycle parent.
        assert!(parse_rule("example", &manifest_with(40)).is_ok());
        // Adversarial: 3-cycle child does not divide or multiply 20-cycle parent.
        assert!(parse_rule("example", &manifest_with(3)).is_err());
    }
}
