//! Import original capture receipts without inventing historical outgoing tape frames.
//! A receipt retains the original manifest and response bytes. Its tape cut is the later
//! acquisition cut; the native observation keeps the producer's original fetched-at time.

use std::path::{Component, Path};

use codec::DecodeError;
use exact::name::{Agreement, Quantity, Scoped, Source};
use exact::num::{Int, Mag, Sign};
use exact::schema::{Param, ParamValue};
use serde_json::{Value, json};
use tape::record::{Direction, Envelope, Record};
use view::{Event, PaginationSpec, RetainedSourceDocument, View};

fn error(detail: impl Into<String>) -> DecodeError {
    DecodeError::new("capture", "archive/entry", detail)
}

/// Record selected endpoint streams from one actual producer manifest. The supplied map chooses
/// native channels, not amounts, history scope, or completion. All selected bytes are retained.
pub fn load_capture_manifest(
    path: &Path,
    origin: &str,
    account: &str,
    channels: &[(String, String)],
) -> Result<Vec<Record>, DecodeError> {
    load_capture_entries(path, origin, account, channels, None)
}

/// Select whole original response pages by their actual manifest indices. Selection is only
/// an acquisition choice; it does not assert complete history or alter the retained response.
pub fn load_capture_entries(
    path: &Path,
    origin: &str,
    account: &str,
    channels: &[(String, String)],
    selected_entries: Option<&[usize]>,
) -> Result<Vec<Record>, DecodeError> {
    let manifest_bytes =
        std::fs::read(path).map_err(|_| error("cannot read original capture manifest"))?;
    let manifest =
        String::from_utf8(manifest_bytes).map_err(|_| error("capture manifest is not UTF-8"))?;
    let value: Value =
        serde_json::from_str(&manifest).map_err(|_| error("invalid capture manifest JSON"))?;
    let entries = value
        .get("entries")
        .and_then(Value::as_array)
        .ok_or_else(|| error("manifest missing entries"))?;
    if let Some(selected) = selected_entries {
        let unique: std::collections::BTreeSet<_> = selected.iter().collect();
        if unique.len() != selected.len() || selected.iter().any(|index| *index >= entries.len()) {
            return Err(error(
                "selected original entry indices are duplicated or out of range",
            ));
        }
    }
    let parent = path
        .parent()
        .ok_or_else(|| error("manifest has no parent directory"))?;
    let mut records = Vec::new();
    for (index, entry) in entries.iter().enumerate() {
        if selected_entries.is_some_and(|selected| !selected.contains(&index)) {
            continue;
        }
        let target = entry
            .get("path")
            .and_then(Value::as_str)
            .ok_or_else(|| error("manifest entry missing path"))?;
        let selected: Vec<_> = channels.iter().filter(|(path, _)| path == target).collect();
        if selected.is_empty() {
            continue;
        }
        if selected.len() != 1 {
            return Err(error("ambiguous capture endpoint selection"));
        }
        let name = entry
            .get("file")
            .and_then(Value::as_str)
            .ok_or_else(|| error("manifest entry missing file"))?;
        let relative = Path::new(name);
        if relative
            .components()
            .any(|part| !matches!(part, Component::Normal(_)))
        {
            return Err(error(
                "manifest response path is not a relative captured file",
            ));
        }
        let stored = std::fs::read(parent.join(relative))
            .map_err(|_| error("missing original captured response"))?;
        let payload = match entry.get("storage_compression").and_then(Value::as_str) {
            None => stored,
            Some("zstd") => zstd::stream::decode_all(stored.as_slice())
                .map_err(|_| error("captured response compression or checksum failure"))?,
            Some(_) => return Err(error("unsupported captured response storage encoding")),
        };
        let payload =
            String::from_utf8(payload).map_err(|_| error("captured JSON response is not UTF-8"))?;
        records.push(Record::Frame {
            stream_id: 0,
            origin: "capture".to_owned(),
            channel: "archive/entry".to_owned(),
            account: account.to_owned(),
            direction: Direction::In,
            kind: 200,
            payload: serde_json::to_vec(&json!({
                "schema":1, "origin":origin, "channel":selected[0].1,
                "manifest":manifest, "entry_index":index, "response":payload,
            }))
            .map_err(|_| error("cannot encode retained capture receipt"))?,
        });
    }
    Ok(records)
}

pub(crate) struct ImportedObservation {
    pub native: Envelope,
    pub request: Option<Envelope>,
    pub manifest: RetainedSourceDocument,
    pub context: Vec<Event>,
}

/// Parse the original capture producer's UTC observation clock without substituting the
/// current import time. The complete original written receipt remains the source evidence.
pub fn observation_time_ns(text: &str) -> Result<u64, DecodeError> {
    let instant = codec::num::parse_rfc3339("capture-producer", text)
        .ok_or_else(|| error("invalid original observation time"))?;
    match instant.ticks_ns() {
        Int::Zero => Ok(0),
        Int::Of {
            sign: Sign::Pos,
            mag,
        } => match mag.clone().into_mag() {
            Mag::Small { value } => Ok(value),
            Mag::Wide { .. } => Err(error("original observation time exceeds tape clock range")),
        },
        Int::Of {
            sign: Sign::Neg, ..
        } => Err(error("original observation precedes tape clock epoch")),
    }
}

fn escape(value: &str) -> String {
    let mut out = String::new();
    for byte in value.bytes() {
        if byte.is_ascii_alphanumeric() || b"-._~".contains(&byte) {
            out.push(char::from(byte));
        } else {
            use std::fmt::Write;
            write!(&mut out, "%{byte:02X}").expect("write string");
        }
    }
    out
}

fn endpoint_path(target: &str) -> &str {
    match target.split_once('?') {
        Some((path, _)) => path,
        None => target,
    }
}

fn declared_query_matches(target: &str, entry: &Value) -> bool {
    let Some((_, query)) = target.split_once('?') else {
        return true;
    };
    let Some(params) = entry.get("params").and_then(Value::as_object) else {
        return false;
    };
    query.split('&').all(|field| {
        let Some((name, expected)) = field.split_once('=') else {
            return false;
        };
        match params.get(name) {
            Some(Value::String(value)) => value == expected,
            Some(Value::Number(value)) => value.to_string() == expected,
            Some(Value::Bool(value)) => {
                if *value {
                    expected == "true"
                } else {
                    expected == "false"
                }
            }
            Some(Value::Null | Value::Array(_) | Value::Object(_)) | None => false,
        }
    })
}

pub(crate) fn decode(
    env: &Envelope,
    view: &View,
) -> Result<Option<ImportedObservation>, DecodeError> {
    let Record::Frame {
        origin,
        channel,
        account,
        direction: Direction::In,
        payload,
        ..
    } = &env.record
    else {
        return Ok(None);
    };
    if origin != "capture" || channel != "archive/entry" {
        return Ok(None);
    }
    let value: Value =
        serde_json::from_slice(payload).map_err(|_| error("invalid capture receipt JSON"))?;
    if value["schema"] != 1 {
        return Err(error("unsupported capture receipt schema"));
    }
    let text = |key: &str| {
        value
            .get(key)
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .ok_or_else(|| error("capture receipt missing text field"))
    };
    let native_origin = text("origin")?;
    let native_channel = text("channel")?;
    let manifest_bytes = text("manifest")?.as_bytes();
    let manifest_value: Value =
        serde_json::from_slice(manifest_bytes).map_err(|_| error("invalid retained manifest"))?;
    if manifest_value
        .get("captured_by")
        .and_then(Value::as_str)
        .is_none_or(str::is_empty)
    {
        return Err(error("original capture producer is not recorded"));
    }
    let entries = manifest_value
        .get("entries")
        .and_then(Value::as_array)
        .ok_or_else(|| error("manifest missing entries"))?;
    let index = value
        .get("entry_index")
        .and_then(Value::as_u64)
        .ok_or_else(|| error("invalid manifest entry index"))?;
    let index =
        usize::try_from(index).map_err(|_| error("manifest index exceeds addressable entries"))?;
    let entry = entries
        .get(index)
        .ok_or_else(|| error("manifest entry index out of range"))?;
    if entry["method"] != "GET" {
        return Err(error(
            "capture import requires an original read-only GET receipt",
        ));
    }
    let path = entry
        .get("path")
        .and_then(Value::as_str)
        .filter(|p| p.as_bytes().first() == Some(&b'/') && !p.as_bytes().contains(&b'?'))
        .ok_or_else(|| error("invalid original endpoint path"))?;
    let status = entry
        .get("http_status")
        .and_then(Value::as_u64)
        .ok_or_else(|| error("invalid original HTTP status"))?;
    let status =
        u16::try_from(status).map_err(|_| error("original HTTP status exceeds protocol range"))?;
    if status != 200 {
        return Err(error("original capture response is not successful"));
    }
    let response = text("response")?.as_bytes();
    let response_len = u64::try_from(response.len())
        .map_err(|_| error("captured response exceeds addressable length"))?;
    if entry.get("bytes").and_then(Value::as_u64) != Some(response_len) {
        return Err(error(
            "captured response length disagrees with original manifest",
        ));
    }
    if let Some(stated) = entry.get("sha256") {
        let digest = String::from_utf8(view::source::sha256_digest(response).lower_hex())
            .expect("hex is UTF-8");
        if stated.as_str() != Some(&digest) {
            return Err(error(
                "captured response digest disagrees with original manifest",
            ));
        }
    }
    let observed = observation_time_ns(
        entry
            .get("fetched_at_utc")
            .and_then(Value::as_str)
            .ok_or_else(|| error("manifest missing original observation time"))?,
    )?;
    if observed > env.stamp.wall_ns {
        return Err(error(
            "capture observation is later than its recorded receipt",
        ));
    }
    let at = view::terms::utc_from_wall_ns(observed);
    let feed = view
        .feed_manifest(native_origin, &at)
        .ok_or_else(|| error("missing original source endpoint grammar"))?;
    let mut endpoints: Vec<_> = feed
        .rest_endpoints
        .iter()
        .filter(|endpoint| {
            endpoint.channel == native_channel && endpoint_path(&endpoint.path) == path
        })
        .collect();
    // A scheduler's optional query defaults are not the endpoint's identity. Distinct scoped
    // declarations sharing the same route still require their actual recorded query filters.
    if endpoints.len() > 1 {
        endpoints.retain(|endpoint| declared_query_matches(&endpoint.path, entry));
    }
    if endpoints.len() != 1 {
        return Err(error("capture path does not match one native endpoint"));
    }
    let digest = view::source::sha256_digest(manifest_bytes);
    let hex = String::from_utf8(digest.lower_hex()).expect("hex is UTF-8");
    let manifest = RetainedSourceDocument::from_bytes(
        Source::of(Scoped::of(b"capture-manifest", hex.as_bytes())),
        manifest_bytes.to_vec(),
    );
    let mut context = Vec::new();
    if let Some(spec) = &endpoints[0].term_revision_history {
        let params = entry
            .get("params")
            .and_then(Value::as_object)
            .ok_or_else(|| error("revision inventory missing original request parameters"))?;
        let exact_query = params.len() == spec.required_query.len()
            && spec
                .required_query
                .iter()
                .all(|(name, expected)| match params.get(name) {
                    Some(Value::String(value)) => value == expected,
                    Some(Value::Bool(value)) => {
                        if *value {
                            expected == "true"
                        } else {
                            expected == "false"
                        }
                    }
                    Some(Value::Number(value)) => value.to_string() == *expected,
                    Some(Value::Null | Value::Array(_) | Value::Object(_)) | None => false,
                });
        if exact_query {
            let mut declarations = view.venue_terms().values().filter(|declaration|
                declaration.origin == native_origin && view::terms::is_term_active_at(declaration, &at)
                    && matches!(&declaration.rule, view::VenueTermRule::FeedManifest(candidate) if candidate == feed));
            let declaration = declarations
                .next()
                .ok_or_else(|| error("missing revision inventory declaration"))?;
            if declarations.next().is_some()
                || view.retained_governing_source(declaration).is_none()
            {
                return Err(error(
                    "ambiguous or unretained complete revision inventory declaration",
                ));
            }
            let parameters: Vec<_> = spec
                .parameters
                .iter()
                .map(|name| {
                    Quantity::of(Scoped::of(
                        spec.parameter_registry.as_bytes(),
                        name.as_bytes(),
                    ))
                })
                .collect();
            let native = codec::decode_frame(native_origin, native_channel, account, 0, response)?;
            let mut revisions = Vec::new();
            let mut sources = vec![manifest.version().clone()];
            let mut seen = std::collections::BTreeSet::new();
            for event in native {
                match event {
                    Event::AgreementTermsRevision {
                        agreement,
                        revision,
                    } => {
                        if agreement.id().registry() != spec.agreement_registry.as_bytes()
                            || revision.params.len() != parameters.len()
                            || revision
                                .params
                                .iter()
                                .any(|parameter| !parameters.contains(&parameter.quantity))
                            || !seen.insert((
                                view::scoped_key(agreement.id()),
                                revision.record_id.clone(),
                            ))
                        {
                            return Err(error(
                                "revision inventory has conflicting or out-of-scope native entries",
                            ));
                        }
                        revisions.push(view::HistoricalTermRevision {
                            agreement,
                            record_id: revision.record_id,
                            effective_at: revision.effective_at,
                        });
                        if !sources.contains(&revision.source) {
                            sources.push(revision.source);
                        }
                    }
                    Event::SourceServed { source, digest, .. } => {
                        let version = exact::schema::SourceVersion { source, digest };
                        if !sources.contains(&version) {
                            sources.push(version);
                        }
                    }
                    Event::ListingDeclared { .. }
                    | Event::AgreementTerms { .. }
                    | Event::AgreementTermsObservation { .. }
                    | Event::AgreementTermsHistory(_)
                    | Event::VenueTermDeclared(_)
                    | Event::BookSnapshot { .. }
                    | Event::BookUpdates { .. }
                    | Event::TradePrint { .. }
                    | Event::RfqSignal { .. }
                    | Event::Determination { .. }
                    | Event::SettlementFinalized { .. }
                    | Event::StreamTick { .. }
                    | Event::OfficialRelease { .. }
                    | Event::LifecycleSignal { .. }
                    | Event::ClockReading { .. }
                    | Event::BalanceAttested { .. }
                    | Event::PositionAttested { .. }
                    | Event::CashPosting { .. }
                    | Event::AccountEvidence { .. }
                    | Event::AccountStatement { .. }
                    | Event::OrderInventory { .. }
                    | Event::PositionEvidence { .. }
                    | Event::HistoryWindow { .. }
                    | Event::Fill { .. }
                    | Event::OrderState { .. }
                    | Event::SourceUnavailable { .. }
                    | Event::Maintenance { .. }
                    | Event::WordStated { .. }
                    | Event::OrderSubmitted { .. }
                    | Event::OrderDispatched { .. }
                    | Event::ForecastIssued { .. } => {
                        return Err(error(
                            "revision inventory response contains unrelated native facts",
                        ));
                    }
                }
            }
            for citation in &declaration.provenance {
                let source = exact::schema::SourceVersion {
                    source: Source::of(Scoped::of(
                        b"governing-document",
                        citation.doc_key.as_bytes(),
                    )),
                    digest: citation.sha256.clone(),
                };
                if !sources.contains(&source) {
                    sources.push(source);
                }
            }
            context.push(Event::AgreementTermsHistory(Box::new(
                view::AgreementTermsHistory {
                    origin: native_origin.to_owned(),
                    declaration: declaration.id.clone(),
                    agreement_registry: spec.agreement_registry.clone(),
                    parameters,
                    observed_at: at.clone(),
                    revisions,
                    sources,
                },
            )));
        }
    }
    if let Some(spec) = &endpoints[0].request_parent {
        if let Some(parent) = entry
            .get("params")
            .and_then(|params| params.get(&spec.parameter))
        {
            let parent = parent
                .as_str()
                .filter(|value| !value.is_empty())
                .ok_or_else(|| error("invalid original parent query"))?;
            let body: Value = serde_json::from_slice(response)
                .map_err(|_| error("invalid response carrying parent scope"))?;
            let mut items = &body;
            for field in &spec.items_path {
                items = items
                    .get(field)
                    .ok_or_else(|| error("response missing declared parent-scope path"))?;
            }
            let items = items
                .as_array()
                .ok_or_else(|| error("declared parent-scope response is not an array"))?;
            let mut seen = std::collections::BTreeSet::new();
            for item in items {
                let child = item
                    .get(&spec.child_field)
                    .and_then(Value::as_str)
                    .filter(|value| !value.is_empty())
                    .ok_or_else(|| {
                        error("returned agreement missing native parent-scope identity")
                    })?;
                if seen.insert(child) {
                    context.push(Event::AgreementTerms {
                        agreement: Agreement::of(Scoped::of(
                            spec.child_registry.as_bytes(),
                            child.as_bytes(),
                        )),
                        params: vec![
                            Param {
                                quantity: Quantity::of(Scoped::of(
                                    b"quantity",
                                    spec.parent_parameter.as_bytes(),
                                )),
                                value: ParamValue::Agreement {
                                    agreement: Agreement::of(Scoped::of(
                                        spec.parent_registry.as_bytes(),
                                        parent.as_bytes(),
                                    )),
                                },
                            },
                            Param {
                                quantity: Quantity::of(Scoped::of(
                                    b"quantity",
                                    b"parent_request_source",
                                )),
                                value: ParamValue::Source {
                                    source: manifest.version().source.clone(),
                                },
                            },
                        ],
                    });
                }
            }
        }
    }
    let stream_id = codec::accounting::identity(&[
        "capture-archive",
        &hex,
        native_origin,
        native_channel,
        account,
    ]);
    let stamp = tape::clock::Stamp {
        wall_ns: observed,
        monotonic_ns: env.stamp.monotonic_ns,
    };
    let request = match &endpoints[0].pagination {
        PaginationSpec::Cursor { cursor_param, .. } => {
            let params = entry
                .get("params")
                .and_then(Value::as_object)
                .ok_or_else(|| error("manifest missing actual request parameters"))?;
            if params
                .keys()
                .any(|name| name != "limit" && name != cursor_param)
            {
                None
            } else {
                let cursor = match params.get(cursor_param) {
                    None | Some(Value::Null) => None,
                    Some(Value::String(value)) if !value.is_empty() => Some(value.clone()),
                    _ => return Err(error("invalid original request cursor")),
                };
                let limit = match params.get("limit") {
                    None | Some(Value::Null) => None,
                    Some(value) => Some(
                        value
                            .as_u64()
                            .filter(|limit| *limit > 0)
                            .ok_or_else(|| error("invalid original request limit"))?,
                    ),
                };
                let mut start = index;
                let mut page = 1_u64;
                if cursor.is_some() {
                    for prior in (0..index).rev() {
                        if entries[prior]["path"].as_str() != Some(path) {
                            continue;
                        }
                        start = prior;
                        page += 1;
                        if entries[prior]["params"]
                            .get(cursor_param)
                            .is_none_or(Value::is_null)
                        {
                            break;
                        }
                    }
                }
                let mut query = Vec::new();
                if let Some(limit) = limit {
                    query.push(format!("limit={limit}"));
                }
                if let Some(cursor) = &cursor {
                    query.push(format!("{cursor_param}={}", escape(cursor)));
                }
                let target = if query.is_empty() {
                    path.to_owned()
                } else {
                    format!("{path}?{}", query.join("&"))
                };
                Some(Envelope { seq: env.seq, stamp, record: Record::Frame {
                    stream_id, origin: "capture".to_owned(), channel: "history/request".to_owned(),
                    account: account.clone(), direction: Direction::Out, kind: 0,
                    payload: serde_json::to_vec(&json!({"schema":1,"origin":native_origin,"channel":native_channel,
                        "base_path":path,"target":target,"cursor":cursor,"cursor_param":cursor_param,"limit":limit,
                        "walk_id":format!("archive/{hex}/{native_channel}/{start}"),"page":page,
                        "original_manifest_sha256":hex,"original_entry_index":index}))
                        .map_err(|_| error("cannot bind original request metadata"))?,
                } })
            }
        }
        PaginationSpec::Single => {
            let params = entry
                .get("params")
                .and_then(Value::as_object)
                .ok_or_else(|| {
                    error("single-response receipt omits its original request parameters")
                })?;
            if !params.is_empty() {
                None
            } else {
                Some(Envelope {
                    seq: env.seq,
                    stamp,
                    record: Record::Frame {
                        stream_id,
                        origin: "capture".to_owned(),
                        channel: "history/request".to_owned(),
                        account: account.clone(),
                        direction: Direction::Out,
                        kind: 0,
                        payload: serde_json::to_vec(&json!({"schema":1,"origin":native_origin,
                    "channel":native_channel,"base_path":path,"target":path,"pagination":"single",
                    "cursor":null,"cursor_param":null,"limit":null,"page":1,
                    "walk_id":format!("archive/{hex}/{native_channel}/{index}"),
                    "original_manifest_sha256":hex,"original_entry_index":index}))
                        .map_err(|_| {
                            error("cannot bind original single-response request metadata")
                        })?,
                    },
                })
            }
        }
        PaginationSpec::Offset { .. }
        | PaginationSpec::PageToken { .. }
        | PaginationSpec::PerAccountWallet { .. } => None,
    };
    Ok(Some(ImportedObservation {
        native: Envelope {
            seq: env.seq,
            stamp,
            record: Record::Frame {
                stream_id,
                origin: native_origin.to_owned(),
                channel: native_channel.to_owned(),
                account: account.clone(),
                direction: Direction::In,
                kind: status,
                payload: response.to_vec(),
            },
        },
        request,
        manifest,
        context,
    }))
}
