//! Source-licensed whole-account coverage from recorded request/response cursor lineage.

use codec::DecodeError;
use codec::accounting::{identity, retained_governing_source};
use exact::conservation::{CoverageRequirement, HistoryCoverage};
use exact::name::{Agreement, Scoped, Source};
use exact::schema::SourceVersion;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use tape::record::{Direction, Envelope, Record};
use view::terms::{is_term_active_at, utc_from_wall_ns};
use view::{
    AccountFact, Event, Key, PaginationSpec, PositionFact, RetainedSourceDocument, VenueTermRule,
    View,
};

mod native;

type RequestKey = (u64, String, String, String);
type StreamKey = (String, String, String);
type ScopeKey = (String, String, String, String);

#[derive(Default)]
struct OrderMembers {
    first_page: Option<(u64, view::Stamp)>,
    members: BTreeMap<(String, String), u64>,
}

impl OrderMembers {
    fn page(&mut self, cut: u64, stamp: view::Stamp) {
        if self.first_page.is_none() {
            self.first_page = Some((cut, stamp));
        }
    }

    fn row(&mut self, account: &str, order_id: &str, cut: u64) -> bool {
        self.members
            .insert((account.to_owned(), order_id.to_owned()), cut)
            .is_none()
    }
}

struct Request {
    key: RequestKey,
    walk_id: String,
    page: u64,
    cursor: Option<String>,
    pagination: RequestedPagination,
    source: SourceVersion,
    position_inventory: bool,
    scope_path: String,
}

enum RequestedPagination {
    Single,
    Cursor {
        cursor_field: String,
        eof_field: Option<String>,
        has_next_field: Option<String>,
    },
}

struct Walk {
    id: String,
    next_page: u64,
    next_cursor: Option<String>,
    seen_cursors: BTreeSet<String>,
    sources: Vec<SourceVersion>,
    attestations: BTreeMap<Key, u64>,
    positions: BTreeMap<Key, (Agreement, u64)>,
    orders: OrderMembers,
    acquisition_start_cut: u64,
    scope_path: String,
}

struct Completion {
    id: String,
    sources: Vec<SourceVersion>,
    attestations: BTreeMap<Key, u64>,
    positions: BTreeMap<Key, (Agreement, u64)>,
    orders: OrderMembers,
    acquisition_start_cut: u64,
    source_cut: u64,
    source_stamp: view::Stamp,
    ending_source: SourceVersion,
}

#[derive(Default)]
pub(crate) struct HistoryCompiler {
    pending: BTreeMap<RequestKey, Request>,
    walks: BTreeMap<RequestKey, Walk>,
    complete: BTreeMap<ScopeKey, Completion>,
    native: native::NativeReceipts,
}

fn document(
    kind: &str,
    origin: &str,
    account: &str,
    channel: &str,
    payload: &[u8],
) -> RetainedSourceDocument {
    let digest = view::source::sha256_digest(payload);
    let hex = String::from_utf8(digest.lower_hex()).expect("hex is UTF-8");
    let name = format!("{origin}/{account}/{channel}/{hex}");
    RetainedSourceDocument::from_bytes(
        Source::of(Scoped::of(kind.as_bytes(), name.as_bytes())),
        payload.to_vec(),
    )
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

impl HistoryCompiler {
    fn retained_order_inventories(&self, view: &View) -> Vec<Event> {
        let mut events = Vec::new();
        for ((origin, account, channel, path), completion) in &self.complete {
            let at = utc_from_wall_ns(completion.source_stamp.wall_ns);
            let mut declarations = view.venue_terms().values().filter(|term| {
                term.origin == *origin
                    && is_term_active_at(term, &at)
                    && matches!(&term.rule, VenueTermRule::CashHistoryStreams(spec)
                        if spec.order_inventory_stream.as_ref() == Some(channel)
                            && spec.order_inventory_path.as_ref() == Some(path))
            });
            let Some(declaration) = declarations.next() else {
                continue;
            };
            if declarations.next().is_some() {
                continue;
            }
            let Some(governing) = retained_governing_source(view, declaration) else {
                continue;
            };
            let Some((first_page_cut, first_page_stamp)) = completion.orders.first_page else {
                continue;
            };
            if completion
                .sources
                .iter()
                .any(|source| !view.has_retained_source(source))
            {
                continue;
            }
            let mut sources = completion.sources.clone();
            if !sources.contains(&governing) {
                sources.push(governing);
            }
            let inventory = view::NativeOrderInventory {
                id: completion.id.clone(),
                channel: channel.clone(),
                path: path.clone(),
                first_page_cut,
                first_page_stamp,
                source_cut: completion.source_cut,
                source_stamp: completion.source_stamp,
                members: completion
                    .orders
                    .members
                    .iter()
                    .map(
                        |((account, order_id), source_cut)| view::OrderInventoryMember {
                            account: account.clone(),
                            order_id: order_id.clone(),
                            source_cut: *source_cut,
                        },
                    )
                    .collect(),
                sources,
            };
            if view
                .order_inventories(origin, account)
                .iter()
                .any(|record| record.inventory == inventory)
            {
                continue;
            }
            events.push(Event::OrderInventory {
                origin: origin.clone(),
                account: account.clone(),
                inventory: Box::new(inventory),
            });
        }
        events
    }

    fn completion(
        &self,
        origin: &str,
        account: &str,
        channel: &str,
        spec: &view::CashHistorySpec,
    ) -> Option<&Completion> {
        let path = spec.unfiltered_paths.get(channel)?;
        self.complete.get(&(
            origin.to_owned(),
            account.to_owned(),
            channel.to_owned(),
            path.clone(),
        ))
    }

    /// An older closed-position partition is corroborated at its original economic time by
    /// later complete execution and settlement inventories. This is an independent closure
    /// statement, never a promotion of an earlier HTTP receipt to a newer observation.
    fn closed_partition_at(
        &self,
        view: &View,
        account_scope: (&str, &str),
        channel: &str,
        completion: &Completion,
        spec: &view::CashHistorySpec,
        target_cut: u64,
    ) -> bool {
        let (origin, account) = account_scope;
        if !spec
            .settled_position_streams
            .iter()
            .any(|name| name == channel)
            || spec.execution_history_streams.is_empty()
            || spec.settlement_history_streams.is_empty()
            || completion.positions.is_empty()
        {
            return false;
        }
        for stream in &spec.execution_history_streams {
            let Some(history) = self.completion(origin, account, stream, spec) else {
                return false;
            };
            if history.acquisition_start_cut < target_cut
                || history
                    .sources
                    .iter()
                    .any(|source| !view.has_retained_source(source))
            {
                return false;
            }
        }
        let mut settlements = Vec::new();
        for stream in &spec.settlement_history_streams {
            let Some(history) = self.completion(origin, account, stream, spec) else {
                return false;
            };
            if history.acquisition_start_cut < target_cut
                || history
                    .sources
                    .iter()
                    .any(|source| !view.has_retained_source(source))
            {
                return false;
            }
            settlements.push(history);
        }
        let Some(positions) = view.account_positions(origin, account) else {
            return false;
        };
        if !positions.conflicts.is_empty() {
            return false;
        }
        let mut inventory = BTreeSet::new();
        for stream in &spec.settled_position_streams {
            let Some(history) = self.completion(origin, account, stream, spec) else {
                return false;
            };
            inventory.extend(history.positions.keys().cloned());
        }
        if let (Some(stream), Some(path)) = (
            &spec.position_inventory_stream,
            &spec.position_inventory_path,
        ) {
            let Some(current) = self.complete.get(&(
                origin.to_owned(),
                account.to_owned(),
                stream.clone(),
                path.clone(),
            )) else {
                return false;
            };
            inventory.extend(current.positions.keys().cloned());
        }
        let ledgers: Vec<_> = view
            .accounts()
            .values()
            .filter(|ledger| ledger.origin == origin && ledger.account == account)
            .collect();
        if ledgers.is_empty()
            || ledgers.iter().any(|ledger| {
                !ledger.conflicts.is_empty()
                    || ledger
                        .fills
                        .values()
                        .any(|fill| !inventory.contains(&view::scoped_key(fill.listing.id())))
            })
        {
            return false;
        }
        for (key, (listing, cut)) in &completion.positions {
            let Some(original) = positions
                .positions
                .get(key)
                .and_then(|position| position.observations.get(cut))
            else {
                return false;
            };
            if !original.qty.is_zero()
                || original
                    .cost_basis
                    .as_ref()
                    .is_none_or(|cost| !cost.is_zero())
            {
                return false;
            }
            let original_at = utc_from_wall_ns(original.stamp.wall_ns);
            if positions
                .posting_inputs
                .values()
                .filter(|posting| posting.listing == *listing)
                .any(|posting| {
                    posting
                        .effective_at
                        .as_ref()
                        .is_none_or(|at| original_at.strictly_before(at))
                })
            {
                return false;
            }
            let mut matches = Vec::new();
            for ledger in &ledgers {
                for input in ledger
                    .posting_inputs
                    .values()
                    .filter(|input| input.kind == "settlement_cash" && input.listing == *listing)
                {
                    let Some(at) = input
                        .effective_at
                        .as_ref()
                        .filter(|at| !original_at.strictly_before(at))
                    else {
                        continue;
                    };
                    let Some(cash) = ledger.postings.get(&input.posting_id) else {
                        continue;
                    };
                    if !ledger
                        .occurrence_sources
                        .get(&input.occurrence_id)
                        .is_some_and(|sources| {
                            sources.iter().any(|source| {
                                source.record_id == input.record_id
                                    && view.has_retained_source(&source.source)
                                    && settlements.iter().any(|history| {
                                        history
                                            .sources
                                            .iter()
                                            .any(|retained| retained.digest == source.source.digest)
                                    })
                            })
                        })
                    {
                        continue;
                    }
                    if !exact::conservation::conservation_admits(&view.check_recorded_posting(
                        ledger,
                        &input.posting_id,
                        &cash.amount,
                    )) || !exact::conservation::conservation_admits(
                        &view.check_settlement_execution_membership(ledger, input),
                    ) {
                        continue;
                    }
                    let native_positions: Vec<_> = positions
                        .posting_inputs
                        .values()
                        .filter(|position| {
                            position.kind == "settlement_position"
                                && position.listing == *listing
                                && position.record_id == input.record_id
                                && position.effective_at.as_ref() == Some(at)
                        })
                        .collect();
                    let [position] = native_positions.as_slice() else {
                        continue;
                    };
                    let Some(quantity) = positions
                        .positions
                        .get(key)
                        .and_then(|state| state.postings.get(&position.posting_id))
                    else {
                        continue;
                    };
                    if exact::conservation::conservation_admits(&view.check_recorded_position(
                        origin,
                        positions,
                        listing,
                        &position.posting_id,
                        quantity,
                    )) {
                        matches.push(input);
                    }
                }
            }
            if matches.len() != 1 {
                return false;
            }
        }
        true
    }

    /// Requests name their actual unfiltered path and cursor. The source declaration and the
    /// feed grammar both have to agree; a terminal response by itself cannot start a walk.
    pub fn request(
        &mut self,
        env: &Envelope,
        view: &View,
        acquisition: Option<&SourceVersion>,
    ) -> Result<Vec<Event>, DecodeError> {
        let Record::Frame {
            stream_id,
            origin,
            channel,
            account,
            direction: Direction::Out,
            payload,
            ..
        } = &env.record
        else {
            return Ok(Vec::new());
        };
        if origin != "capture" || channel != "history/request" {
            return Ok(Vec::new());
        }
        let error = |detail: &str| DecodeError::new(origin, channel, detail);
        let value: Value = serde_json::from_slice(payload)
            .map_err(|_| error("invalid recorded history request"))?;
        if value["schema"] != 1 {
            return Err(error("unsupported history request schema"));
        }
        let text = |name: &str| {
            value
                .get(name)
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .ok_or_else(|| error("history request missing named field"))
        };
        let native_origin = text("origin")?;
        let native_channel = text("channel")?;
        let path = text("base_path")?;
        let target = text("target")?;
        let walk_id = text("walk_id")?;
        let cursor_param = match value.get("cursor_param") {
            None | Some(Value::Null) => None,
            Some(Value::String(name)) if !name.is_empty() => Some(name.as_str()),
            _ => return Err(error("invalid history cursor parameter")),
        };
        let page = value
            .get("page")
            .and_then(Value::as_u64)
            .filter(|n| *n > 0)
            .ok_or_else(|| error("invalid history page"))?;
        let limit = match value.get("limit") {
            None | Some(Value::Null) => None,
            Some(value) => Some(
                value
                    .as_u64()
                    .filter(|limit| *limit > 0)
                    .ok_or_else(|| error("invalid recorded history limit"))?,
            ),
        };
        let cursor = match value.get("cursor") {
            Some(Value::Null) => None,
            Some(Value::String(s)) if !s.is_empty() => Some(s.clone()),
            _ => return Err(error("invalid history cursor")),
        };
        let at = utc_from_wall_ns(env.stamp.wall_ns);
        let declarations: Vec<_> = view.venue_terms().values().filter(|declaration| {
            declaration.origin == native_origin && is_term_active_at(declaration, &at)
                && matches!(&declaration.rule, VenueTermRule::CashHistoryStreams(spec)
                    if (spec.supports_genesis_from_api && spec.unfiltered_paths.get(native_channel).is_some_and(|p| p == path))
                        || (spec.position_inventory_stream.as_deref() == Some(native_channel)
                            && spec.position_inventory_path.as_deref() == Some(path))
                        || (spec.order_inventory_stream.as_deref() == Some(native_channel)
                            && spec.order_inventory_path.as_deref() == Some(path)))
        }).collect();
        // Retain ordinary traversal diagnostics even when no publisher has licensed inception.
        if declarations.is_empty() {
            return Ok(Vec::new());
        }
        if declarations.len() != 1 {
            return Err(error("ambiguous history coverage declaration"));
        }
        let Some(governing) = retained_governing_source(view, declarations[0]) else {
            return Ok(Vec::new());
        };
        if acquisition.is_some_and(|source| !view.has_retained_source(source)) {
            return Err(error("original acquisition manifest is not retained"));
        }
        let position_inventory = matches!(&declarations[0].rule, VenueTermRule::CashHistoryStreams(spec)
            if spec.position_inventory_stream.as_deref() == Some(native_channel)
                && spec.position_inventory_path.as_deref() == Some(path));
        let Some(manifest) = view.feed_manifest(native_origin, &at) else {
            return Ok(Vec::new());
        };
        let endpoints: Vec<_> = manifest
            .rest_endpoints
            .iter()
            .filter(|endpoint| endpoint.channel == native_channel && endpoint.path == path)
            .collect();
        if endpoints.len() != 1 {
            return Err(error("history request has no unique declared endpoint"));
        }
        let pagination = match &endpoints[0].pagination {
            PaginationSpec::Single => {
                if value.get("pagination").and_then(Value::as_str) != Some("single")
                    || page != 1
                    || cursor.is_some()
                    || cursor_param.is_some()
                    || limit.is_some()
                {
                    return Err(error(
                        "single-response inventory request changes its original scope",
                    ));
                }
                RequestedPagination::Single
            }
            PaginationSpec::Cursor {
                cursor_param: declared_param,
                cursor_field,
                eof_field,
                has_next_field,
                ..
            } => {
                if cursor_param != Some(declared_param.as_str())
                    || value
                        .get("pagination")
                        .is_some_and(|kind| kind.as_str() != Some("cursor"))
                {
                    return Err(error("history request changes declared unfiltered scope"));
                }
                RequestedPagination::Cursor {
                    cursor_field: cursor_field.clone(),
                    eof_field: eof_field.clone(),
                    has_next_field: has_next_field.clone(),
                }
            }
            PaginationSpec::Offset { .. }
            | PaginationSpec::PageToken { .. }
            | PaginationSpec::PerAccountWallet { .. } => return Ok(Vec::new()),
        };
        let mut expected = path.to_owned();
        let mut query = Vec::new();
        if let Some(limit) = limit {
            query.push(format!("limit={limit}"));
        }
        if let Some(cursor) = &cursor {
            query.push(format!(
                "{}={}",
                cursor_param.ok_or_else(|| error("cursor request omitted its parameter"))?,
                escape(cursor)
            ));
        }
        if !query.is_empty() {
            expected.push(if path.split_once('?').is_some() {
                '&'
            } else {
                '?'
            });
            expected.push_str(&query.join("&"));
        }
        if expected != target {
            return Err(error(
                "recorded target disagrees with unfiltered cursor request",
            ));
        }
        let key = (
            *stream_id,
            native_origin.to_owned(),
            account.clone(),
            native_channel.to_owned(),
        );
        if self.pending.remove(&key).is_some() {
            self.walks.remove(&key);
        }
        if page == 1 && cursor.is_none() {
            self.walks.insert(
                key.clone(),
                Walk {
                    id: walk_id.to_owned(),
                    next_page: 1,
                    next_cursor: None,
                    seen_cursors: BTreeSet::new(),
                    sources: std::iter::once(governing)
                        .chain(acquisition.cloned())
                        .collect(),
                    positions: BTreeMap::new(),
                    orders: OrderMembers::default(),
                    acquisition_start_cut: env.seq.0,
                    scope_path: path.to_owned(),
                    attestations: view
                        .accounts()
                        .values()
                        .filter(|ledger| {
                            ledger.origin == native_origin
                                && ledger.account == *account
                                && ledger
                                    .attested_stamp
                                    .is_some_and(|stamp| stamp.wall_ns <= env.stamp.wall_ns)
                        })
                        .filter_map(|ledger| {
                            ledger
                                .attested_cut
                                .map(|cut| (view::scoped_key(ledger.asset.id()), cut))
                        })
                        .collect(),
                },
            );
        }
        let Some(walk) = self.walks.get(&key) else {
            return Err(error("history starts after first page"));
        };
        if walk.id != walk_id
            || walk.next_page != page
            || walk.next_cursor != cursor
            || walk.scope_path != path
        {
            self.walks.remove(&key);
            return Err(error("broken history request cursor lineage"));
        }
        let doc = document(
            "history-request",
            native_origin,
            account,
            native_channel,
            payload,
        );
        self.pending.insert(
            key.clone(),
            Request {
                key,
                walk_id: walk_id.to_owned(),
                page,
                cursor,
                pagination,
                source: doc.version().clone(),
                position_inventory,
                scope_path: path.to_owned(),
            },
        );
        Ok(vec![doc.into_event()])
    }

    pub fn response(
        &mut self,
        env: &Envelope,
        decoded: bool,
        events: &[Event],
    ) -> Result<Vec<Event>, DecodeError> {
        let Record::Frame {
            stream_id,
            origin,
            channel,
            account,
            direction: Direction::In,
            kind,
            payload,
            ..
        } = &env.record
        else {
            return Ok(Vec::new());
        };
        let key = (*stream_id, origin.clone(), account.clone(), channel.clone());
        let Some(request) = self.pending.remove(&key) else {
            return Ok(Vec::new());
        };
        let error = |detail: &str| DecodeError::new(origin, channel, detail);
        let Some(mut walk) = self.walks.remove(&key) else {
            return Err(error("history response lost its request"));
        };
        if !decoded || !(200..300).contains(kind) {
            return Ok(Vec::new());
        }
        if request.key != key
            || request.walk_id != walk.id
            || request.page != walk.next_page
            || request.cursor != walk.next_cursor
            || request.scope_path != walk.scope_path
        {
            return Err(error("history response disagrees with pending request"));
        }
        let value: Value =
            serde_json::from_slice(payload).map_err(|_| error("invalid history response JSON"))?;
        let flag = |field: &Option<String>| -> Result<Option<bool>, DecodeError> {
            match field {
                None => Ok(None),
                Some(name) => value
                    .get(name)
                    .and_then(Value::as_bool)
                    .map(Some)
                    .ok_or_else(|| error("history response missing declared pagination flag")),
            }
        };
        let (eof, has_next, next) = match &request.pagination {
            RequestedPagination::Single => (Some(true), Some(false), None),
            RequestedPagination::Cursor {
                cursor_field,
                eof_field,
                has_next_field,
            } => {
                let next = match value.get(cursor_field) {
                    None | Some(Value::Null) => None,
                    Some(Value::String(s)) if s.is_empty() => None,
                    Some(Value::String(s)) => Some(s.clone()),
                    _ => return Err(error("history response cursor has wrong type")),
                };
                (flag(eof_field)?, flag(has_next_field)?, next)
            }
        };
        let finished = eof == Some(true)
            || has_next == Some(false)
            || (eof.is_none() && has_next.is_none() && next.is_none());
        if (eof == Some(true) && (has_next == Some(true) || next.is_some()))
            || (has_next == Some(false) && (eof == Some(false) || next.is_some()))
        {
            return Err(error("contradictory history pagination completion"));
        }
        if !finished && next.is_none() {
            return Err(error(
                "history response has neither continuation nor explicit EOF",
            ));
        }
        let doc = document("history-response", origin, account, channel, payload);
        let native = codec::accounting::native_document(origin, channel, account, payload);
        walk.orders.page(
            env.seq.0,
            view::Stamp {
                wall_ns: env.stamp.wall_ns,
                monotonic_ns: env.stamp.monotonic_ns,
            },
        );
        for event in events {
            if let Event::OrderState {
                origin: row_origin,
                account: row_account,
                order_id,
                ..
            } = event
            {
                if row_origin == origin && !walk.orders.row(row_account, order_id, env.seq.0) {
                    return Err(error("duplicate native order in paginated order inventory"));
                }
            }
            if let Event::PositionAttested {
                origin: position_origin,
                account: position_account,
                listing,
                ..
            } = event
            {
                if position_origin == origin && position_account == account {
                    let key = view::scoped_key(listing.id());
                    if walk
                        .positions
                        .insert(key, (listing.clone(), env.seq.0))
                        .is_some()
                    {
                        return Err(error(
                            "duplicate instrument in paginated position inventory",
                        ));
                    }
                }
            }
        }
        walk.sources.push(request.source);
        walk.sources.push(doc.version().clone());
        walk.sources.push(native.version().clone());
        let mut emitted = Vec::new();
        if finished {
            let stream = (
                origin.clone(),
                account.clone(),
                channel.clone(),
                request.scope_path,
            );
            if self
                .complete
                .get(&stream)
                .is_none_or(|old| old.id != walk.id)
            {
                if request.position_inventory {
                    emitted.push(Event::PositionEvidence {
                        origin: origin.clone(),
                        account: account.clone(),
                        fact: PositionFact::Inventory {
                            attestations: walk.positions.values().cloned().collect(),
                        },
                    });
                }
                self.complete.insert(
                    stream,
                    Completion {
                        id: walk.id,
                        sources: walk.sources,
                        attestations: walk.attestations,
                        positions: walk.positions,
                        orders: walk.orders,
                        acquisition_start_cut: walk.acquisition_start_cut,
                        source_cut: env.seq.0,
                        source_stamp: view::Stamp {
                            wall_ns: env.stamp.wall_ns,
                            monotonic_ns: env.stamp.monotonic_ns,
                        },
                        ending_source: doc.version().clone(),
                    },
                );
            }
        } else {
            let next = next.expect("continuation checked");
            if !walk.seen_cursors.insert(next.clone()) {
                return Err(error("history cursor cycle"));
            }
            walk.next_page += 1;
            walk.next_cursor = Some(next);
            self.walks.insert(key, walk);
        }
        emitted.insert(0, doc.into_event());
        emitted.insert(0, native.into_event());
        Ok(emitted)
    }

    pub fn coverage(&self, view: &View) -> Vec<Event> {
        let Some(at) = view.current_utc() else {
            return Vec::new();
        };
        let mut events = Vec::new();
        for ledger in view.accounts().values() {
            let Some(spec) = view.cash_history_spec(&ledger.origin, &at) else {
                continue;
            };
            if !spec.supports_genesis_from_api || spec.required_streams.is_empty() {
                continue;
            }
            let Some(attestation_cut) = ledger.attested_cut else {
                continue;
            };
            let Some(attestation_source) = ledger.attestation_sources.get(&attestation_cut) else {
                continue;
            };
            let Some(attestation_stamp) = ledger.attested_stamp else {
                continue;
            };
            let attested_at = utc_from_wall_ns(attestation_stamp.wall_ns);
            // The raw records must belong to the bound keeper snapshot. Post-snapshot activity
            // cannot silently be used to certify an earlier balance, even if it nets to zero.
            if ledger.postings.values().any(|posting| {
                posting
                    .effective_at
                    .as_ref()
                    .is_none_or(|at| attested_at.strictly_before(at))
            }) {
                continue;
            }
            let mut sources = vec![attestation_source.clone()];
            let Some(declaration) = view.venue_terms().values().find(|term| {
                term.origin == ledger.origin && is_term_active_at(term, &attested_at)
                    && matches!(&term.rule, VenueTermRule::CashHistoryStreams(found) if found == spec)
            }) else { continue; };
            let Some(scope_source) = retained_governing_source(view, declaration) else {
                continue;
            };
            sources.push(scope_source);
            let mut ids = Vec::new();
            for channel in &spec.required_streams {
                let Some(path) = spec.unfiltered_paths.get(channel) else {
                    break;
                };
                let Some(completion) = self.complete.get(&(
                    ledger.origin.clone(),
                    ledger.account.clone(),
                    channel.clone(),
                    path.clone(),
                )) else {
                    break;
                };
                if completion
                    .attestations
                    .get(&view::scoped_key(ledger.asset.id()))
                    != Some(&attestation_cut)
                    && !self.closed_partition_at(
                        view,
                        (&ledger.origin, &ledger.account),
                        channel,
                        completion,
                        spec,
                        attestation_cut,
                    )
                {
                    break;
                }
                sources.extend(completion.sources.iter().cloned());
                ids.push(completion.id.as_str());
            }
            if ids.len() != spec.required_streams.len() {
                continue;
            }
            ids.extend([
                ledger.origin.as_str(),
                ledger.account.as_str(),
                declaration.id.as_str(),
            ]);
            let completion_id = identity(&ids);
            if ledger.inception_completions.contains_key(&completion_id) {
                continue;
            }
            events.push(Event::AccountEvidence {
                origin: ledger.origin.clone(),
                account: ledger.account.clone(),
                asset: ledger.asset.clone(),
                fact: AccountFact::InceptionCoverage {
                    completion_id,
                    // Each retained traversal proves only its declared partition. The source
                    // licenses inception for their complete union, not for any single member.
                    required: vec![CoverageRequirement {
                        stream: completion_id,
                        through: attestation_cut,
                    }],
                    observed: vec![HistoryCoverage {
                        stream: completion_id,
                        from_inception: true,
                        through: attestation_cut,
                    }],
                    attestation_cut,
                    sources,
                },
            });
        }
        for ((origin, account), ledger) in view.all_account_positions() {
            let Some(spec) = view.cash_history_spec(origin, &at) else {
                continue;
            };
            if !spec.supports_genesis_from_api {
                continue;
            }
            let Some(channel) = &spec.position_inventory_stream else {
                continue;
            };
            let Some(path) = &spec.position_inventory_path else {
                continue;
            };
            let Some(inventory) = self.complete.get(&(
                origin.clone(),
                account.clone(),
                channel.clone(),
                path.clone(),
            )) else {
                continue;
            };
            if ledger.inventory_cut == ledger.covered_inventory_cut
                && ledger
                    .inventory_cut
                    .is_some_and(|cut| cut >= inventory.source_cut)
                && ledger
                    .inventory
                    .as_ref()
                    .is_some_and(|known| ledger.positions.keys().all(|key| known.contains_key(key)))
            {
                continue;
            }
            let mut sources = inventory.sources.clone();
            let Some(declaration) = view.venue_terms().values().find(|term| {
                term.origin == *origin && is_term_active_at(term, &utc_from_wall_ns(inventory.source_stamp.wall_ns))
                    && matches!(&term.rule, VenueTermRule::CashHistoryStreams(found) if found == spec)
            }) else { continue; };
            let Some(scope_source) = retained_governing_source(view, declaration) else {
                continue;
            };
            sources.push(scope_source);
            let mut ids = vec![inventory.id.as_str()];
            for history_channel in &spec.required_streams {
                let Some(history_path) = spec.unfiltered_paths.get(history_channel) else {
                    break;
                };
                let Some(history) = self.complete.get(&(
                    origin.clone(),
                    account.clone(),
                    history_channel.clone(),
                    history_path.clone(),
                )) else {
                    break;
                };
                if history.acquisition_start_cut < inventory.source_cut
                    && !self.closed_partition_at(
                        view,
                        (origin, account),
                        history_channel,
                        history,
                        spec,
                        inventory.source_cut,
                    )
                {
                    break;
                }
                sources.extend(history.sources.iter().cloned());
                ids.push(history.id.as_str());
            }
            if ids.len() != spec.required_streams.len() + 1 || spec.required_streams.is_empty() {
                continue;
            }
            ids.extend([origin.as_str(), account.as_str(), declaration.id.as_str()]);
            let inventory_at = utc_from_wall_ns(inventory.source_stamp.wall_ns);
            if ledger.posting_inputs.values().any(|posting| {
                posting
                    .effective_at
                    .as_ref()
                    .is_none_or(|at| inventory_at.strictly_before(at))
            }) {
                continue;
            }
            if ledger.positions.values().any(|position| {
                position
                    .postings
                    .keys()
                    .any(|id| !ledger.posting_inputs.contains_key(id))
            }) {
                continue;
            }
            let mut attestations = inventory.positions.values().cloned().collect::<Vec<_>>();
            let mut position_events = Vec::new();
            // A complete current portfolio inventory is also the issuer's zero assertion for a
            // previously recorded instrument omitted from that inventory. Preserve the raw
            // inventory's source cut rather than pretending it arrived with later backfill.
            for (key, position) in &ledger.positions {
                if !inventory.positions.contains_key(key) {
                    position_events.push(Event::PositionEvidence {
                        origin: origin.clone(),
                        account: account.clone(),
                        fact: PositionFact::AbsentFromInventory {
                            listing: position.listing.clone(),
                            inventory_source: inventory.ending_source.clone(),
                            source_cut: inventory.source_cut,
                            source_stamp: inventory.source_stamp,
                        },
                    });
                    attestations.push((position.listing.clone(), inventory.source_cut));
                }
            }
            events.extend(position_events);
            events.push(Event::PositionEvidence {
                origin: origin.clone(),
                account: account.clone(),
                fact: PositionFact::InventoryObserved {
                    attestations,
                    inventory_source: inventory.ending_source.clone(),
                    source_cut: inventory.source_cut,
                    source_stamp: inventory.source_stamp,
                },
            });
            events.push(Event::PositionEvidence {
                origin: origin.clone(),
                account: account.clone(),
                fact: PositionFact::InceptionCoverage {
                    required: vec![CoverageRequirement {
                        stream: identity(&ids),
                        through: inventory.source_cut,
                    }],
                    observed: vec![HistoryCoverage {
                        stream: identity(&ids),
                        from_inception: true,
                        through: inventory.source_cut,
                    }],
                    inventory_cut: inventory.source_cut,
                    sources,
                },
            });
        }
        events
    }
}
