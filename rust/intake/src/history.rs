//! Recorded request/response cursor lineage of each declared history walk. A complete walk of an
//! account's inventory stream states its positions; a statement a keeper delivers whole is
//! recorded once, so its redelivery changes nothing.

use codec::accounting::retained_governing_source;
use codec::DecodeError;
use exact::name::{Agreement, Scoped, Source};
use exact::schema::SourceVersion;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use tape::record::{Direction, Envelope, Record};
use view::terms::{is_term_active_at, utc_from_wall_ns};
use view::{
    Event, Key, PaginationSpec, PositionFact, RetainedSourceDocument, VenueTermRule, View,
};

/// The witness for a walk refused because its cash-history declaration's governing document
/// is not in the run: the declaration, and each document it cites that the run does not retain.
fn unretained(view: &View, declaration: &view::VenueTermRecord) -> String {
    let missing: Vec<String> = declaration
        .provenance
        .iter()
        .filter(|citation| !view.has_retained_source(&citation.version))
        .map(|citation| {
            format!(
                "{}/{} {}",
                String::from_utf8_lossy(citation.version.source.id().registry()),
                String::from_utf8_lossy(citation.version.source.id().code()),
                String::from_utf8_lossy(&citation.version.digest.lower_hex()),
            )
        })
        .collect();
    if declaration.provenance.is_empty() {
        return format!(
            "cash-history declaration {} cites no governing document",
            declaration.id
        );
    }
    if missing.is_empty() {
        return format!(
            "cash-history declaration {} cites documents this run retains, but none of its \
             cited passages reads in them",
            declaration.id
        );
    }
    format!(
        "cash-history declaration {} cites a governing document this run does not retain: {}",
        declaration.id,
        missing.join(", ")
    )
}

type RequestKey = (u64, String, String, String);
type StreamKey = (String, String, String);

struct Request {
    key: RequestKey,
    walk_id: String,
    page: u64,
    cursor: Option<String>,
    pagination: PaginationSpec,
    roster: bool,
    source: SourceVersion,
    position_inventory: bool,
}

struct Children {
    roster: StreamKey,
    at: u64,
    remaining: crate::wallets::Roster,
}
struct Walk {
    wallets: crate::wallets::Roster,
    children: Option<Children>,
    id: String,
    next_page: u64,
    next_cursor: Option<String>,
    seen_cursors: BTreeSet<String>,
    sources: Vec<SourceVersion>,
    positions: BTreeMap<Key, (Agreement, u64)>,
    first_request_cut: u64,
}

struct Completion {
    wallets: crate::wallets::Roster,
    id: String,
    sources: Vec<SourceVersion>,
    source_cut: u64,
}

/// A completed walk or whole statement to record in the view ([`view::View::record_history_revision`]),
/// so a later delivery of it is never taken again, including A -> B -> A and across runs.
pub(crate) struct Revision {
    pub(crate) stream: StreamKey,
    pub(crate) id: String,
    pub(crate) sources: Vec<SourceVersion>,
}

/// What a response made: the events it recorded, and the revisions to record in the view.
pub(crate) struct Responded {
    pub(crate) events: Vec<Event>,
    pub(crate) revisions: Vec<Revision>,
}

#[derive(Default)]
pub(crate) struct HistoryCompiler {
    pending: BTreeMap<RequestKey, Request>,
    walks: BTreeMap<RequestKey, Walk>,
    complete: BTreeMap<StreamKey, Completion>,
    /// Coverage ends at a walk's first request, even when pages arrive much later.
    covered: BTreeMap<StreamKey, u64>,
    /// For each walk of an endpoint that states a whole set, keyed (stream, origin, account,
    /// channel): the receipt cut of its first request (page 1, no cursor), where a completed walk's
    /// set begins.
    whole_set_starts: BTreeMap<(u64, String, String, String), (u64, String)>,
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

fn statement_id(origin: &str, account: &str, digest: &exact::schema::Digest) -> String {
    let hex = String::from_utf8(digest.lower_hex()).expect("hex is UTF-8");
    format!("stmt:{origin}:{account}:{hex}")
}

/// Every account of `origin` a frame states a fact of: the accounts a statement is of.
fn statement_accounts(origin: &str, events: &[Event]) -> BTreeSet<String> {
    let mut accounts = BTreeSet::new();
    for event in events {
        match event {
            Event::AccountTerms {
                origin: o,
                account,
                ..
            }
            | Event::AccountEvidence {
                origin: o,
                account,
                ..
            }
            | Event::BalanceAttested {
                origin: o,
                account,
                ..
            }
            | Event::CashPosting {
                origin: o,
                account,
                ..
            }
            | Event::PositionAttested {
                origin: o,
                account,
                ..
            }
            | Event::PositionEvidence {
                origin: o,
                account,
                ..
            }
            | Event::Fill {
                origin: o,
                account,
                ..
            } => {
                if o == origin && !account.is_empty() {
                    accounts.insert(account.clone());
                }
            }
            Event::ListingDeclared { .. }
            | Event::AgreementTerms { .. }
            | Event::AccountLifecycle { .. }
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
            | Event::OrderState { .. }
            | Event::SourceServed { .. }
            | Event::AccountSourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::Maintenance { .. }
            | Event::WordStated { .. }
            | Event::OrderSubmitted { .. }
            | Event::OrderDispatched { .. }
            | Event::ForecastIssued { .. } => {}
        }
    }
    accounts
}

impl HistoryCompiler {
    /// A re-delivered statement is a new document receipt, even across a
    /// restart. Its older snapshot must not overwrite the broker's current
    /// cash, inventory or account terms: the facts of an account whose statement
    /// on `channel` these exact bytes already were are dropped.
    pub fn retain_new_statement_facts(
        &self,
        view: &View,
        origin: &str,
        channel: &str,
        payload: &[u8],
        events: &mut Vec<Event>,
    ) {
        let digest = view::source::sha256_digest(payload);
        let repeated: BTreeSet<String> = statement_accounts(origin, events)
            .into_iter()
            .filter(|account| {
                let key = (origin.to_owned(), account.clone(), channel.to_owned());
                view.history_revision(&key, &statement_id(origin, account, &digest))
                    .is_some()
            })
            .collect();
        if repeated.is_empty() {
            return;
        }
        events.retain(|ev| {
            !matches!(ev,
                Event::AccountTerms { account, .. }
                | Event::AccountEvidence { account, .. }
                | Event::BalanceAttested { account, .. }
                | Event::CashPosting { account, .. }
                | Event::PositionAttested { account, .. }
                | Event::PositionEvidence { account, .. }
                | Event::Fill { account, .. } if repeated.contains(account)
            )
        });
    }

    pub fn end_session(&mut self) {
        // A response after reconnect cannot complete the prior socket's request.
        self.pending.clear();
        self.walks.clear();
        self.complete.clear();
        self.covered.clear();
        self.whole_set_starts.clear();
    }

    /// The cut of the first request of the walk whose completion `stream`'s marker for `origin`,
    /// `account` and `channel` states, where this fold saw it, and the endpoint path it walked:
    /// the walk's set is that endpoint's whole set as of that request. Taken once, by the
    /// completion.
    pub fn take_whole_set_start(
        &mut self,
        stream: u64,
        origin: &str,
        account: &str,
        channel: &str,
    ) -> Option<(u64, String)> {
        self.whole_set_starts
            .remove(&(stream, origin.to_owned(), account.to_owned(), channel.to_owned()))
    }

    /// The endpoint path of the whole-set walk `stream` has open for `origin`, `account` and
    /// `channel`, whose pages state members of that endpoint's set.
    pub fn whole_set_path(
        &self,
        stream: u64,
        origin: &str,
        account: &str,
        channel: &str,
    ) -> Option<&str> {
        self.whole_set_starts
            .get(&(stream, origin.to_owned(), account.to_owned(), channel.to_owned()))
            .map(|(_, path)| path.as_str())
    }

    pub(crate) fn through(&self, origin: &str, account: &str, channel: &str) -> Option<u64> {
        self.covered.get(&(origin.to_owned(), account.to_owned(), channel.to_owned())).copied()
    }

    fn withdraw(&mut self, key: &StreamKey) {
        self.complete.remove(key);
        self.covered.remove(key);
    }

    /// Requests name their actual unfiltered path and cursor. The source declaration and the
    /// feed grammar both have to agree; a terminal response by itself cannot start a walk.
    /// A request read whole is also stated as a witness ([`crate::fold::RequestWitness`]): what
    /// it asked of whom and where its reply arrives, from which a reader times it.
    pub fn request(
        &mut self,
        env: &Envelope,
        own: Option<codec::CaptureRecord>,
        view: &View,
    ) -> Result<(Vec<Event>, Option<crate::fold::RequestWitness>), DecodeError> {
        if own != Some(codec::CaptureRecord::HistoryRequest) {
            return Ok((Vec::new(), None));
        }
        let Record::Frame {
            stream_id,
            origin,
            channel,
            account,
            direction,
            payload,
            ..
        } = &env.record
        else {
            return Err(DecodeError::new(
                "capture",
                "history/request",
                "a history request recorded as no frame",
            ));
        };
        let error = |detail: &str| DecodeError::new(origin, channel, detail);
        if *direction != Direction::Out {
            return Err(error("a history request recorded as received"));
        }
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
        let witness = crate::fold::RequestWitness {
            stream_id: *stream_id,
            origin: native_origin.to_owned(),
            account: account.clone(),
            channel: native_channel.to_owned(),
        };
        let path = text("base_path")?;
        let target = text("target")?;
        let walk_id = text("walk_id")?;
        // A walk that follows a cursor states its parameter and page size; one reply of a
        // single-document endpoint has neither.
        let cursor_param = value.get("cursor_param").and_then(Value::as_str).filter(|s| !s.is_empty());
        let page = value
            .get("page")
            .and_then(Value::as_u64)
            .filter(|n| *n > 0)
            .ok_or_else(|| error("invalid history page"))?;
        let limit = value.get("limit").and_then(Value::as_u64);
        let cursor = match value.get("cursor") {
            Some(Value::Null) => None,
            Some(Value::String(s)) if !s.is_empty() => Some(s.clone()),
            _ => return Err(error("invalid history cursor")),
        };
        let at = utc_from_wall_ns(env.stamp.wall_ns);
        // The first request of a walk whose endpoint states a whole set opens that set.
        let states_whole_set = view.feed_manifest(native_origin, &at).is_some_and(|manifest| {
            manifest.rest_endpoints.iter().any(|endpoint| {
                endpoint.channel == native_channel
                    && endpoint.path == path
                    && endpoint.states_whole_set.is_some()
            })
        });
        if states_whole_set && page == 1 && cursor.is_none() {
            self.whole_set_starts.insert(
                (*stream_id, native_origin.to_owned(), account.clone(), native_channel.to_owned()),
                (env.seq.0, path.to_owned()),
            );
        }
        let naming: Vec<_> = view
            .venue_terms()
            .values()
            .filter(|declaration| {
                declaration.origin == native_origin
                    && is_term_active_at(declaration, &at)
                    && matches!(&declaration.rule, VenueTermRule::CashHistoryStreams(spec)
                    if spec.unfiltered_paths.contains_key(native_channel))
            })
            .collect();
        // A walk of a stream no cash-history declaration names is an ordinary traversal: no
        // completion can rest on it, and nothing here tracks it.
        if naming.is_empty() {
            return Ok((Vec::new(), Some(witness)));
        }
        let declarations: Vec<_> = naming
            .into_iter()
            .filter(|declaration| {
                matches!(&declaration.rule, VenueTermRule::CashHistoryStreams(spec)
                    if spec.unfiltered_paths.get(native_channel).is_some_and(|p| p == path))
            })
            .collect();
        if declarations.is_empty() {
            return Err(error(&format!(
                "history request for {native_channel} walks {path}, which no cash-history \
                 declaration of {native_origin} names as that stream's unfiltered path"
            )));
        }
        if declarations.len() != 1 {
            return Err(error("ambiguous history coverage declaration"));
        }
        let Some(governing) = retained_governing_source(view, declarations[0]) else {
            return Err(error(&unretained(view, declarations[0])));
        };
        let position_inventory = matches!(&declarations[0].rule, VenueTermRule::CashHistoryStreams(spec) if spec.position_inventory_stream.as_deref() == Some(native_channel));
        let Some(manifest) = view.feed_manifest(native_origin, &at) else {
            return Err(error(&format!(
                "{native_origin} has no feed manifest active at the request, so the walk's \
                 endpoint cannot be held to a declared one"
            )));
        };
        let endpoints: Vec<_> = manifest
            .rest_endpoints
            .iter()
            .filter(|endpoint| endpoint.channel == native_channel && endpoint.path == path)
            .collect();
        if endpoints.len() != 1 {
            return Err(error("history request has no unique declared endpoint"));
        }
        let endpoint = endpoints[0];
        let (declared_param, declared_limit, base, parent) = match &endpoint.pagination {
            PaginationSpec::Cursor {
                cursor_param,
                limit,
                ..
            } => {
                if value.get("wallet").is_some() || value.get("roster").is_some() {
                    return Err(error("foreign wallet scope"));
                }
                (cursor_param, *limit, path.to_owned(), None)
            }
            PaginationSpec::PerAccountWallet {
                path_template,
                cursor_param,
                limit,
                ..
            } => {
                if path_template != path {
                    return Err(error("wallet template differs from declared path"));
                }
                let wallet = text("wallet")?;
                let roster_id = text("roster")?;
                let stream = view
                    .cash_history_spec(native_origin, &at)
                    .and_then(|s| s.balance_stream.as_ref())
                    .ok_or_else(|| error("no declared wallet scope"))?;
                let key = (native_origin.to_owned(), account.clone(), stream.clone());
                let roster = self
                    .complete
                    .get(&key)
                    .filter(|r| {
                        r.id == roster_id
                            && r.source_cut < env.seq.0
                            && r.wallets.contains_key(wallet)
                    })
                    .ok_or_else(|| error("wallet outside completed roster"))?;
                (
                    cursor_param,
                    *limit,
                    crate::wallets::target(path_template, wallet).map_err(error)?,
                    Some((key, roster, wallet)),
                )
            }
            // A single-document endpoint states its history in one reply, which `response`
            // binds as a statement; there is no walk to follow.
            PaginationSpec::Single => return Ok((Vec::new(), Some(witness))),
            PaginationSpec::Offset { .. } | PaginationSpec::PageToken { .. } => {
                return Err(error(&format!(
                    "{native_channel} is declared with a pagination the walk tracker does not \
                     follow, so no traversal of it can complete"
                )));
            }
        };
        let (Some(cursor_param), Some(limit)) = (cursor_param, limit) else {
            return Err(error("a walk's request states no cursor parameter or page size"));
        };
        if declared_param != cursor_param || u64::from(declared_limit) != limit {
            return Err(error("history request changes declared unfiltered scope"));
        }
        let separator = if base.split_once('?').is_some() {
            '&'
        } else {
            '?'
        };
        let expected = match &cursor {
            None => format!("{base}{separator}limit={limit}"),
            Some(cursor) => format!(
                "{base}{separator}limit={limit}&{cursor_param}={}",
                escape(cursor)
            ),
        };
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
        // A request for the very page the walk is waiting on, asked again after the first went
        // unanswered, continues the walk: capture asks a recorded walk's lost page again (a
        // throttle, a failing server, a dropped connection) rather than giving the walk up. Any
        // other request while one is unanswered starts over, as a new walk does.
        let asked_again = self.pending.get(&key).is_some_and(|pending| {
            pending.walk_id == walk_id && pending.page == page && pending.cursor == cursor
        });
        if self.pending.remove(&key).is_some() && !asked_again {
            self.walks.remove(&key);
        }
        if page == 1 && cursor.is_none() {
            let mut sources = vec![governing];
            let children = parent.as_ref().map(|(roster, r, _)| {
                sources.extend(r.sources.iter().cloned());
                Children {
                    roster: roster.clone(),
                    at: r.source_cut,
                    remaining: r.wallets.clone(),
                }
            });
            self.walks.insert(
                key.clone(),
                Walk {
                    wallets: crate::wallets::Roster::new(),
                    children,
                    id: walk_id.to_owned(),
                    next_page: 1,
                    next_cursor: None,
                    seen_cursors: BTreeSet::new(),
                    sources,
                    positions: BTreeMap::new(),
                    first_request_cut: env.seq.0,
                },
            );
        }
        let Some(walk) = self.walks.get(&key) else {
            return Err(error("history starts after first page"));
        };
        let valid_scope = match (&walk.children, parent) {
            (None, None) => true,
            (Some(c), Some((roster, r, id))) => {
                c.roster == roster
                    && c.at == r.source_cut
                    && c.remaining.first_key_value().is_some_and(|(k, _)| k == id)
            }
            (None, Some(_)) | (Some(_), None) => false,
        };
        if !valid_scope
            || walk.id != walk_id
            || walk.next_page != page
            || walk.next_cursor != cursor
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
                pagination: endpoint.pagination.clone(),
                roster: endpoint.extract_wallet_uuids,
                source: doc.version().clone(),
                position_inventory,
            },
        );
        Ok((vec![doc.into_stored_account_event(native_origin, account)], Some(witness)))
    }

    pub fn response(
        &mut self,
        env: &Envelope,
        decoded: bool,
        events: &[Event],
        view: &View,
    ) -> Result<Responded, DecodeError> {
        let mut revisions = Vec::new();
        let events = self.respond(env, decoded, events, view, &mut revisions)?;
        Ok(Responded { events, revisions })
    }

    fn respond(
        &mut self,
        env: &Envelope,
        decoded: bool,
        events: &[Event],
        view: &View,
        revisions: &mut Vec<Revision>,
    ) -> Result<Vec<Event>, DecodeError> {
        let Record::Frame {
            stream_id,
            origin,
            channel,
            account,
            direction: Direction::In,
            payload,
            ..
        } = &env.record
        else {
            return Ok(Vec::new());
        };
        let pending_req = if self.pending.is_empty() {
            None
        } else {
            let key = (*stream_id, origin.clone(), account.clone(), channel.clone());
            self.pending.remove(&key).map(|req| (key, req))
        };
        let Some((key, request)) = pending_req else {
            // A statement the keeper delivers whole, in one frame and outside any walk (an IBKR
            // Flex statement), on a stream the origin's cash-history declaration names: record
            // its identity per account, so a redelivery of the same bytes changes nothing.
            if !decoded {
                return Ok(Vec::new());
            }
            let at = utc_from_wall_ns(env.stamp.wall_ns);
            if !view
                .cash_history_spec(origin, &at)
                .is_some_and(|spec| spec.history_streams.iter().any(|s| s == channel))
            {
                return Ok(Vec::new());
            }
            let digest = view::source::sha256_digest(payload);
            for statement_account in statement_accounts(origin, events) {
                let id = statement_id(origin, &statement_account, &digest);
                let stream = (origin.clone(), statement_account, channel.clone());
                // Recorded once, with no sources: a statement delivered whole is its own source.
                if view.history_revision(&stream, &id).is_none()
                    && !revisions.iter().any(|r| r.stream == stream && r.id == id)
                {
                    self.covered.insert(stream.clone(), env.seq.0);
                    revisions.push(Revision { stream, id, sources: Vec::new() });
                }
            }
            return Ok(Vec::new());
        };
        let error = |detail: &str| DecodeError::new(origin, channel, detail);
        let Some(mut walk) = self.walks.remove(&key) else {
            return Err(error("history response lost its request"));
        };
        if !decoded {
            self.withdraw(&(origin.clone(), account.clone(), channel.clone()));
            return Ok(Vec::new());
        }
        if request.key != key
            || request.walk_id != walk.id
            || request.page != walk.next_page
            || request.cursor != walk.next_cursor
        {
            return Err(error("history response disagrees with pending request"));
        }
        let value: Value =
            serde_json::from_slice(payload).map_err(|_| error("invalid history response JSON"))?;
        if request.roster {
            crate::wallets::add_page(&mut walk.wallets, &value).map_err(error)?;
        }
        let (finished, next) = match &request.pagination {
            PaginationSpec::Cursor {
                cursor_field,
                eof_field,
                has_next_field,
                end_cursor,
                ..
            } => {
                let flag = |field: &Option<String>| {
                    field
                        .as_ref()
                        .map(|k| {
                            value.get(k).and_then(Value::as_bool).ok_or_else(|| {
                                error("history response missing declared pagination flag")
                            })
                        })
                        .transpose()
                };
                let eof = flag(eof_field)?;
                let more = flag(has_next_field)?;
                let next = match value.get(cursor_field) {
                    None | Some(Value::Null) => None,
                    Some(Value::String(s)) if s.is_empty() || end_cursor.as_ref() == Some(s) => None,
                    Some(Value::String(s)) => Some(s.clone()),
                    _ => return Err(error("history response cursor has wrong type")),
                };
                if eof.is_some() && eof == more {
                    self.withdraw(&(origin.clone(), account.clone(), channel.clone()));
                    return Err(error("keeper continuation flags disagree"));
                }
                let finished = eof == Some(true)
                    || more == Some(false)
                    || (eof.is_none() && more.is_none() && next.is_none());
                if !finished && next.is_none() {
                    return Err(error(
                        "history response has neither continuation nor explicit EOF",
                    ));
                }
                (finished, next)
            }
            PaginationSpec::PerAccountWallet {
                cursor_path, limit, ..
            } => {
                let c = walk
                    .children
                    .as_mut()
                    .ok_or_else(|| error("missing parent wallet walk"))?;
                if self
                    .complete
                    .get(&c.roster)
                    .is_none_or(|r| r.source_cut != c.at)
                {
                    return Err(error("wallet roster changed during traversal"));
                }
                let (_, unit) = c
                    .remaining
                    .first_key_value()
                    .ok_or_else(|| error("unrequested wallet"))?;
                let next = crate::wallets::next(
                    &value,
                    cursor_path,
                    request.cursor.as_deref(),
                    *limit,
                    unit,
                )
                .map_err(error)?;
                if next.is_none() {
                    c.remaining.pop_first();
                    walk.seen_cursors.clear();
                }
                (c.remaining.is_empty(), next)
            }
            PaginationSpec::Single
            | PaginationSpec::Offset { .. }
            | PaginationSpec::PageToken { .. } => return Err(error("unexpected history grammar")),
        };
        let doc = document("history-response", origin, account, channel, payload);
        for event in events {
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
        let mut emitted = Vec::new();
        if finished {
            let stream = (origin.clone(), account.clone(), channel.clone());
            if let Some(previous) = view.history_revision(&stream, &walk.id) {
                if previous != walk.sources.as_slice() {
                    self.withdraw(&stream);
                    return Err(error(
                        "conflicting responses for a completed keeper acquisition",
                    ));
                }
            } else {
                revisions.push(Revision {
                    stream: stream.clone(),
                    id: walk.id.clone(),
                    sources: walk.sources.clone(),
                });
                self.withdraw(&stream);
                if request.position_inventory {
                    let mut attestations: Vec<(Agreement, u64)> =
                        walk.positions.values().cloned().collect();
                    // A complete inventory states every position the account holds. A position
                    // last attested nonzero before this walk began, which nothing moved during
                    // the walk and which the walk omits, is zero as of the walk's last page.
                    if let Some(held) = view.account_positions(origin, account) {
                        for (key, position) in &held.positions {
                            let stale = position.attestation.as_ref().is_some_and(|attested| {
                                !attested.qty.is_zero() && attested.cut < walk.first_request_cut
                            }) && position
                                .received
                                .values()
                                .all(|received| *received < walk.first_request_cut);
                            if stale && !walk.positions.contains_key(key) {
                                emitted.push(Event::PositionEvidence {
                                    origin: origin.clone(),
                                    account: account.clone(),
                                    fact: PositionFact::AbsentFromInventory {
                                        listing: position.listing.clone(),
                                        inventory_source: doc.version().clone(),
                                        source_cut: env.seq.0,
                                        source_stamp: view::Stamp {
                                            wall_ns: env.stamp.wall_ns,
                                            monotonic_ns: env.stamp.monotonic_ns,
                                        },
                                    },
                                });
                                attestations.push((position.listing.clone(), env.seq.0));
                            }
                        }
                    }
                    emitted.push(Event::PositionEvidence {
                        origin: origin.clone(),
                        account: account.clone(),
                        fact: PositionFact::Inventory { attestations },
                    });
                }
                self.covered.insert(stream.clone(), walk.first_request_cut);
                self.complete.insert(
                    stream,
                    Completion {
                        wallets: walk.wallets,
                        id: walk.id,
                        sources: walk.sources,
                        source_cut: env.seq.0,
                    },
                );
            }
        } else {
            if next
                .as_ref()
                .is_some_and(|c| !walk.seen_cursors.insert(c.clone()))
            {
                return Err(error("history cursor cycle"));
            }
            walk.next_page = walk
                .next_page
                .checked_add(1)
                .ok_or_else(|| error("history page overflow"))?;
            walk.next_cursor = next;
            self.walks.insert(key, walk);
        }
        emitted.insert(0, doc.into_stored_account_event(origin, account));
        Ok(emitted)
    }
}

// ---- The byte form of this module's state (`view::encoding`), which the fold's snapshot is
// made of. Each statement is checked against its type: a field or variant added and not
// stated here stops the build at the statement that lacks it.
view::encoded_record!(Request { key, walk_id, page, cursor, pagination, roster, source, position_inventory });
view::encoded_record!(Children { roster, at, remaining });
view::encoded_record!(Walk { wallets, children, id, next_page, next_cursor, seen_cursors, sources, positions, first_request_cut });
view::encoded_record!(Completion { wallets, id, sources, source_cut });
view::encoded_record!(HistoryCompiler { pending, walks, complete, covered, whole_set_starts });
