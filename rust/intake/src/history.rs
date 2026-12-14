//! Source-licensed whole-account coverage from recorded request/response cursor lineage.

mod postings;
use codec::accounting::{identity, retained_governing_source};
use codec::DecodeError;
use exact::conservation::{CoverageRequirement, HistoryCoverage};
use exact::name::{Agreement, Scoped, Source};
use exact::schema::SourceVersion;
use postings::Rows;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use tape::record::{Direction, Envelope, Record};
use view::terms::{is_term_active_at, utc_from_wall_ns};
use view::{
    AccountFact, Event, Key, PaginationSpec, PositionFact, RetainedSourceDocument, VenueTermRule,
    View,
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
    rows: Rows,
    id: String,
    next_page: u64,
    next_cursor: Option<String>,
    seen_cursors: BTreeSet<String>,
    sources: Vec<SourceVersion>,
    attestations: BTreeMap<Key, u64>,
    positions: BTreeMap<Key, (Agreement, u64)>,
    first_request_cut: u64,
}

struct Completion {
    wallets: crate::wallets::Roster,
    rows: Rows,
    id: String,
    sources: Vec<SourceVersion>,
    attestations: BTreeMap<Key, u64>,
    positions: BTreeMap<Key, (Agreement, u64)>,
    has_position_inventory: bool,
    first_request_cut: u64,
    source_cut: u64,
    source_stamp: view::Stamp,
    ending_source: SourceVersion,
}

#[derive(Default)]
pub(crate) struct HistoryCompiler {
    pending: BTreeMap<RequestKey, Request>,
    walks: BTreeMap<RequestKey, Walk>,
    complete: BTreeMap<StreamKey, Completion>,
    // Never refresh a cursor walk on redelivery, including A -> B -> A.
    revisions: BTreeMap<(StreamKey, String), Vec<SourceVersion>>,
    retired: Vec<(StreamKey, SourceVersion)>,
    /// For each walk of an endpoint that states a whole set, keyed (stream, origin, account,
    /// channel): the receipt cut of its first request (page 1, no cursor), where a completed walk's
    /// set begins.
    whole_set_starts: BTreeMap<(u64, String, String, String), u64>,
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

impl HistoryCompiler {
    /// A re-delivered statement is a new document receipt, even across a
    /// restart. Its older snapshot must not overwrite the broker's current
    /// cash, inventory or account terms before the history fold sees it.
    pub fn retain_new_statement_facts(
        &self,
        origin: &str,
        channel: &str,
        payload: &[u8],
        events: &mut Vec<Event>,
    ) {
        let mut repeated = BTreeSet::new();
        for event in events.iter() {
            if let Event::HistoryWindow {
                account,
                stream,
                window: view::ReconciliationWindow::CompleteFromGenesis,
                ..
            } = event
            {
                if stream == channel {
                    let key = (origin.to_owned(), account.clone(), stream.clone());
                    let id = statement_id(origin, account, &view::source::sha256_digest(payload));
                    if self.revisions.contains_key(&(key, id)) {
                        repeated.insert(account.clone());
                    }
                }
            }
        }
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
                | Event::HistoryWindow { account, .. }
                | Event::Fill { account, .. } if repeated.contains(account)
            )
        });
    }

    pub fn end_session(&mut self) {
        // A response after reconnect cannot complete the prior socket's request.
        self.pending.clear();
        self.walks.clear();
        self.complete.clear();
        self.whole_set_starts.clear();
    }

    /// The cut of the first request of the walk whose completion `stream`'s marker for `origin`,
    /// `account` and `channel` states, where this fold saw it: the walk's set is the venue's whole
    /// set as of that request. Taken once, by the completion.
    pub fn take_whole_set_start(
        &mut self,
        stream: u64,
        origin: &str,
        account: &str,
        channel: &str,
    ) -> Option<u64> {
        self.whole_set_starts
            .remove(&(stream, origin.to_owned(), account.to_owned(), channel.to_owned()))
    }

    fn withdraw(&mut self, key: &StreamKey) {
        if let Some(previous) = self.complete.remove(key) {
            self.retired.push((key.clone(), previous.ending_source));
        }
    }

    /// The keeper histories superseded since the last call, for the fold to retire in the view.
    pub fn take_superseded(&mut self) -> Vec<(String, String, SourceVersion)> {
        self.retired
            .drain(..)
            .map(|((origin, account, _), version)| (origin, account, version))
            .collect()
    }

    /// Requests name their actual unfiltered path and cursor. The source declaration and the
    /// feed grammar both have to agree; a terminal response by itself cannot start a walk.
    pub fn request(
        &mut self,
        env: &Envelope,
        own: Option<codec::CaptureRecord>,
        view: &View,
    ) -> Result<Vec<Event>, DecodeError> {
        if own != Some(codec::CaptureRecord::HistoryRequest) {
            return Ok(Vec::new());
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
        let path = text("base_path")?;
        let target = text("target")?;
        let walk_id = text("walk_id")?;
        let cursor_param = text("cursor_param")?;
        let page = value
            .get("page")
            .and_then(Value::as_u64)
            .filter(|n| *n > 0)
            .ok_or_else(|| error("invalid history page"))?;
        let limit = value
            .get("limit")
            .and_then(Value::as_u64)
            .ok_or_else(|| error("missing history limit"))?;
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
                env.seq.0,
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
            return Ok(Vec::new());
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
            PaginationSpec::Single => return Ok(Vec::new()),
            PaginationSpec::Offset { .. } | PaginationSpec::PageToken { .. } => {
                return Err(error(&format!(
                    "{native_channel} is declared with a pagination the walk tracker does not \
                     follow, so no traversal of it can complete"
                )));
            }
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
        if self.pending.remove(&key).is_some() {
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
                    rows: Rows::default(),
                    id: walk_id.to_owned(),
                    next_page: 1,
                    next_cursor: None,
                    seen_cursors: BTreeSet::new(),
                    sources,
                    positions: BTreeMap::new(),
                    first_request_cut: env.seq.0,
                    attestations: view
                        .accounts()
                        .values()
                        .filter(|ledger| {
                            ledger.origin == native_origin && ledger.account == *account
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
        Ok(vec![doc.into_account_event(native_origin, account)])
    }

    pub fn response(
        &mut self,
        env: &Envelope,
        decoded: bool,
        events: &[Event],
        view: &View,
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
            // Single-frame keeper-signed inception statements (e.g., IBKR Flex Activity XML with
            // `fromDate <= dateOpened` or `period=Inception`): record completion strictly when an
            // active, retained `cash_history_streams` declaration licenses this stream and bind
            // ONLY attestations/positions carried inside the same keeper-signed statement frame
            // (never fabricating coverage for later external attestations past `toDate`).
            if !decoded
                || !events
                    .iter()
                    .any(|ev| matches!(ev, Event::HistoryWindow { .. }))
            {
                return Ok(Vec::new());
            }
            let at = utc_from_wall_ns(env.stamp.wall_ns);
            let declarations: Vec<_> = view
                .venue_terms()
                .values()
                .filter(|decl| {
                    decl.origin == *origin
                        && is_term_active_at(decl, &at)
                        && matches!(&decl.rule, VenueTermRule::CashHistoryStreams(spec)
                            if spec.supports_genesis_from_api
                                && spec.required_streams.iter().any(|s| s == channel))
                })
                .collect();
            // A statement of a stream no genesis declaration requires binds nothing here.
            if declarations.is_empty() {
                return Ok(Vec::new());
            }
            let error = |detail: &str| DecodeError::new(origin, channel, detail);
            if declarations.len() != 1 {
                return Err(error("ambiguous history coverage declaration"));
            }
            let Some(governing) = retained_governing_source(view, declarations[0]) else {
                return Err(error(&unretained(view, declarations[0])));
            };
            let mut inception_accounts: BTreeSet<String> = BTreeSet::new();
            let mut non_inception_accounts: BTreeSet<String> = BTreeSet::new();
            for ev in events {
                if let Event::HistoryWindow {
                    origin: ev_o,
                    account: ev_a,
                    stream,
                    window,
                    ..
                } = ev
                {
                    if ev_o == origin && stream == channel && !ev_a.is_empty() {
                        match window {
                            view::ReconciliationWindow::CompleteFromGenesis => {
                                inception_accounts.insert(ev_a.clone());
                            }
                            view::ReconciliationWindow::CompleteTraversal
                            | view::ReconciliationWindow::Unestablished
                            | view::ReconciliationWindow::FromWitnessedOpening { .. } => {
                                non_inception_accounts.insert(ev_a.clone());
                            }
                        }
                    }
                }
            }
            // Never conflate conflicting windows for the same account within one multi-statement frame.
            inception_accounts.retain(|a| !non_inception_accounts.contains(a));
            if inception_accounts.is_empty() {
                return Ok(Vec::new());
            }
            let mut emitted = Vec::new();
            let stamp = view::Stamp {
                wall_ns: env.stamp.wall_ns,
                monotonic_ns: env.stamp.monotonic_ns,
            };
            for stmt_acct in inception_accounts {
                let doc = document("history-response", origin, &stmt_acct, channel, payload);
                let mut attestations = BTreeMap::new();
                let mut positions = BTreeMap::new();
                let mut witnessed_inventory = false;
                for ev in events {
                    match ev {
                        Event::BalanceAttested {
                            origin: b_o,
                            account: b_a,
                            asset,
                            total_cash: Some(_),
                            ..
                        } if b_o == origin && b_a == &stmt_acct => {
                            attestations.insert(view::scoped_key(asset.id()), env.seq.0);
                        }
                        Event::PositionAttested {
                            origin: p_o,
                            account: p_a,
                            listing,
                            ..
                        } if p_o == origin && p_a == &stmt_acct => {
                            positions.insert(
                                view::scoped_key(listing.id()),
                                (listing.clone(), env.seq.0),
                            );
                        }
                        Event::PositionEvidence {
                            origin: p_o,
                            account: p_a,
                            fact: PositionFact::Inventory { .. },
                        } if p_o == origin && p_a == &stmt_acct => {
                            witnessed_inventory = true;
                        }
                        Event::ListingDeclared { .. }
                        | Event::AgreementTerms { .. }
                        | Event::AccountTerms { .. }
                        | Event::AccountLifecycle { .. }
                        | Event::AccountSourceServed { .. }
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
                        | Event::HistoryWindow { .. }
                        | Event::Fill { .. }
                        | Event::OrderState { .. }
                        | Event::SourceServed { .. }
                        | Event::SourceUnavailable { .. }
                        | Event::Maintenance { .. }
                        | Event::WordStated { .. }
                        | Event::OrderSubmitted { .. }
                        | Event::OrderDispatched { .. }
                        | Event::ForecastIssued { .. }
                        | Event::AccountEvidence { .. }
                        | Event::PositionEvidence { .. } => {}
                    }
                }
                let walk_id = statement_id(origin, &stmt_acct, &doc.version().digest);
                let mut rows = Rows::default();
                rows.observe(origin, &stmt_acct, events)
                    .map_err(|detail| DecodeError::new(origin, channel, detail))?;
                let stream_key = (origin.clone(), stmt_acct.clone(), channel.clone());
                // The same signed statement can be delivered in multiple
                // sessions. Keep its original economic horizon for both
                // cash and positions, even after an intervening revision.
                let revision = (stream_key.clone(), walk_id.clone());
                if self.revisions.contains_key(&revision) {
                    emitted.push(doc.into_account_event(origin, &stmt_acct));
                    continue;
                }
                self.revisions.insert(revision, vec![doc.version().clone()]);
                self.withdraw(&stream_key);
                self.complete.insert(
                    stream_key,
                    Completion {
                        wallets: crate::wallets::Roster::new(),
                        rows,
                        id: walk_id,
                        sources: vec![governing.clone(), doc.version().clone()],
                        attestations,
                        positions,
                        has_position_inventory: witnessed_inventory,
                        first_request_cut: env.seq.0,
                        source_cut: env.seq.0,
                        source_stamp: stamp,
                        ending_source: doc.version().clone(),
                    },
                );
                emitted.push(doc.into_account_event(origin, &stmt_acct));
            }
            return Ok(emitted);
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
                    Some(Value::String(s)) if s.is_empty() => None,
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
        walk.rows.observe(origin, account, events).map_err(error)?;
        walk.sources.push(request.source);
        walk.sources.push(doc.version().clone());
        let mut emitted = Vec::new();
        if finished {
            let stream = (origin.clone(), account.clone(), channel.clone());
            let revision = (stream.clone(), walk.id.clone());
            if let Some(previous) = self.revisions.get(&revision) {
                if previous != &walk.sources {
                    self.withdraw(&stream);
                    return Err(error(
                        "conflicting responses for a completed keeper acquisition",
                    ));
                }
            } else {
                self.revisions.insert(revision, walk.sources.clone());
                self.withdraw(&stream);
                // A verified cursor chain is evidence of traversal even
                // when its publisher does not license inception coverage.
                let at = utc_from_wall_ns(env.stamp.wall_ns);
                if let Some(spec) = view.cash_history_spec(origin, &at).filter(|s| {
                    !s.supports_genesis_from_api && s.required_streams.contains(channel)
                }) {
                    for ledger in view
                        .accounts()
                        .values()
                        .filter(|l| l.origin == *origin && l.account == *account)
                    {
                        emitted.push(Event::HistoryWindow {
                            origin: origin.clone(),
                            account: account.clone(),
                            asset: ledger.asset.clone(),
                            stream: channel.clone(),
                            required_streams: spec.required_streams.clone(),
                            window: view::ReconciliationWindow::CompleteTraversal,
                        });
                    }
                }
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
                        wallets: walk.wallets,
                        rows: walk.rows,
                        id: walk.id,
                        sources: walk.sources,
                        attestations: walk.attestations,
                        positions: walk.positions,
                        has_position_inventory: request.position_inventory,
                        first_request_cut: walk.first_request_cut,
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
        emitted.insert(0, doc.into_account_event(origin, account));
        Ok(emitted)
    }

    pub fn coverage(&self, view: &View, receipt_cut: u64) -> Vec<Event> {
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
            let mut histories = Vec::new();
            let mut ids = Vec::new();
            let mut required = Vec::new();
            let mut observed = Vec::new();
            for channel in &spec.required_streams {
                let Some(completion) = self.complete.get(&(
                    ledger.origin.clone(),
                    ledger.account.clone(),
                    channel.clone(),
                )) else {
                    break;
                };
                if completion
                    .attestations
                    .get(&view::scoped_key(ledger.asset.id()))
                    != Some(&attestation_cut)
                {
                    break;
                }
                sources.extend(completion.sources.iter().cloned());
                histories.push(completion);
                ids.push(completion.id.as_str());
                let stream = identity(&[&ledger.origin, channel]);
                required.push(CoverageRequirement {
                    stream,
                    through: attestation_cut,
                });
                observed.push(HistoryCoverage {
                    stream,
                    from_inception: true,
                    through: attestation_cut,
                });
            }
            if required.len() != spec.required_streams.len() {
                continue;
            }
            // A report alone never extends the posting horizon. Only an
            // independent licensed traversal of ALL streams anchored to
            // this exact total and started after the complete report may
            // also carry its split balance coordinates. A self-contained
            // statement cannot lend coverage to a separate observation.
            if let Some(summary) = view.summary_delivery(ledger) {
                if histories
                    .iter()
                    .all(|h| h.first_request_cut > summary.window.end.seq)
                {
                    for row in
                        std::iter::once(&summary.available).chain(summary.net_liquidation.as_ref())
                    {
                        if let Some(s) = ledger.attestation_sources.get(&row.seq).filter(|s| {
                            s.digest == row.digest && view.retained_account_evidence(s).is_some()
                        }) {
                            sources.push(s.clone());
                        }
                    }
                }
            }
            let completion_id = identity(&ids);
            if ledger.inception_completions.contains_key(&completion_id)
                || !postings::cash_matches(
                    ledger,
                    &histories,
                    &self.complete,
                    &spec.required_streams,
                    view.cut_u64(),
                )
            {
                continue;
            }
            events.push(Event::AccountEvidence {
                origin: ledger.origin.clone(),
                account: ledger.account.clone(),
                asset: ledger.asset.clone(),
                fact: AccountFact::InceptionCoverage {
                    completion_id,
                    required,
                    observed,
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
            let Some(inventory) =
                self.complete
                    .get(&(origin.clone(), account.clone(), channel.clone()))
            else {
                continue;
            };
            if !inventory.has_position_inventory {
                continue;
            }
            // Never relabel a later independent enumeration as part of
            // an earlier history merely because both inventories were empty.
            if ledger.inventory_cut.is_some_and(|cut| {
                cut > inventory.source_cut
                    || (cut == inventory.source_cut && ledger.covered_inventory_cut == Some(cut))
            }) {
                continue;
            }
            let mut histories = Vec::new();
            let mut sources = inventory.sources.clone();
            let mut required = Vec::new();
            let mut observed = Vec::new();
            for history_channel in &spec.required_streams {
                let Some(history) =
                    self.complete
                        .get(&(origin.clone(), account.clone(), history_channel.clone()))
                else {
                    break;
                };
                if history.first_request_cut < inventory.source_cut {
                    break;
                }
                histories.push(&history.rows);
                sources.extend(history.sources.iter().cloned());
                let stream = identity(&[origin, history_channel]);
                required.push(CoverageRequirement {
                    stream,
                    through: inventory.source_cut,
                });
                observed.push(HistoryCoverage {
                    stream,
                    from_inception: true,
                    through: inventory.source_cut,
                });
            }
            if required.len() != spec.required_streams.len() || required.is_empty() {
                continue;
            }
            if !postings::positions_match(ledger, &histories) {
                continue;
            }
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
            let mut stale_inventory = false;
            // A complete current portfolio inventory is also the issuer's zero assertion for a
            // previously recorded instrument omitted from that inventory. Preserve the raw
            // inventory's source cut rather than pretending it arrived with later backfill.
            for (key, position) in &ledger.positions {
                if !inventory.positions.contains_key(key) {
                    if position
                        .attestation
                        .as_ref()
                        .is_some_and(|attestation| attestation.cut > inventory.source_cut)
                    {
                        stale_inventory = true;
                        break;
                    }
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
            if stale_inventory {
                continue;
            }
            events.extend(position_events);
            events.push(Event::PositionEvidence {
                origin: origin.clone(),
                account: account.clone(),
                fact: PositionFact::Inventory { attestations },
            });
            events.push(Event::PositionEvidence {
                origin: origin.clone(),
                account: account.clone(),
                fact: PositionFact::InceptionCoverage {
                    required,
                    observed,
                    inventory_cut: receipt_cut,
                    sources,
                },
            });
        }
        events
    }
}
