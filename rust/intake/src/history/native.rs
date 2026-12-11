//! Original custodian receipt protocol. An EOF alone carries no inception claim. The retained
//! Began record, actual runtime stream map, recorded endpoint grammar, authenticated inventory,
//! every cursor transition, and producer completion assertion jointly bind a traversal.
//!
//! The binary digest identifies the actual producer. It is not asserted to equal a source
//! revision or a reproducible build; the separately retained source defines the receipt format.

use std::collections::{BTreeMap, BTreeSet};

use exact::schema::SourceVersion;
use serde_json::Value;
use tape::record::{Direction, Envelope, Record};
use view::{Event, FeedManifestSpec, FeedPriority, PaginationSpec, PositionFact, View};

use super::{Completion, HistoryCompiler, Key, OrderMembers, RequestKey, StreamKey, document};

type AccountKey = (String, String);

struct Inventory {
    wallets: Vec<(String, Key)>,
    source_cut: u64,
    source_stamp: view::Stamp,
    sources: Vec<SourceVersion>,
    attestations: BTreeMap<Key, u64>,
    endpoint_path: String,
}

struct WalletWalk {
    inventory_cut: u64,
    wallet: usize,
    next_cursor: Option<String>,
    seen: BTreeSet<String>,
    sources: Vec<SourceVersion>,
    start_cut: u64,
}

struct CursorWalk {
    sources: Vec<SourceVersion>,
    seen: BTreeSet<String>,
    start_cut: u64,
    attestations: BTreeMap<Key, u64>,
    positions: BTreeMap<Key, (exact::name::Agreement, u64)>,
    orders: OrderMembers,
}

#[derive(Default)]
pub(super) struct NativeReceipts {
    producer: Option<SourceVersion>,
    runtime: Option<SourceVersion>,
    streams: BTreeMap<(String, u64), String>,
    configs: BTreeMap<String, (FeedManifestSpec, SourceVersion)>,
    inventories: BTreeMap<AccountKey, Inventory>,
    wallet_walks: BTreeMap<StreamKey, WalletWalk>,
    cursor_walks: BTreeMap<RequestKey, CursorWalk>,
    completed_cursor_walks: BTreeSet<RequestKey>,
}

fn optional_text(value: Option<&Value>) -> Result<Option<String>, &'static str> {
    match value {
        Some(Value::Null) => Ok(None),
        Some(Value::String(text)) if text.is_empty() => Ok(None),
        Some(Value::String(text)) => Ok(Some(text.clone())),
        None | Some(Value::Bool(_) | Value::Number(_) | Value::Array(_) | Value::Object(_)) => {
            Err("receipt omitted its native pagination field")
        }
    }
}

impl HistoryCompiler {
    pub fn native_receipt(
        &mut self,
        env: &Envelope,
        view: &View,
        decoded: bool,
    ) -> Result<Vec<Event>, codec::DecodeError> {
        let error = |message: &str| codec::DecodeError::new("capture", "native/history", message);
        if let Record::Began { .. } = &env.record {
            let bytes = tape::record::encode_envelope(env)
                .map_err(|_| error("cannot retain actual producer record"))?;
            let record = document("capture-producer", "capture", "", "began", &bytes);
            self.native = NativeReceipts::default();
            self.native.producer = Some(record.version().clone());
            return Ok(vec![record.into_event()]);
        }
        let Record::Frame {
            stream_id,
            origin,
            channel,
            account,
            direction: Direction::In,
            kind,
            payload,
        } = &env.record
        else {
            return Ok(Vec::new());
        };
        if !decoded || self.native.producer.is_none() {
            return Ok(Vec::new());
        }
        if origin == "capture" && channel == "runtime/streams" {
            let value: Value = serde_json::from_slice(payload)
                .map_err(|_| error("invalid original runtime stream map"))?;
            let streams = value
                .get("streams")
                .and_then(Value::as_array)
                .ok_or_else(|| error("runtime receipt omitted streams"))?;
            for stream in streams {
                if stream["kind"] != "rest" {
                    continue;
                }
                let origin = stream["origin"]
                    .as_str()
                    .ok_or_else(|| error("runtime stream omitted origin"))?;
                let id = stream["stream_id"]
                    .as_u64()
                    .ok_or_else(|| error("runtime stream omitted identity"))?;
                let channel = stream["channel"]
                    .as_str()
                    .ok_or_else(|| error("runtime stream omitted role"))?;
                if self
                    .native
                    .streams
                    .insert((origin.to_owned(), id), channel.to_owned())
                    .is_some()
                {
                    return Err(error("runtime repeats a REST stream identity"));
                }
            }
            let record = document("capture-runtime", origin, account, channel, payload);
            self.native.runtime = Some(record.version().clone());
            return Ok(vec![record.into_event()]);
        }
        if channel == "venue/terms" && !self.native.configs.contains_key(origin) {
            let at = view::terms::utc_from_wall_ns(env.stamp.wall_ns);
            if let Some(manifest) = view.feed_manifest(origin, &at) {
                let record = document("capture-feed-grammar", origin, account, channel, payload);
                self.native
                    .configs
                    .insert(origin.clone(), (manifest.clone(), record.version().clone()));
                return Ok(vec![record.into_event()]);
            }
            return Ok(Vec::new());
        }
        let Some(role) = self.native.streams.get(&(origin.clone(), *stream_id)) else {
            return Ok(Vec::new());
        };
        let Some((manifest, grammar)) = self.native.configs.get(origin) else {
            return Ok(Vec::new());
        };
        let priority = match role.as_str() {
            "rest/live" => FeedPriority::LiveDiscovery,
            "rest/backfill" => FeedPriority::HistoryBackfill,
            _ => return Ok(Vec::new()),
        };
        let endpoints: Vec<_> = manifest
            .rest_endpoints
            .iter()
            .filter(|endpoint| endpoint.channel == *channel && endpoint.priority == priority)
            .collect();
        if endpoints.len() != 1 {
            return Ok(Vec::new());
        }
        let endpoint = endpoints[0];
        if !endpoint.require_auth || !endpoint.auth_only {
            return Ok(Vec::new());
        }
        let key = (*stream_id, origin.clone(), account.clone(), channel.clone());
        if self.pending.contains_key(&key) {
            return Ok(Vec::new());
        }
        let stamp = view::Stamp {
            wall_ns: env.stamp.wall_ns,
            monotonic_ns: env.stamp.monotonic_ns,
        };
        let value: Value = serde_json::from_slice(payload)
            .map_err(|_| error("native history response is not JSON"))?;
        if endpoint.extract_wallet_uuids && role == "rest/live" {
            let PaginationSpec::Cursor {
                cursor_field,
                has_next_field: Some(has_next),
                ..
            } = &endpoint.pagination
            else {
                return Ok(Vec::new());
            };
            // A multi-page account inventory needs its own complete request chain. This original
            // single-page protocol is admitted only when both native fields affirm completion.
            if value.get(has_next).and_then(Value::as_bool) != Some(false)
                || optional_text(value.get(cursor_field))
                    .map_err(error)?
                    .is_some()
            {
                return Ok(Vec::new());
            }
            let rows = value
                .get("accounts")
                .and_then(Value::as_array)
                .ok_or_else(|| error("native wallet inventory omitted accounts"))?;
            let mut wallets = Vec::new();
            let mut ids = BTreeSet::new();
            let mut attestations = BTreeMap::new();
            for row in rows {
                let uuid = row["uuid"]
                    .as_str()
                    .filter(|id| !id.is_empty())
                    .ok_or_else(|| error("wallet inventory omitted UUID"))?;
                let currency = row["currency"]
                    .as_str()
                    .filter(|id| !id.is_empty())
                    .ok_or_else(|| error("wallet inventory omitted currency"))?;
                if !ids.insert(uuid.to_owned()) {
                    return Err(error("wallet inventory repeated a UUID"));
                }
                let asset = codec::num::asset(currency);
                let asset_key = view::scoped_key(asset.id());
                let Some(ledger) = view.account(origin, account, &asset) else {
                    return Err(error("wallet inventory has no native asset attestation"));
                };
                if ledger.attested_cut != Some(env.seq.0) {
                    return Err(error("wallet inventory is not bound to its native balance"));
                }
                if attestations.insert(asset_key.clone(), env.seq.0).is_some() {
                    return Err(error(
                        "distinct wallets require separate balance pools for a repeated asset",
                    ));
                }
                wallets.push((uuid.to_owned(), asset_key));
            }
            let record = document("wallet-inventory", origin, account, channel, payload);
            let native = codec::accounting::native_document(origin, channel, account, payload);
            let sources = vec![
                self.native.producer.clone().expect("producer checked"),
                self.native
                    .runtime
                    .clone()
                    .ok_or_else(|| error("missing runtime receipt"))?,
                grammar.clone(),
                record.version().clone(),
                native.version().clone(),
            ];
            self.native.inventories.insert(
                (origin.clone(), account.clone()),
                Inventory {
                    wallets,
                    source_cut: env.seq.0,
                    source_stamp: stamp,
                    sources: sources.clone(),
                    attestations: attestations.clone(),
                    endpoint_path: endpoint.path.clone(),
                },
            );
            self.complete.insert(
                (
                    origin.clone(),
                    account.clone(),
                    channel.clone(),
                    endpoint.path.clone(),
                ),
                Completion {
                    id: format!("native-inventory/{}", env.seq.0),
                    sources,
                    attestations,
                    positions: BTreeMap::new(),
                    orders: OrderMembers::default(),
                    acquisition_start_cut: env.seq.0,
                    source_cut: env.seq.0,
                    source_stamp: stamp,
                    ending_source: record.version().clone(),
                },
            );
            let mut events = Vec::new();
            for row in rows {
                let uuid = row["uuid"].as_str().expect("wallet identity checked");
                let currency = row["currency"].as_str().expect("wallet asset checked");
                events.push(Event::AccountEvidence {
                    origin: origin.clone(),
                    account: account.clone(),
                    asset: codec::num::asset(currency),
                    fact: view::AccountFact::CustodyAccount {
                        identity: Box::new(view::CustodyAccount {
                            identity: exact::name::Agreement::of(exact::name::Scoped::of(
                                format!("{origin} wallet").as_bytes(),
                                uuid.as_bytes(),
                            )),
                            inventory_source: record.version().clone(),
                            source_cut: env.seq.0,
                            source_stamp: stamp,
                            sources: self
                                .native
                                .inventories
                                .get(&(origin.clone(), account.clone()))
                                .expect("original inventory inserted")
                                .sources
                                .clone(),
                        }),
                    },
                });
            }
            events.push(native.into_event());
            events.push(record.into_event());
            return Ok(events);
        }
        match &endpoint.pagination {
            PaginationSpec::PerAccountWallet {
                path_template,
                cursor_param,
                cursor_path,
                stamp_genesis: true,
                ..
            } => {
                if role != "rest/backfill" {
                    return Ok(Vec::new());
                }
                let inventory = match self
                    .native
                    .inventories
                    .get(&(origin.clone(), account.clone()))
                {
                    Some(inventory) if inventory.source_cut < env.seq.0 => inventory,
                    Some(_) | None => return Ok(Vec::new()),
                };
                let stream = (origin.clone(), account.clone(), channel.clone());
                let mut walk = match self.native.wallet_walks.remove(&stream) {
                    Some(walk) => walk,
                    None => WalletWalk {
                        inventory_cut: inventory.source_cut,
                        wallet: 0,
                        next_cursor: None,
                        seen: BTreeSet::new(),
                        sources: inventory.sources.clone(),
                        start_cut: env.seq.0,
                    },
                };
                if walk.inventory_cut != inventory.source_cut {
                    return Err(error(
                        "wallet inventory changed during the native traversal",
                    ));
                }
                let Some((uuid, asset)) = inventory.wallets.get(walk.wallet) else {
                    return Err(error("native traversal exceeds its wallet inventory"));
                };
                let pagination = value
                    .get("pagination")
                    .and_then(Value::as_object)
                    .ok_or_else(|| error("wallet history omitted native pagination"))?;
                if pagination.get("order").and_then(Value::as_str) != Some("desc")
                    || optional_text(pagination.get("ending_before"))
                        .map_err(error)?
                        .is_some()
                    || optional_text(pagination.get(cursor_param)).map_err(error)?
                        != walk.next_cursor
                {
                    return Err(error("native wallet history changes its cursor scope"));
                }
                let rows = value
                    .get("data")
                    .and_then(Value::as_array)
                    .ok_or_else(|| error("wallet history omitted data"))?;
                let (before, after) = path_template
                    .split_once("{uuid}")
                    .ok_or_else(|| error("wallet history template omitted its UUID parameter"))?;
                let prefix = format!("{before}{uuid}{after}/");
                for row in rows {
                    let path = row["resource_path"].as_str().ok_or_else(|| {
                        error("native wallet transaction omitted its resource path")
                    })?;
                    let id = row["id"]
                        .as_str()
                        .ok_or_else(|| error("native wallet transaction omitted identity"))?;
                    if path != format!("{prefix}{id}") {
                        return Err(error(
                            "native transaction is bound to another wallet than the producer slot",
                        ));
                    }
                    let currency = row["amount"]["currency"]
                        .as_str()
                        .ok_or_else(|| error("native wallet transaction omitted its asset"))?;
                    if &view::scoped_key(codec::num::asset(currency).id()) != asset {
                        return Err(error(
                            "native wallet transaction changes the authenticated wallet asset",
                        ));
                    }
                }
                let mut cursor = &value;
                for field in cursor_path {
                    cursor = cursor
                        .get(field)
                        .ok_or_else(|| error("wallet history omitted nested cursor"))?;
                }
                let next = optional_text(Some(cursor)).map_err(error)?;
                let next_uri = optional_text(pagination.get("next_uri")).map_err(error)?;
                if next.is_some() != next_uri.is_some() {
                    return Err(error("native wallet cursors disagree about completion"));
                }
                let record = document("wallet-history-response", origin, account, channel, payload);
                let native = codec::accounting::native_document(origin, channel, account, payload);
                walk.sources.push(record.version().clone());
                walk.sources.push(native.version().clone());
                if let Some(next) = next {
                    if !walk.seen.insert(next.clone()) {
                        return Err(error("native wallet history contains a cursor cycle"));
                    }
                    walk.next_cursor = Some(next);
                    if *kind == codec::FRAME_KIND_HISTORY_COMPLETE {
                        return Err(error("producer marked complete before wallet EOF"));
                    }
                    self.native.wallet_walks.insert(stream, walk);
                } else {
                    walk.wallet += 1;
                    walk.next_cursor = None;
                    walk.seen.clear();
                    if walk.wallet == inventory.wallets.len() {
                        if *kind == codec::FRAME_KIND_HISTORY_COMPLETE {
                            self.complete.insert(
                                (stream.0, stream.1, stream.2, endpoint.path.clone()),
                                Completion {
                                    id: format!(
                                        "native-wallets/{}/{}",
                                        inventory.source_cut, env.seq.0
                                    ),
                                    sources: walk.sources,
                                    attestations: inventory.attestations.clone(),
                                    positions: BTreeMap::new(),
                                    orders: OrderMembers::default(),
                                    acquisition_start_cut: walk.start_cut,
                                    source_cut: env.seq.0,
                                    source_stamp: inventory.source_stamp,
                                    ending_source: record.version().clone(),
                                },
                            );
                        }
                    } else {
                        if *kind == codec::FRAME_KIND_HISTORY_COMPLETE {
                            return Err(error(
                                "producer omitted wallets from its completed traversal",
                            ));
                        }
                        self.native.wallet_walks.insert(stream, walk);
                    }
                }
                Ok(vec![native.into_event(), record.into_event()])
            }
            PaginationSpec::Cursor {
                cursor_field,
                eof_field,
                has_next_field,
                full_walk_once,
                stamp_genesis,
                ..
            } => {
                // The original producer starts its first walk without a cursor and captures
                // every page. Later incremental first pages cannot replace that full walk.
                if *full_walk_once && self.native.completed_cursor_walks.contains(&key) {
                    return Ok(Vec::new());
                }
                let mut walk = match self.native.cursor_walks.remove(&key) {
                    Some(walk) => walk,
                    None => CursorWalk {
                        sources: vec![
                            self.native.producer.clone().expect("producer checked"),
                            self.native
                                .runtime
                                .clone()
                                .ok_or_else(|| error("missing runtime receipt"))?,
                            grammar.clone(),
                        ],
                        seen: BTreeSet::new(),
                        start_cut: env.seq.0,
                        positions: BTreeMap::new(),
                        orders: OrderMembers::default(),
                        attestations: view
                            .accounts()
                            .values()
                            .filter(|ledger| ledger.origin == *origin && ledger.account == *account)
                            .filter_map(|ledger| {
                                ledger
                                    .attested_cut
                                    .map(|cut| (view::scoped_key(ledger.asset.id()), cut))
                            })
                            .collect(),
                    },
                };
                // Cursor response schemas make their continuation field optional. The original
                // producer treats its absence as EOF; wallet request echoes remain mandatory.
                let next = match value.get(cursor_field) {
                    None => None,
                    value => optional_text(value).map_err(error)?,
                };
                let eof = eof_field
                    .as_ref()
                    .map(|field| {
                        value
                            .get(field)
                            .and_then(Value::as_bool)
                            .ok_or_else(|| error("native history omitted EOF field"))
                    })
                    .transpose()?;
                let has_next = has_next_field
                    .as_ref()
                    .map(|field| {
                        value
                            .get(field)
                            .and_then(Value::as_bool)
                            .ok_or_else(|| error("native history omitted continuation field"))
                    })
                    .transpose()?;
                let done = eof == Some(true)
                    || has_next == Some(false)
                    || (eof.is_none() && has_next.is_none() && next.is_none());
                if done && next.is_some() {
                    return Err(error("native history completion contradicts its cursor"));
                }
                let record = document("native-history-response", origin, account, channel, payload);
                let native = codec::accounting::native_document(origin, channel, account, payload);
                walk.sources.push(record.version().clone());
                walk.sources.push(native.version().clone());
                walk.orders.page(env.seq.0, stamp);
                for ledger in view
                    .accounts()
                    .values()
                    .filter(|ledger| ledger.origin == *origin)
                {
                    for order in ledger
                        .orders
                        .values()
                        .filter(|order| order.cut == env.seq.0)
                    {
                        if !walk.orders.row(&ledger.account, &order.order_id, env.seq.0) {
                            return Err(error("native order walk repeats an order identity"));
                        }
                    }
                }
                if let Some(positions) = view.account_positions(origin, account) {
                    for (listing, position) in &positions.positions {
                        if position.observations.contains_key(&env.seq.0)
                            && walk
                                .positions
                                .insert(listing.clone(), (position.listing.clone(), env.seq.0))
                                .is_some()
                        {
                            return Err(error("native position walk repeats an instrument"));
                        }
                    }
                }
                if *kind == codec::FRAME_KIND_HISTORY_COMPLETE && !done {
                    return Err(error("producer marked completion without native EOF"));
                }
                if done && (!*stamp_genesis || *kind == codec::FRAME_KIND_HISTORY_COMPLETE) {
                    self.complete.insert(
                        (
                            origin.clone(),
                            account.clone(),
                            channel.clone(),
                            endpoint.path.clone(),
                        ),
                        Completion {
                            id: format!("native-history/{}/{}", walk.start_cut, env.seq.0),
                            sources: walk.sources,
                            attestations: walk.attestations,
                            positions: walk.positions,
                            orders: walk.orders,
                            acquisition_start_cut: walk.start_cut,
                            source_cut: env.seq.0,
                            source_stamp: stamp,
                            ending_source: record.version().clone(),
                        },
                    );
                    self.native.completed_cursor_walks.insert(key);
                } else if !done {
                    let next =
                        next.ok_or_else(|| error("native history has no continuation cursor"))?;
                    if !walk.seen.insert(next) {
                        return Err(error("native history contains a cursor cycle"));
                    }
                    self.native.cursor_walks.insert(key, walk);
                }
                Ok(vec![native.into_event(), record.into_event()])
            }
            PaginationSpec::PerAccountWallet {
                stamp_genesis: false,
                ..
            }
            | PaginationSpec::Single
            | PaginationSpec::Offset { .. }
            | PaginationSpec::PageToken { .. } => Ok(Vec::new()),
        }
    }

    pub fn retained_inventories(&self, view: &View) -> Vec<Event> {
        let mut events = Vec::new();
        for ((origin, account), inventory) in &self.native.inventories {
            if view
                .account_positions(origin, account)
                .is_some_and(|ledger| {
                    ledger
                        .inventory_cut
                        .is_some_and(|cut| cut >= inventory.source_cut)
                })
            {
                continue;
            }
            let at = view::terms::utc_from_wall_ns(inventory.source_stamp.wall_ns);
            let Some(spec) = view.cash_history_spec(origin, &at) else {
                continue;
            };
            let Some(channel) = &spec.position_inventory_stream else {
                continue;
            };
            let Some((manifest, _)) = self.native.configs.get(origin) else {
                continue;
            };
            if !manifest
                .rest_endpoints
                .iter()
                .any(|endpoint| endpoint.channel == *channel && endpoint.extract_wallet_uuids)
            {
                continue;
            }
            let Some(declaration) = view.venue_terms().values().find(|term| {
                term.origin == *origin && view::terms::is_term_active_at(term, &at)
                    && matches!(&term.rule, view::VenueTermRule::CashHistoryStreams(found) if found == spec)
            }) else { continue; };
            if view.retained_governing_source(declaration).is_none()
                || inventory
                    .sources
                    .iter()
                    .any(|source| !view.has_retained_source(source))
            {
                continue;
            }
            if spec.position_inventory_path.as_ref() != Some(&inventory.endpoint_path) {
                continue;
            }
            let Some(completion) = self.complete.get(&(
                origin.clone(),
                account.clone(),
                channel.clone(),
                inventory.endpoint_path.clone(),
            )) else {
                continue;
            };
            events.push(Event::PositionEvidence {
                origin: origin.clone(),
                account: account.clone(),
                fact: PositionFact::InventoryObserved {
                    attestations: Vec::new(),
                    inventory_source: completion.ending_source.clone(),
                    source_cut: inventory.source_cut,
                    source_stamp: inventory.source_stamp,
                },
            });
        }
        events.extend(self.retained_order_inventories(view));
        events
    }
}
