//! Channel-driven session grammar adapters wiring `rust/codec` into `desk record`'s
//! [`FrameProjector`] seam (`2026-12-07-capture.md` §3.3).
//!
//! Selection is strictly by `Opened.channel` (the origin's own grammar name from `codec`).
//! No venue count or origin list shapes the capture engine; any new source speaking an existing
//! grammar enters through plan rows alone, and any new grammar registers one adapter here.

use std::collections::BTreeSet;
use std::num::NonZeroU64;

use codec::catalog_sources::{
    self, csv_row_map, parse_csv_line, project_cme_event_contract, project_forecastex_daily_price,
    project_forecastex_pair,
};
use codec::coinbase_rest_v3;
use codec::coinbase_ws_advanced;
use codec::ibkr_tws;
use codec::kalshi_rest_v2;
use codec::kalshi_ws_sbe_v1;
use codec::kalshi_ws_v2;
use codec::pmus_rest_retail;
use codec::pmus_ws_retail;
use codec::{PullReference, Refusal, SubjectKey};

use crate::capture::graph::{GraphDelta, ReleasedObservation};
use crate::capture::plan::{PlanEntry, RootRule};
use crate::capture::statements::ActIntent;
use crate::capture::stream_runner::{
    FrameProjection, FrameProjector, OutboundPayload, SeqField, WholePassThroughProjector,
};

/// Grammar identifier for NTPv4 time-authority exchanges.
pub const GRAMMAR_NTP_V4: &str = "ntp/v4";

/// Explicit raw pass-through channel name for synthetic or unparsed byte capture.
pub const GRAMMAR_RAW_PASSTHROUGH: &str = "raw/passthrough";

/// Select the canonical [`FrameProjector`] for a [`PlanEntry`] strictly by `entry.channel`
/// (`Opened.channel`). Unknown channels return an explicit error rather than silently falling
/// back to pass-through.
pub fn projector_for_entry(entry: &PlanEntry) -> Result<Box<dyn FrameProjector>, String> {
    let key_domain = match &entry.root_rule {
        RootRule::HashMod { key_domain, .. } => Some(key_domain.clone()),
        RootRule::Whole
        | RootRule::OriginSharded { .. }
        | RootRule::ChosenLegSet { .. }
        | RootRule::RotatingSlots { .. } => None,
    };

    match entry.channel.as_str() {
        kalshi_ws_v2::GRAMMAR => Ok(Box::new(KalshiWsV2Projector::new(
            key_domain,
            entry.root_rule.clone(),
        ))),
        kalshi_ws_sbe_v1::GRAMMAR => Ok(Box::new(KalshiWsSbeV1Projector::new(
            key_domain,
            entry.root_rule.clone(),
        ))),
        kalshi_rest_v2::GRAMMAR => Ok(Box::new(KalshiRestV2Projector::new())),
        pmus_ws_retail::GRAMMAR_MARKETS => {
            Ok(Box::new(PmusWsRetailProjector::new(false, key_domain)))
        }
        pmus_ws_retail::GRAMMAR_PRIVATE => {
            Ok(Box::new(PmusWsRetailProjector::new(true, key_domain)))
        }
        pmus_rest_retail::GRAMMAR => Ok(Box::new(PmusRestRetailProjector::new())),
        ibkr_tws::GRAMMAR => Ok(Box::new(IbkrTwsProjector::new())),
        coinbase_ws_advanced::GRAMMAR_PUBLIC => {
            Ok(Box::new(CoinbaseWsProjector::new(false, key_domain)))
        }
        coinbase_ws_advanced::GRAMMAR_USER => {
            Ok(Box::new(CoinbaseWsProjector::new(true, key_domain)))
        }
        coinbase_rest_v3::GRAMMAR => Ok(Box::new(CoinbaseRestV3Projector::new())),
        catalog_sources::GRAMMAR_FORECASTEX_S3 => Ok(Box::new(ForecastExS3Projector::new())),
        catalog_sources::GRAMMAR_CME_FTP => Ok(Box::new(CmeFtpProjector::new())),
        GRAMMAR_NTP_V4 | GRAMMAR_RAW_PASSTHROUGH => Ok(Box::new(WholePassThroughProjector)),
        other => Err(format!(
            "unregistered capture grammar channel {other:?} on entry {:?}",
            entry.id
        )),
    }
}

/// Extract a Rule 5.3(n)(vii)-clean [`ReleasedObservation`] strictly from a Polymarket US
/// `rfqClosed` wire projection (which carries `comboLegs` directly on the wire).
///
/// Open live requests (`rfqCreated`) ALWAYS return `None`.
pub fn pmus_released_observation(
    proj: &pmus_ws_retail::Projection,
    observed_at_secs: u64,
) -> Option<ReleasedObservation> {
    match &proj.kind {
        pmus_ws_retail::MessageKind::RfqEvent(pmus_ws_retail::RfqVariant::RfqClosed { .. }) => {
            let legs: Vec<String> = proj
                .pull_references
                .iter()
                .filter(|r| r.relation == "combo_leg")
                .map(|r| r.target.key.clone())
                .collect();
            if legs.is_empty() {
                None
            } else {
                Some(ReleasedObservation::ClosedRequest {
                    legs,
                    observed_at_secs,
                })
            }
        }
        pmus_ws_retail::MessageKind::Heartbeat
        | pmus_ws_retail::MessageKind::Error { .. }
        | pmus_ws_retail::MessageKind::MarketData { .. }
        | pmus_ws_retail::MessageKind::MarketDataLite { .. }
        | pmus_ws_retail::MessageKind::Trade { .. }
        | pmus_ws_retail::MessageKind::RfqEvent(
            pmus_ws_retail::RfqVariant::RfqCreated { .. }
            | pmus_ws_retail::RfqVariant::RfqTrade { .. }
            | pmus_ws_retail::RfqVariant::QuoteCreated { .. }
            | pmus_ws_retail::RfqVariant::QuoteDeleted { .. }
            | pmus_ws_retail::RfqVariant::QuoteAccepted { .. }
            | pmus_ws_retail::RfqVariant::QuoteConfirmed { .. }
            | pmus_ws_retail::RfqVariant::QuoteExecuted { .. },
        )
        | pmus_ws_retail::MessageKind::OrderSnapshot { .. }
        | pmus_ws_retail::MessageKind::OrderUpdate { .. }
        | pmus_ws_retail::MessageKind::PositionUpdate { .. }
        | pmus_ws_retail::MessageKind::AccountBalancesSnapshot
        | pmus_ws_retail::MessageKind::AccountBalancesUpdate => None,
    }
}

// --- Shared DBSP deduplicating delta helper ------------------------------------------------------

#[derive(Debug, Default)]
struct DeltaDeduper {
    seen_nodes: BTreeSet<String>,
    seen_edges: BTreeSet<(String, String, String)>,
}

impl DeltaDeduper {
    fn emit_subject_and_refs(
        &mut self,
        subjects: &[SubjectKey],
        refs: &[PullReference],
        out: &mut Vec<GraphDelta>,
    ) {
        let primary_node = subjects.first().map(namespaced_id);
        for sk in subjects {
            let id = namespaced_id(sk);
            if self.seen_nodes.insert(id.clone()) {
                out.push(GraphDelta::insert_node(id));
            }
        }
        if let Some(from_id) = primary_node {
            for r in refs {
                let to_id = namespaced_id(&r.target);
                let key = (from_id.clone(), r.relation.to_owned(), to_id.clone());
                if self.seen_edges.insert(key) {
                    out.push(GraphDelta::insert_pull_edge(
                        from_id.clone(),
                        r.relation,
                        to_id,
                    ));
                }
            }
        }
    }
}

fn namespaced_id(sk: &SubjectKey) -> String {
    format!("{}:{}", sk.namespace, sk.key)
}

fn pick_subject_key(
    key_domain: Option<&str>,
    keys: &[SubjectKey],
    refs: &[PullReference],
) -> Option<String> {
    match key_domain {
        Some(domain) => {
            if let Some(sk) = keys.iter().find(|k| k.namespace == domain) {
                return Some(sk.key.clone());
            }
            if let Some(r) = refs.iter().find(|r| r.target.namespace == domain) {
                return Some(r.target.key.clone());
            }
            None
        }
        None => keys.first().map(|k| k.key.clone()),
    }
}

fn next_nonzero_id(counter: &mut u64) -> NonZeroU64 {
    let id = *counter;
    *counter = counter.checked_add(1).expect("cmd id fits u64");
    NonZeroU64::new(id).expect("cmd id starts at 1")
}

// --- 1. Kalshi WS v2 JSON (`kalshi/trade-api/ws/v2`) ---------------------------------------------

pub struct KalshiWsV2Projector {
    key_domain: Option<String>,
    root_rule: RootRule,
    next_cmd_id: u64,
    active_sid: Option<u64>,
    deduper: DeltaDeduper,
}

impl KalshiWsV2Projector {
    pub fn new(key_domain: Option<String>, root_rule: RootRule) -> Self {
        Self {
            key_domain,
            root_rule,
            next_cmd_id: 1,
            active_sid: None,
            deduper: DeltaDeduper::default(),
        }
    }
}

impl FrameProjector for KalshiWsV2Projector {
    fn project_bytes(&mut self, bytes: &[u8]) -> FrameProjection {
        match kalshi_ws_v2::decode(bytes) {
            Ok(proj) => {
                if let kalshi_ws_v2::MessageKind::Subscribed { .. } = &proj.kind {
                    if let Some(sid) = proj.sid {
                        self.active_sid = Some(sid);
                    }
                }
                let seq = match proj.seq {
                    Some(n) => SeqField::Number(n),
                    None => SeqField::Unsequenced,
                };
                let subject_key = pick_subject_key(
                    self.key_domain.as_deref(),
                    &proj.subject_keys,
                    &proj.pull_references,
                );
                let mut graph_deltas = Vec::new();
                if matches!(
                    proj.kind,
                    kalshi_ws_v2::MessageKind::MarketLifecycleV2 { .. }
                        | kalshi_ws_v2::MessageKind::MultivariateMarketLifecycle { .. }
                        | kalshi_ws_v2::MessageKind::CoverMarketLifecycle { .. }
                        | kalshi_ws_v2::MessageKind::EventLifecycle
                        | kalshi_ws_v2::MessageKind::MilestoneUpdated { .. }
                        | kalshi_ws_v2::MessageKind::RfqCreated { .. }
                ) {
                    self.deduper.emit_subject_and_refs(
                        &proj.subject_keys,
                        &proj.pull_references,
                        &mut graph_deltas,
                    );
                }
                let mut deps = Vec::new();
                if let Some(ref dom) = self.key_domain {
                    deps.push(dom.clone());
                }
                if proj.seq.is_some() {
                    deps.push("seq".to_owned());
                }
                if proj.sid.is_some() {
                    deps.push("sid".to_owned());
                }
                FrameProjection {
                    subscription_id: proj.sid.map(|s| s.to_string()),
                    seq,
                    subject_key,
                    used_field_dependencies: deps,
                    next_cursor: None,
                    graph_deltas,
                }
            }
            Err(Refusal::MissingField { field: "seq" })
            | Err(Refusal::BadFieldType { field: "seq", .. }) => FrameProjection {
                subscription_id: None,
                seq: SeqField::Unreadable,
                subject_key: None,
                used_field_dependencies: vec!["seq".to_owned()],
                next_cursor: None,
                graph_deltas: Vec::new(),
            },
            Err(_) => FrameProjection {
                subscription_id: None,
                seq: SeqField::Unreadable,
                subject_key: None,
                used_field_dependencies: Vec::new(),
                next_cursor: None,
                graph_deltas: Vec::new(),
            },
        }
    }

    fn encode_intent(&mut self, intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        let req = match intent {
            ActIntent::Subscribe { subjects, .. } => {
                let id = next_nonzero_id(&mut self.next_cmd_id);
                if let Some(sid) = self.active_sid {
                    kalshi_ws_v2::Request::UpdateSubscription {
                        id,
                        sid,
                        action: kalshi_ws_v2::UpdateAction::AddMarkets {
                            market_tickers: subjects.clone(),
                        },
                    }
                } else {
                    let channel = match &self.root_rule {
                        RootRule::OriginSharded {
                            shard_factor,
                            shard_key,
                        } => {
                            let f = u16::try_from(*shard_factor)
                                .map_err(|_| "shard_factor exceeds u16".to_owned())?;
                            let k = u16::try_from(*shard_key)
                                .map_err(|_| "shard_key exceeds u16".to_owned())?;
                            let shard =
                                kalshi_ws_v2::Shard::new(f, k).map_err(|err| err.to_string())?;
                            kalshi_ws_v2::ChannelSpec::Communications {
                                shard: Some(shard),
                                user_filter: kalshi_ws_v2::UserFilter::AllUsers,
                            }
                        }
                        RootRule::Whole
                        | RootRule::HashMod { .. }
                        | RootRule::ChosenLegSet { .. }
                        | RootRule::RotatingSlots { .. } => {
                            kalshi_ws_v2::ChannelSpec::OrderbookDelta {
                                market_tickers: subjects.clone(),
                                update_interval_ms: kalshi_ws_v2::UpdateIntervalMs::Ms100,
                            }
                        }
                    };
                    kalshi_ws_v2::Request::Subscribe { id, channel }
                }
            }
            ActIntent::Unsubscribe { subjects, .. } => {
                let Some(sid) = self.active_sid else {
                    return Err("cannot delete_markets before Kalshi sid is established".to_owned());
                };
                kalshi_ws_v2::Request::UpdateSubscription {
                    id: next_nonzero_id(&mut self.next_cmd_id),
                    sid,
                    action: kalshi_ws_v2::UpdateAction::DeleteMarkets {
                        market_tickers: subjects.clone(),
                    },
                }
            }
            ActIntent::OpenStream { .. }
            | ActIntent::RotateDepthSlot { .. }
            | ActIntent::PagedRead { .. }
            | ActIntent::FetchDocument { .. }
            | ActIntent::NtpSync { .. }
            | ActIntent::CloseStream { .. }
            | ActIntent::StopDesk { .. } => return Ok(None),
        };
        let bytes = req.to_json_bytes().map_err(|err| err.to_string())?;
        let text = String::from_utf8(bytes).map_err(|err| err.to_string())?;
        Ok(Some(OutboundPayload::WsText(text)))
    }
}

// --- 2. Kalshi WS SBE v1 (`kalshi.predictions.sbe.v1`) -------------------------------------------

pub struct KalshiWsSbeV1Projector {
    json_control: KalshiWsV2Projector,
}

impl KalshiWsSbeV1Projector {
    pub fn new(key_domain: Option<String>, root_rule: RootRule) -> Self {
        Self {
            json_control: KalshiWsV2Projector::new(key_domain, root_rule),
        }
    }
}

impl FrameProjector for KalshiWsSbeV1Projector {
    fn project_bytes(&mut self, bytes: &[u8]) -> FrameProjection {
        if bytes.first() == Some(&b'{') {
            return self.json_control.project_bytes(bytes);
        }
        match kalshi_ws_sbe_v1::decode(bytes) {
            Ok(proj) => FrameProjection {
                subscription_id: Some(proj.sid.to_string()),
                seq: match proj.seq {
                    Some(n) => SeqField::Number(n),
                    None => SeqField::Unsequenced,
                },
                subject_key: None,
                used_field_dependencies: vec!["sbe.sid".to_owned(), "sbe.seq".to_owned()],
                next_cursor: None,
                graph_deltas: Vec::new(),
            },
            Err(_) => FrameProjection {
                subscription_id: None,
                seq: SeqField::Unreadable,
                subject_key: None,
                used_field_dependencies: vec!["sbe.header".to_owned()],
                next_cursor: None,
                graph_deltas: Vec::new(),
            },
        }
    }

    fn encode_intent(&mut self, intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        self.json_control.encode_intent(intent)
    }
}

// --- 3. Kalshi REST v2 (`kalshi/trade-api/v2`) ---------------------------------------------------

#[derive(Default)]
pub struct KalshiRestV2Projector {
    deduper: DeltaDeduper,
}

impl KalshiRestV2Projector {
    pub fn new() -> Self {
        Self::default()
    }
}

impl FrameProjector for KalshiRestV2Projector {
    fn project_bytes(&mut self, bytes: &[u8]) -> FrameProjection {
        let mut graph_deltas = Vec::new();
        let mut next_cursor = None;

        if let Ok(page) = kalshi_rest_v2::decode_markets_page(bytes) {
            for mkt in &page.markets {
                self.deduper.emit_subject_and_refs(
                    &mkt.subject_keys,
                    &mkt.pull_references,
                    &mut graph_deltas,
                );
            }
            if let Some(cursor) = page.cursor {
                if let Ok(req) = (kalshi_rest_v2::Request::Markets {
                    status: None,
                    tickers: None,
                    event_ticker: None,
                    series_ticker: None,
                    limit: kalshi_rest_v2::MAX_MARKETS_LIMIT,
                    cursor: Some(cursor),
                })
                .to_http_get()
                {
                    next_cursor = Some(req.target());
                }
            }
        } else if let Ok(page) = kalshi_rest_v2::decode_events_page(bytes) {
            for et in &page.event_tickers {
                let id = format!("kalshi.event_ticker:{et}");
                if self.deduper.seen_nodes.insert(id.clone()) {
                    graph_deltas.push(GraphDelta::insert_node(id));
                }
            }
            if let Some(cursor) = page.cursor {
                if let Ok(req) = (kalshi_rest_v2::Request::Events {
                    status: None,
                    limit: kalshi_rest_v2::MAX_EVENTS_LIMIT,
                    cursor: Some(cursor),
                })
                .to_http_get()
                {
                    next_cursor = Some(req.target());
                }
            }
        } else if let Ok(mkt) = kalshi_rest_v2::decode_market(bytes) {
            self.deduper.emit_subject_and_refs(
                &mkt.subject_keys,
                &mkt.pull_references,
                &mut graph_deltas,
            );
        }

        FrameProjection {
            subscription_id: None,
            seq: SeqField::Unsequenced,
            subject_key: None,
            used_field_dependencies: Vec::new(),
            next_cursor,
            graph_deltas,
        }
    }

    fn encode_intent(&mut self, _intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        Ok(None)
    }
}

// --- 4. Polymarket US Retail WS (`polymarket-us/v1/ws/{markets,private}`) ------------------------

pub struct PmusWsRetailProjector {
    is_private: bool,
    key_domain: Option<String>,
    next_req_id: u64,
    deduper: DeltaDeduper,
}

impl PmusWsRetailProjector {
    pub fn new(is_private: bool, key_domain: Option<String>) -> Self {
        Self {
            is_private,
            key_domain,
            next_req_id: 1,
            deduper: DeltaDeduper::default(),
        }
    }
}

impl FrameProjector for PmusWsRetailProjector {
    fn project_bytes(&mut self, bytes: &[u8]) -> FrameProjection {
        match pmus_ws_retail::decode(bytes) {
            Ok(proj) => {
                let subject_key = pick_subject_key(
                    self.key_domain.as_deref(),
                    &proj.subject_keys,
                    &proj.pull_references,
                );
                let mut graph_deltas = Vec::new();
                if matches!(
                    proj.kind,
                    pmus_ws_retail::MessageKind::RfqEvent(
                        pmus_ws_retail::RfqVariant::RfqClosed { .. }
                            | pmus_ws_retail::RfqVariant::RfqCreated { .. }
                    )
                ) {
                    // Use combo_symbol as the primary pull source for `combo_leg` edges.
                    let combo_first: Vec<SubjectKey> = proj
                        .subject_keys
                        .iter()
                        .filter(|k| k.namespace == "pmus.combo_symbol")
                        .cloned()
                        .collect();
                    if !combo_first.is_empty() {
                        self.deduper.emit_subject_and_refs(
                            &combo_first,
                            &proj.pull_references,
                            &mut graph_deltas,
                        );
                    }
                }
                let deps = match &self.key_domain {
                    Some(dom) => vec![dom.clone()],
                    None => Vec::new(),
                };
                FrameProjection {
                    subscription_id: proj.request_id,
                    seq: SeqField::Unsequenced,
                    subject_key,
                    used_field_dependencies: deps,
                    next_cursor: None,
                    graph_deltas,
                }
            }
            Err(_) => FrameProjection::unsequenced_whole(),
        }
    }

    fn encode_intent(&mut self, intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        let req = match intent {
            ActIntent::Subscribe { subjects, .. } => {
                let req_id = format!("req-{}", self.next_req_id);
                self.next_req_id = self.next_req_id.checked_add(1).expect("req_id fits u64");
                if self.is_private {
                    pmus_ws_retail::Request::SubscribePrivate {
                        request_id: req_id,
                        subscription: pmus_ws_retail::PrivateSubscription::Rfq,
                    }
                } else {
                    let scope = if subjects.is_empty() {
                        pmus_ws_retail::MarketSlugScope::AllUnfiltered
                    } else {
                        pmus_ws_retail::MarketSlugScope::Explicit(subjects.clone())
                    };
                    pmus_ws_retail::Request::SubscribeMarkets {
                        request_id: req_id,
                        subscription: pmus_ws_retail::MarketsSubscription::MarketData {
                            slugs: scope,
                            responses_debounced: true,
                        },
                    }
                }
            }
            ActIntent::Unsubscribe { subjects, .. } => {
                let req_id = match subjects.first() {
                    Some(id) => id.clone(),
                    None => return Err("PMUS unsubscribe requires request_id".to_owned()),
                };
                pmus_ws_retail::Request::Unsubscribe { request_id: req_id }
            }
            ActIntent::OpenStream { .. }
            | ActIntent::RotateDepthSlot { .. }
            | ActIntent::PagedRead { .. }
            | ActIntent::FetchDocument { .. }
            | ActIntent::NtpSync { .. }
            | ActIntent::CloseStream { .. }
            | ActIntent::StopDesk { .. } => return Ok(None),
        };
        let bytes = req.to_json_bytes().map_err(|err| err.to_string())?;
        let text = String::from_utf8(bytes).map_err(|err| err.to_string())?;
        Ok(Some(OutboundPayload::WsText(text)))
    }
}

// --- 5. Polymarket US Retail REST (`polymarket-us/v1/rest`) --------------------------------------

#[derive(Default)]
pub struct PmusRestRetailProjector {
    deduper: DeltaDeduper,
}

impl PmusRestRetailProjector {
    pub fn new() -> Self {
        Self::default()
    }
}

impl FrameProjector for PmusRestRetailProjector {
    fn project_bytes(&mut self, bytes: &[u8]) -> FrameProjection {
        let mut graph_deltas = Vec::new();
        if let Ok(proj) = pmus_rest_retail::decode_market_slug(bytes) {
            self.deduper.emit_subject_and_refs(
                &proj.subject_keys,
                &proj.pull_references,
                &mut graph_deltas,
            );
        }
        FrameProjection {
            subscription_id: None,
            seq: SeqField::Unsequenced,
            subject_key: None,
            used_field_dependencies: Vec::new(),
            next_cursor: None,
            graph_deltas,
        }
    }

    fn encode_intent(&mut self, _intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        Ok(None)
    }
}

// --- 6. IBKR TWS API (`ibkr/tws-api`, v226..228 protobuf + v100..187 text) -----------------------

pub struct IbkrTwsProjector {
    server_version: Option<u32>,
    deduper: DeltaDeduper,
}

impl IbkrTwsProjector {
    pub fn new() -> Self {
        Self {
            server_version: None,
            deduper: DeltaDeduper::default(),
        }
    }

    pub fn negotiated_server_version(&self) -> Option<u32> {
        self.server_version
    }
}

impl Default for IbkrTwsProjector {
    fn default() -> Self {
        Self::new()
    }
}

impl FrameProjector for IbkrTwsProjector {
    fn project_bytes(&mut self, bytes: &[u8]) -> FrameProjection {
        if self.server_version.is_none() {
            if let Ok(hs) = ibkr_tws::decode_handshake(bytes) {
                self.server_version = Some(hs.server_version);
                return FrameProjection {
                    subscription_id: Some("handshake".to_owned()),
                    seq: SeqField::Unsequenced,
                    subject_key: None,
                    used_field_dependencies: Vec::new(),
                    next_cursor: None,
                    graph_deltas: Vec::new(),
                };
            }
        }

        let is_v228 = match self.server_version {
            Some(v) => v >= 201,
            None => {
                bytes.len() >= 4
                    && u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]])
                        > ibkr_tws::PROTOBUF_MSG_ID_OFFSET
            }
        };

        let decoded = if is_v228 {
            ibkr_tws::decode_v228(bytes)
        } else {
            ibkr_tws::decode_v187_text(bytes)
        };

        match decoded {
            Ok(proj) => {
                let mut graph_deltas = Vec::new();
                if matches!(proj.kind, ibkr_tws::InboundKind::ContractData { .. }) {
                    self.deduper
                        .emit_subject_and_refs(&proj.subject_keys, &[], &mut graph_deltas);
                }
                FrameProjection {
                    subscription_id: proj.req_id.map(|r| format!("req-{r}")),
                    seq: SeqField::Unsequenced,
                    subject_key: proj.subject_keys.first().map(|k| k.key.clone()),
                    used_field_dependencies: Vec::new(),
                    next_cursor: None,
                    graph_deltas,
                }
            }
            Err(_) => FrameProjection::unsequenced_whole(),
        }
    }

    fn encode_intent(&mut self, intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        match intent {
            ActIntent::RotateDepthSlot {
                slot,
                request_subject,
                ..
            } => {
                let req_id = i32::try_from(*slot)
                    .map_err(|_| "IBKR slot exceeds i32".to_owned())?
                    .checked_add(1_000)
                    .ok_or_else(|| "IBKR req_id overflow".to_owned())?;
                let contract = match request_subject.parse::<i32>() {
                    Ok(id) => ibkr_tws::ContractSpec {
                        con_id: Some(id),
                        exchange: Some("FORECASTX".to_owned()),
                        ..ibkr_tws::ContractSpec::default()
                    },
                    Err(_) => ibkr_tws::ContractSpec {
                        symbol: Some(request_subject.clone()),
                        sec_type: Some("OPT".to_owned()),
                        exchange: Some("FORECASTX".to_owned()),
                        currency: Some("USD".to_owned()),
                        ..ibkr_tws::ContractSpec::default()
                    },
                };
                let req = ibkr_tws::Request::ReqMktDepth {
                    req_id,
                    contract,
                    num_rows: 10,
                    is_smart_depth: false,
                };
                let payload = req.to_v228_payload().map_err(|err| err.to_string())?;
                Ok(Some(OutboundPayload::TwsUnit(payload)))
            }
            ActIntent::OpenStream { .. }
            | ActIntent::Subscribe { .. }
            | ActIntent::Unsubscribe { .. }
            | ActIntent::PagedRead { .. }
            | ActIntent::FetchDocument { .. }
            | ActIntent::NtpSync { .. }
            | ActIntent::CloseStream { .. }
            | ActIntent::StopDesk { .. } => Ok(None),
        }
    }
}

// --- 7. Coinbase Advanced Trade WS (`coinbase/advanced-trade/ws/{public,user}`) ------------------

pub struct CoinbaseWsProjector {
    is_user: bool,
    key_domain: Option<String>,
}

impl CoinbaseWsProjector {
    pub fn new(is_user: bool, key_domain: Option<String>) -> Self {
        Self {
            is_user,
            key_domain,
        }
    }
}

impl FrameProjector for CoinbaseWsProjector {
    fn project_bytes(&mut self, bytes: &[u8]) -> FrameProjection {
        match coinbase_ws_advanced::decode(bytes) {
            Ok(proj) => {
                let (subscription_id, seq) = match proj.sequence_num {
                    Some(n) => (Some("connection".to_owned()), SeqField::Number(n)),
                    None => (None, SeqField::Unsequenced),
                };
                let subject_key =
                    pick_subject_key(self.key_domain.as_deref(), &proj.subject_keys, &[]);
                let mut deps = Vec::new();
                if let Some(ref dom) = self.key_domain {
                    deps.push(dom.clone());
                }
                if proj.sequence_num.is_some() {
                    deps.push("sequence_num".to_owned());
                }
                FrameProjection {
                    subscription_id,
                    seq,
                    subject_key,
                    used_field_dependencies: deps,
                    next_cursor: None,
                    graph_deltas: Vec::new(),
                }
            }
            Err(_) => FrameProjection {
                subscription_id: Some("connection".to_owned()),
                seq: SeqField::Unreadable,
                subject_key: None,
                used_field_dependencies: vec!["sequence_num".to_owned()],
                next_cursor: None,
                graph_deltas: Vec::new(),
            },
        }
    }

    fn encode_intent(&mut self, intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        if self.is_user {
            return Err(
                "Coinbase user WS subscribe requires wire-boundary CDP JWT signer".to_owned(),
            );
        }
        let req = match intent {
            ActIntent::Subscribe { subjects, .. } => {
                let channel = if subjects.is_empty() {
                    coinbase_ws_advanced::ChannelSpec::Heartbeats
                } else {
                    coinbase_ws_advanced::ChannelSpec::Level2 {
                        product_ids: subjects.clone(),
                    }
                };
                coinbase_ws_advanced::Request::Subscribe { channel }
            }
            ActIntent::Unsubscribe { subjects, .. } => coinbase_ws_advanced::Request::Unsubscribe {
                channel: coinbase_ws_advanced::ChannelSpec::Level2 {
                    product_ids: subjects.clone(),
                },
            },
            ActIntent::OpenStream { .. }
            | ActIntent::RotateDepthSlot { .. }
            | ActIntent::PagedRead { .. }
            | ActIntent::FetchDocument { .. }
            | ActIntent::NtpSync { .. }
            | ActIntent::CloseStream { .. }
            | ActIntent::StopDesk { .. } => return Ok(None),
        };
        let bytes = req.to_json_bytes(None).map_err(|err| err.to_string())?;
        let text = String::from_utf8(bytes).map_err(|err| err.to_string())?;
        Ok(Some(OutboundPayload::WsText(text)))
    }
}

// --- 8. Coinbase REST v3 (`coinbase/api/v3/brokerage`) -------------------------------------------

#[derive(Default)]
pub struct CoinbaseRestV3Projector {
    deduper: DeltaDeduper,
}

impl CoinbaseRestV3Projector {
    pub fn new() -> Self {
        Self::default()
    }
}

impl FrameProjector for CoinbaseRestV3Projector {
    fn project_bytes(&mut self, bytes: &[u8]) -> FrameProjection {
        let mut graph_deltas = Vec::new();
        if let Ok(page) = coinbase_rest_v3::decode_products_page(bytes) {
            for prod in &page.products {
                self.deduper.emit_subject_and_refs(
                    &prod.subject_keys,
                    &prod.pull_references,
                    &mut graph_deltas,
                );
            }
        } else if let Ok(prod) = coinbase_rest_v3::decode_product(bytes) {
            self.deduper.emit_subject_and_refs(
                &prod.subject_keys,
                &prod.pull_references,
                &mut graph_deltas,
            );
        }
        FrameProjection {
            subscription_id: None,
            seq: SeqField::Unsequenced,
            subject_key: None,
            used_field_dependencies: Vec::new(),
            next_cursor: None,
            graph_deltas,
        }
    }

    fn encode_intent(&mut self, _intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        Ok(None)
    }
}

// --- 9. ForecastEx public S3 (`forecastex/public-s3`) --------------------------------------------

#[derive(Default)]
pub struct ForecastExS3Projector {
    deduper: DeltaDeduper,
}

impl ForecastExS3Projector {
    pub fn new() -> Self {
        Self::default()
    }
}

impl FrameProjector for ForecastExS3Projector {
    fn project_bytes(&mut self, bytes: &[u8]) -> FrameProjection {
        let mut graph_deltas = Vec::new();
        if let Ok(text) = std::str::from_utf8(bytes) {
            let mut lines = text.lines().filter(|l| !l.trim().is_empty());
            if let Some(header_line) = lines.next() {
                if let Ok(headers) = parse_csv_line(header_line) {
                    for line in lines {
                        if let Ok(map) = csv_row_map(&headers, line) {
                            if let Ok(row) = project_forecastex_daily_price(&map) {
                                self.deduper.emit_subject_and_refs(
                                    &row.subject_keys,
                                    &[],
                                    &mut graph_deltas,
                                );
                            } else if let Ok(row) = project_forecastex_pair(&map) {
                                self.deduper.emit_subject_and_refs(
                                    &row.subject_keys,
                                    &[],
                                    &mut graph_deltas,
                                );
                            }
                        }
                    }
                }
            }
        }
        FrameProjection {
            subscription_id: None,
            seq: SeqField::Unsequenced,
            subject_key: None,
            used_field_dependencies: Vec::new(),
            next_cursor: None,
            graph_deltas,
        }
    }

    fn encode_intent(&mut self, _intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        Ok(None)
    }
}

// --- 10. CME Group anonymous FTP (`cmegroup/fprf-ftp`) -------------------------------------------

#[derive(Default)]
pub struct CmeFtpProjector {
    deduper: DeltaDeduper,
}

impl CmeFtpProjector {
    pub fn new() -> Self {
        Self::default()
    }
}

impl FrameProjector for CmeFtpProjector {
    fn project_bytes(&mut self, bytes: &[u8]) -> FrameProjection {
        let mut graph_deltas = Vec::new();
        if let Ok(text) = std::str::from_utf8(bytes) {
            let mut lines = text.lines().filter(|l| !l.trim().is_empty());
            if let Some(header_line) = lines.next() {
                if let Ok(headers) = parse_csv_line(header_line) {
                    for line in lines {
                        if let Ok(map) = csv_row_map(&headers, line) {
                            if let Ok(row) = project_cme_event_contract(&map) {
                                self.deduper.emit_subject_and_refs(
                                    &row.subject_keys,
                                    &row.pull_references,
                                    &mut graph_deltas,
                                );
                            }
                        }
                    }
                }
            }
        }
        FrameProjection {
            subscription_id: None,
            seq: SeqField::Unsequenced,
            subject_key: None,
            used_field_dependencies: Vec::new(),
            next_cursor: None,
            graph_deltas,
        }
    }

    fn encode_intent(&mut self, _intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        Ok(None)
    }
}
