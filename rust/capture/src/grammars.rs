//! Channel-driven session grammar adapters wiring `rust/codec` into `desk record`'s
//! [`FrameProjector`] seam (`2026-12-07-capture.md` §3.3).
//!
//! Selection is strictly by `Opened.channel` (the origin's own grammar name from `codec`).
//! No venue count or origin list shapes the capture engine; any new source speaking an existing
//! grammar enters through plan rows alone, and any new grammar registers one adapter here.

use std::collections::{BTreeMap, BTreeSet};
use std::num::NonZeroU64;

use codec::catalog_sources::{
    self, csv_row_map, parse_csv_line, parse_ftp_nlst_entries, parse_s3_list_bucket_xml,
    project_cme_event_contract, project_forecastex_daily_price, project_forecastex_pair,
    select_latest_cme_event_contracts,
};
use codec::coinbase_rest_v3;
use codec::coinbase_ws_advanced;
use codec::ibkr_tws;
use codec::kalshi_rest_v2;
use codec::kalshi_ws_sbe_v1;
use codec::kalshi_ws_v2;
use codec::pmus_rest_retail;
use codec::pmus_ws_retail;
use codec::primary_sources;
use codec::{parse_query, target_with_query_updates, PullReference, Refusal, SubjectKey};
use tape::record::Stamp;

use crate::graph::{hash_key_u64, GraphDelta, ReleasedObservation};
use crate::plan::{AuthSpec, CapturePlan, PlanEntry, RootRule};
use crate::statements::ActIntent;
use crate::stream_runner::{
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
    let _ = entry.validated_request_headers()?;
    let key_domain = match &entry.root_rule {
        RootRule::HashMod { key_domain, .. } => Some(key_domain.clone()),
        RootRule::Whole
        | RootRule::OriginSharded { .. }
        | RootRule::ChosenLegSet { .. }
        | RootRule::RotatingSlots { .. } => None,
    };

    let ch_params = codec::channel_params(&entry.channel).map_err(|err| {
        format!(
            "entry {:?} invalid channel {:?}: {err}",
            entry.id, entry.channel
        )
    })?;
    let base_channel = codec::channel_base(&entry.channel);

    match base_channel {
        kalshi_ws_v2::GRAMMAR => Ok(Box::new(KalshiWsV2Projector::new(
            kalshi_ws_v2::GRAMMAR,
            &entry.channel,
            &ch_params,
            key_domain,
            entry.root_rule.clone(),
            entry.feed.clone(),
            entry.grammar_param_u64("update_interval_ms")?,
            entry.grammar_param_bool("use_yes_price")?,
            entry.max_subjects_per_connection,
        )?)),
        kalshi_ws_sbe_v1::GRAMMAR => Ok(Box::new(KalshiWsSbeV1Projector::new(
            &entry.channel,
            &ch_params,
            key_domain,
            entry.root_rule.clone(),
            entry.feed.clone(),
            entry.grammar_param_u64("update_interval_ms")?,
            entry.grammar_param_bool("use_yes_price")?,
            entry.max_subjects_per_connection,
        )?)),
        kalshi_rest_v2::GRAMMAR => Ok(Box::new(KalshiRestV2Projector::for_channel(
            kalshi_rest_v2::GRAMMAR,
        ))),
        other if other.starts_with("kalshi/trade-api/v2/") => {
            Ok(Box::new(KalshiRestV2Projector::for_channel(other)))
        }
        pmus_ws_retail::GRAMMAR_MARKETS => Ok(Box::new(PmusWsRetailProjector::new(
            false,
            key_domain,
            entry.feed.clone(),
            entry.grammar_param_bool("responses_debounced")?,
            entry.max_subjects_per_connection,
        ))),
        pmus_ws_retail::GRAMMAR_PRIVATE => Ok(Box::new(PmusWsRetailProjector::new(
            true,
            key_domain,
            entry.feed.clone(),
            entry.grammar_param_bool("responses_debounced")?,
            entry.max_subjects_per_connection,
        ))),
        pmus_rest_retail::GRAMMAR => Ok(Box::new(PmusRestRetailProjector::for_channel(
            pmus_rest_retail::GRAMMAR,
        ))),
        other if other.starts_with("pmus/v1/") => {
            Ok(Box::new(PmusRestRetailProjector::for_channel(other)))
        }
        ibkr_tws::GRAMMAR => {
            let _ = entry.grammar_param_str("version_range")?;
            Ok(Box::new(IbkrTwsProjector::new(
                entry.id.clone(),
                entry.feed.clone(),
                entry.grammar_param_i32("client_id")?,
                entry.grammar_param_i32("depth_rows")?,
                entry.grammar_param_bool("is_smart_depth")?,
            )?))
        }
        coinbase_ws_advanced::GRAMMAR_PUBLIC => Ok(Box::new(CoinbaseWsProjector::new(
            false,
            key_domain,
            entry.feed.clone(),
            entry.auth.clone(),
            entry.id.clone(),
            entry.max_subjects_per_connection,
            entry.grammar_param_u64("jwt_ttl_secs")?,
        )?)),
        coinbase_ws_advanced::GRAMMAR_USER => Ok(Box::new(CoinbaseWsProjector::new(
            true,
            key_domain,
            entry.feed.clone(),
            entry.auth.clone(),
            entry.id.clone(),
            entry.max_subjects_per_connection,
            entry.grammar_param_u64("jwt_ttl_secs")?,
        )?)),
        coinbase_rest_v3::GRAMMAR => Ok(Box::new(CoinbaseRestV3Projector::for_channel(
            coinbase_rest_v3::GRAMMAR,
        ))),
        other if other.starts_with("coinbase/api/v3/") => {
            Ok(Box::new(CoinbaseRestV3Projector::for_channel(other)))
        }
        catalog_sources::GRAMMAR_FORECASTEX_S3 => {
            Ok(Box::new(ForecastExS3Projector::new(entry.endpoint.clone())))
        }
        catalog_sources::GRAMMAR_CME_FTP => Ok(Box::new(CmeFtpProjector::new())),
        GRAMMAR_NTP_V4
        | GRAMMAR_RAW_PASSTHROUGH
        | primary_sources::GRAMMAR_BISON_REPLY
        | primary_sources::GRAMMAR_NWS_API
        | primary_sources::GRAMMAR_SEC_EDGAR
        | primary_sources::GRAMMAR_BLS_API_V2
        | primary_sources::GRAMMAR_PYTH_HERMES
        | primary_sources::GRAMMAR_CHAINLINK_STREAMS
        | primary_sources::GRAMMAR_HTTP_DOCUMENT => Ok(Box::new(WholePassThroughProjector)),
        other
            if other.starts_with("nws/api/")
                || other.starts_with("sec/edgar/")
                || other.starts_with("bls/api_v2/")
                || other.starts_with("pyth/hermes/")
                || other.starts_with("chainlink/streams/") =>
        {
            Ok(Box::new(WholePassThroughProjector))
        }
        other => Err(format!(
            "unregistered capture grammar channel {other:?} on entry {:?}",
            entry.id
        )),
    }
}

/// Validate cross-entry grammar invariants (such as distinct IBKR TWS `client_id` per
/// `connect_addr`) without requiring custom test channels to be registered globally.
pub fn validate_cross_entry_grammars(plan: &CapturePlan) -> Result<(), String> {
    let mut ibkr_clients: BTreeSet<(String, i32)> = BTreeSet::new();
    for entry in &plan.entries {
        let _ = entry.validated_request_headers()?;
        if codec::channel_base(&entry.channel) == ibkr_tws::GRAMMAR {
            let explicit = entry.grammar_param_i32("client_id")?;
            let resolved = IbkrTwsProjector::resolve_client_id(&entry.id, explicit);
            if !ibkr_clients.insert((entry.connect_addr.clone(), resolved)) {
                return Err(format!(
                    "duplicate IBKR TWS client_id {resolved} on connect_addr {:?} (entry {:?})",
                    entry.connect_addr, entry.id
                ));
            }
        }
    }
    Ok(())
}

/// Validate all grammar-owned invariants across a [`CapturePlan`] before any socket opens:
/// - every entry's `channel` and `grammar_params` construct a valid [`FrameProjector`]
/// - cross-entry grammar constraints (such as distinct IBKR TWS `client_id` per `connect_addr`)
pub fn validate_plan_grammars(plan: &CapturePlan) -> Result<(), String> {
    for entry in &plan.entries {
        let _ = projector_for_entry(entry)?;
    }
    validate_cross_entry_grammars(plan)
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
    feed: Option<String>,
    update_interval_ms: kalshi_ws_v2::UpdateIntervalMs,
    use_yes_price: Option<bool>,
    max_subjects: Option<usize>,
    next_cmd_id: u64,
    active_sid: Option<u64>,
    deduper: DeltaDeduper,
}

impl KalshiWsV2Projector {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        base: &str,
        raw_channel: &str,
        channel_params: &[(&str, &str)],
        key_domain: Option<String>,
        root_rule: RootRule,
        feed: Option<String>,
        update_interval_ms: Option<u64>,
        use_yes_price_param: Option<bool>,
        max_subjects: Option<usize>,
    ) -> Result<Self, String> {
        let interval = match update_interval_ms {
            Some(0) => kalshi_ws_v2::UpdateIntervalMs::Ms0,
            Some(100) | None => kalshi_ws_v2::UpdateIntervalMs::Ms100,
            Some(1_000) => kalshi_ws_v2::UpdateIntervalMs::Ms1000,
            Some(other) => {
                return Err(format!(
                    "Kalshi WS v2 update_interval_ms must be 0, 100, or 1000, got {other}"
                ));
            }
        };
        let mut ch_use_yes_price: Option<bool> = None;
        let mut ch_key: Option<&str> = None;
        for &(name, val) in channel_params {
            match name {
                "use_yes_price" => match val {
                    "true" => ch_use_yes_price = Some(true),
                    "false" => ch_use_yes_price = Some(false),
                    other => {
                        return Err(format!(
                            "Kalshi channel param use_yes_price must be true or false, got {other:?}"
                        ));
                    }
                },
                "key" => ch_key = Some(val),
                other => {
                    return Err(format!(
                        "unsupported Kalshi WS channel parameter {other:?} in {raw_channel:?}"
                    ));
                }
            }
        }
        let is_orderbook = matches!(feed.as_deref(), Some("orderbook_delta"));
        let resolved_use_yes_price = match (is_orderbook, ch_use_yes_price, use_yes_price_param) {
            (true, Some(c), Some(p)) if c == p => Some(c),
            (true, Some(c), Some(p)) => {
                return Err(format!(
                    "Kalshi orderbook_delta channel use_yes_price={c} conflicts with grammar_params use_yes_price={p}"
                ));
            }
            (true, None, _) | (true, _, None) => {
                return Err(format!(
                    "Kalshi orderbook_delta requires explicit use_yes_price in both grammar_params and canonical channel bytes (got {raw_channel:?})"
                ));
            }
            (false, Some(c), Some(p)) if c == p => Some(c),
            (false, Some(c), None) => Some(c),
            (false, None, Some(p)) => {
                return Err(format!(
                    "Kalshi grammar_params use_yes_price={p} must also appear canonically on channel {raw_channel:?}"
                ));
            }
            (false, Some(c), Some(p)) => {
                return Err(format!(
                    "Kalshi channel use_yes_price={c} conflicts with grammar_params use_yes_price={p}"
                ));
            }
            (false, None, None) => None,
        };
        let expected_channel =
            kalshi_ws_v2::canonical_channel_for(base, resolved_use_yes_price, ch_key)
                .map_err(|err| err.to_string())?;
        if raw_channel != expected_channel {
            return Err(format!(
                "Kalshi WS channel {raw_channel:?} is not in canonical parameter order; expected {expected_channel:?}"
            ));
        }
        Ok(Self {
            key_domain,
            root_rule,
            feed,
            update_interval_ms: interval,
            use_yes_price: resolved_use_yes_price,
            max_subjects,
            next_cmd_id: 1,
            active_sid: None,
            deduper: DeltaDeduper::default(),
        })
    }

    fn channel_spec_for(&self, subjects: &[String]) -> Result<kalshi_ws_v2::ChannelSpec, String> {
        let opt_tickers = if subjects.is_empty() {
            None
        } else {
            Some(subjects.to_vec())
        };
        let indices = if subjects.is_empty() {
            kalshi_ws_v2::IndexSelection::All
        } else {
            kalshi_ws_v2::IndexSelection::Specific(subjects.to_vec())
        };
        let build_shard = |sf: u64, sk: u64| -> Result<kalshi_ws_v2::Shard, String> {
            let f = u16::try_from(sf).map_err(|_| "shard_factor exceeds u16".to_owned())?;
            let k = u16::try_from(sk).map_err(|_| "shard_key exceeds u16".to_owned())?;
            kalshi_ws_v2::Shard::new(f, k).map_err(|err| err.to_string())
        };
        match self.feed.as_deref() {
            Some("market_lifecycle_v2") => Ok(kalshi_ws_v2::ChannelSpec::MarketLifecycleV2),
            Some("multivariate_market_lifecycle") => {
                Ok(kalshi_ws_v2::ChannelSpec::MultivariateMarketLifecycle)
            }
            Some("cover_market_lifecycle") => Ok(kalshi_ws_v2::ChannelSpec::CoverMarketLifecycle),
            Some("trade") => Ok(kalshi_ws_v2::ChannelSpec::Trade {
                market_tickers: opt_tickers,
            }),
            Some("ticker") => Ok(kalshi_ws_v2::ChannelSpec::Ticker {
                market_tickers: opt_tickers,
                send_initial_snapshot: false,
            }),
            Some("cfbenchmarks_value") => {
                Ok(kalshi_ws_v2::ChannelSpec::CfBenchmarksValue { indices })
            }
            Some("cfbenchmarks_value_5hz") => {
                Ok(kalshi_ws_v2::ChannelSpec::CfBenchmarksValue5Hz { indices })
            }
            Some("pyth_value") => Ok(kalshi_ws_v2::ChannelSpec::PythValue {
                underlying_tickers: opt_tickers,
            }),
            Some("communications") => {
                let shard = match &self.root_rule {
                    RootRule::OriginSharded {
                        shard_factor,
                        shard_key,
                    } => Some(build_shard(*shard_factor, *shard_key)?),
                    RootRule::Whole
                    | RootRule::HashMod { .. }
                    | RootRule::ChosenLegSet { .. }
                    | RootRule::RotatingSlots { .. } => None,
                };
                Ok(kalshi_ws_v2::ChannelSpec::Communications {
                    shard,
                    user_filter: kalshi_ws_v2::UserFilter::AllUsers,
                })
            }
            Some("orderbook_delta") => {
                let Some(use_yes_price) = self.use_yes_price else {
                    return Err("Kalshi orderbook_delta requires explicit use_yes_price".to_owned());
                };
                Ok(kalshi_ws_v2::ChannelSpec::OrderbookDelta {
                    market_tickers: subjects.to_vec(),
                    update_interval_ms: self.update_interval_ms,
                    use_yes_price,
                })
            }
            Some("fill") => Ok(kalshi_ws_v2::ChannelSpec::Fill {
                market_tickers: opt_tickers,
            }),
            Some("user_orders") => Ok(kalshi_ws_v2::ChannelSpec::UserOrders {
                market_tickers: opt_tickers,
            }),
            Some("market_positions") => Ok(kalshi_ws_v2::ChannelSpec::MarketPositions {
                market_tickers: opt_tickers,
            }),
            Some("order_group_updates") => Ok(kalshi_ws_v2::ChannelSpec::OrderGroupUpdates),
            Some(other) => Err(format!("unknown Kalshi WS v2 feed {other:?}")),
            None => match &self.root_rule {
                RootRule::OriginSharded {
                    shard_factor,
                    shard_key,
                } => Ok(kalshi_ws_v2::ChannelSpec::Communications {
                    shard: Some(build_shard(*shard_factor, *shard_key)?),
                    user_filter: kalshi_ws_v2::UserFilter::AllUsers,
                }),
                RootRule::Whole
                | RootRule::HashMod { .. }
                | RootRule::ChosenLegSet { .. }
                | RootRule::RotatingSlots { .. } => {
                    if subjects.is_empty() {
                        Ok(kalshi_ws_v2::ChannelSpec::MarketLifecycleV2)
                    } else {
                        let Some(use_yes_price) = self.use_yes_price else {
                            return Err(
                                "Kalshi orderbook_delta requires explicit use_yes_price".to_owned()
                            );
                        };
                        Ok(kalshi_ws_v2::ChannelSpec::OrderbookDelta {
                            market_tickers: subjects.to_vec(),
                            update_interval_ms: self.update_interval_ms,
                            use_yes_price,
                        })
                    }
                }
            },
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
                let ack_correlation_id = match &proj.kind {
                    kalshi_ws_v2::MessageKind::Subscribed { cmd_id, .. }
                    | kalshi_ws_v2::MessageKind::Unsubscribed { cmd_id }
                    | kalshi_ws_v2::MessageKind::Ok { cmd_id }
                    | kalshi_ws_v2::MessageKind::ListSubscriptions { cmd_id } => {
                        cmd_id.map(|id| id.to_string())
                    }
                    kalshi_ws_v2::MessageKind::Error { .. }
                    | kalshi_ws_v2::MessageKind::OrderbookSnapshot { .. }
                    | kalshi_ws_v2::MessageKind::OrderbookDelta { .. }
                    | kalshi_ws_v2::MessageKind::Trade { .. }
                    | kalshi_ws_v2::MessageKind::Ticker
                    | kalshi_ws_v2::MessageKind::MarketLifecycleV2 { .. }
                    | kalshi_ws_v2::MessageKind::MultivariateMarketLifecycle { .. }
                    | kalshi_ws_v2::MessageKind::CoverMarketLifecycle { .. }
                    | kalshi_ws_v2::MessageKind::EventLifecycle
                    | kalshi_ws_v2::MessageKind::MilestoneUpdated { .. }
                    | kalshi_ws_v2::MessageKind::CfBenchmarksValue { .. }
                    | kalshi_ws_v2::MessageKind::CfBenchmarksValue5Hz { .. }
                    | kalshi_ws_v2::MessageKind::PythValue { .. }
                    | kalshi_ws_v2::MessageKind::RfqCreated { .. }
                    | kalshi_ws_v2::MessageKind::RfqDeleted { .. }
                    | kalshi_ws_v2::MessageKind::RfqBatchCreated { .. }
                    | kalshi_ws_v2::MessageKind::RfqBatchDeleted { .. }
                    | kalshi_ws_v2::MessageKind::QuoteCreated { .. }
                    | kalshi_ws_v2::MessageKind::QuoteAccepted { .. }
                    | kalshi_ws_v2::MessageKind::QuoteExecuted { .. }
                    | kalshi_ws_v2::MessageKind::QuoteDeleted { .. }
                    | kalshi_ws_v2::MessageKind::Fill { .. }
                    | kalshi_ws_v2::MessageKind::UserOrder { .. }
                    | kalshi_ws_v2::MessageKind::MarketPosition
                    | kalshi_ws_v2::MessageKind::OrderGroupUpdates => None,
                };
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
                    ack_correlation_id,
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
                ack_correlation_id: None,
            },
            Err(_) => FrameProjection {
                subscription_id: None,
                seq: SeqField::Unreadable,
                subject_key: None,
                used_field_dependencies: Vec::new(),
                next_cursor: None,
                graph_deltas: Vec::new(),
                ack_correlation_id: None,
            },
        }
    }

    fn encode_intent(&mut self, intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        Ok(self.encode_intent_correlated(intent)?.map(|(p, _)| p))
    }

    fn encode_intent_correlated(
        &mut self,
        intent: &ActIntent,
    ) -> Result<Option<(OutboundPayload, Option<String>)>, String> {
        let (id, req) = match intent {
            ActIntent::Subscribe { subjects, .. } => {
                let id = next_nonzero_id(&mut self.next_cmd_id);
                let req = if let Some(sid) = self.active_sid {
                    kalshi_ws_v2::Request::UpdateSubscription {
                        id,
                        sid,
                        action: kalshi_ws_v2::UpdateAction::AddMarkets {
                            market_tickers: subjects.clone(),
                        },
                    }
                } else {
                    let channel = self.channel_spec_for(subjects)?;
                    kalshi_ws_v2::Request::Subscribe { id, channel }
                };
                (id, req)
            }
            ActIntent::Unsubscribe { subjects, .. } => {
                let Some(sid) = self.active_sid else {
                    return Err("cannot delete_markets before Kalshi sid is established".to_owned());
                };
                let id = next_nonzero_id(&mut self.next_cmd_id);
                let req = kalshi_ws_v2::Request::UpdateSubscription {
                    id,
                    sid,
                    action: kalshi_ws_v2::UpdateAction::DeleteMarkets {
                        market_tickers: subjects.clone(),
                    },
                };
                (id, req)
            }
            ActIntent::OpenStream { .. }
            | ActIntent::RotateDepthSlot { .. }
            | ActIntent::PagedRead { .. }
            | ActIntent::FetchDocument { .. }
            | ActIntent::NtpSync { .. }
            | ActIntent::CloseStream { .. }
            | ActIntent::StopDesk { .. } => return Ok(None),
        };
        let bytes = req
            .to_json_bytes_bounded(self.max_subjects)
            .map_err(|err| err.to_string())?;
        let text = String::from_utf8(bytes).map_err(|err| err.to_string())?;
        Ok(Some((
            OutboundPayload::WsText(text),
            Some(id.get().to_string()),
        )))
    }
}

// --- 2. Kalshi WS SBE v1 (`kalshi.predictions.sbe.v1`) -------------------------------------------

pub struct KalshiWsSbeV1Projector {
    json_control: KalshiWsV2Projector,
}

impl KalshiWsSbeV1Projector {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        raw_channel: &str,
        channel_params: &[(&str, &str)],
        key_domain: Option<String>,
        root_rule: RootRule,
        feed: Option<String>,
        update_interval_ms: Option<u64>,
        use_yes_price_param: Option<bool>,
        max_subjects: Option<usize>,
    ) -> Result<Self, String> {
        Ok(Self {
            json_control: KalshiWsV2Projector::new(
                kalshi_ws_sbe_v1::GRAMMAR,
                raw_channel,
                channel_params,
                key_domain,
                root_rule,
                feed,
                update_interval_ms,
                use_yes_price_param,
                max_subjects,
            )?,
        })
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
                ack_correlation_id: None,
            },
            Err(_) => FrameProjection {
                subscription_id: None,
                seq: SeqField::Unreadable,
                subject_key: None,
                used_field_dependencies: vec!["sbe.header".to_owned()],
                next_cursor: None,
                graph_deltas: Vec::new(),
                ack_correlation_id: None,
            },
        }
    }

    fn encode_intent(&mut self, intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        self.json_control.encode_intent(intent)
    }

    fn encode_intent_correlated(
        &mut self,
        intent: &ActIntent,
    ) -> Result<Option<(OutboundPayload, Option<String>)>, String> {
        self.json_control.encode_intent_correlated(intent)
    }

    fn encode_intent_correlated_at(
        &mut self,
        intent: &ActIntent,
        gate_at: Stamp,
    ) -> Result<Option<(OutboundPayload, Option<String>)>, String> {
        self.json_control
            .encode_intent_correlated_at(intent, gate_at)
    }

    fn encode_intent_batch_at(
        &mut self,
        intent: &ActIntent,
        gate_at: Stamp,
    ) -> Result<Vec<(OutboundPayload, Option<String>)>, String> {
        self.json_control.encode_intent_batch_at(intent, gate_at)
    }
}

// --- 3. Kalshi REST v2 (`kalshi/trade-api/v2`) ---------------------------------------------------

/// The channels of Kalshi's paged account reads: the endpoints whose replies state a `cursor`
/// beside their list.
pub const KALSHI_CURSOR_PAGED_CHANNELS: [&str; 4] = [
    "kalshi/trade-api/v2/portfolio/orders",
    "kalshi/trade-api/v2/portfolio/fills",
    "kalshi/trade-api/v2/portfolio/positions",
    "kalshi/trade-api/v2/portfolio/settlements",
];

/// What a Kalshi page says follows it, or how the reply is not a page as Kalshi describes one.
/// Kalshi's API reference: "Pass the cursor exactly as it was returned, and stop when the
/// returned `cursor` is empty."
fn kalshi_cursor_following(bytes: &[u8]) -> Result<Following, Refusal> {
    let page = codec::json::parse_object(bytes)?;
    let cursor = page.req_str("cursor")?;
    if cursor.is_empty() {
        Ok(Following::End)
    } else {
        Ok(Following::Cursor(cursor.to_owned()))
    }
}

pub struct KalshiRestV2Projector {
    /// The entry's channel without its parameters: the endpoint whose replies this reads.
    channel: String,
    deduper: DeltaDeduper,
}

impl KalshiRestV2Projector {
    pub fn for_channel(channel: &str) -> Self {
        Self {
            channel: channel.to_owned(),
            deduper: DeltaDeduper::default(),
        }
    }
}

impl FrameProjector for KalshiRestV2Projector {
    fn project_bytes(&mut self, bytes: &[u8]) -> FrameProjection {
        self.project_response("", bytes)
    }

    fn project_response(&mut self, request_target: &str, bytes: &[u8]) -> FrameProjection {
        let mut graph_deltas = Vec::new();
        let mut next_cursor = None;
        let mut seq = SeqField::Unsequenced;

        if KALSHI_CURSOR_PAGED_CHANNELS.contains(&self.channel.as_str()) {
            // The read goes on from the cursor the reply states until the reply states an empty
            // one. A reply that states no cursor at all is not a page of this endpoint.
            match kalshi_cursor_following(bytes) {
                Ok(Following::End) => {}
                Ok(Following::Cursor(cursor)) => {
                    if request_target.is_empty() {
                        seq = SeqField::Unreadable;
                    } else {
                        match target_with_query_updates(request_target, &[("cursor", cursor)]) {
                            Ok(next) => next_cursor = Some(next),
                            Err(_) => seq = SeqField::Unreadable,
                        }
                    }
                }
                Err(_) => seq = SeqField::Unreadable,
            }
        } else if let Ok(page) = kalshi_rest_v2::decode_markets_page(bytes) {
            for mkt in &page.markets {
                self.deduper.emit_subject_and_refs(
                    &mkt.subject_keys,
                    &mkt.pull_references,
                    &mut graph_deltas,
                );
            }
            if let Some(cursor) = page.cursor {
                if request_target.is_empty() {
                    seq = SeqField::Unreadable;
                } else {
                    match target_with_query_updates(request_target, &[("cursor", cursor)]) {
                        Ok(next) => next_cursor = Some(next),
                        Err(_) => seq = SeqField::Unreadable,
                    }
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
                if request_target.is_empty() {
                    seq = SeqField::Unreadable;
                } else {
                    match target_with_query_updates(request_target, &[("cursor", cursor)]) {
                        Ok(next) => next_cursor = Some(next),
                        Err(_) => seq = SeqField::Unreadable,
                    }
                }
            }
        } else if let Ok(mkt) = kalshi_rest_v2::decode_market(bytes) {
            self.deduper.emit_subject_and_refs(
                &mkt.subject_keys,
                &mkt.pull_references,
                &mut graph_deltas,
            );
        } else if codec::json::parse_object(bytes).is_err() {
            seq = SeqField::Unreadable;
        }

        FrameProjection {
            subscription_id: None,
            seq,
            subject_key: None,
            used_field_dependencies: Vec::new(),
            next_cursor,
            graph_deltas,
            ack_correlation_id: None,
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
    feed: Option<String>,
    responses_debounced: bool,
    max_subjects: Option<usize>,
    next_req_id: u64,
    deduper: DeltaDeduper,
}

impl PmusWsRetailProjector {
    pub fn new(
        is_private: bool,
        key_domain: Option<String>,
        feed: Option<String>,
        responses_debounced: Option<bool>,
        max_subjects: Option<usize>,
    ) -> Self {
        Self {
            is_private,
            key_domain,
            feed,
            responses_debounced: responses_debounced != Some(false),
            max_subjects,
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
                // Rule 5.3(n)(vii) strict isolation: NEVER emit live open `RfqCreated` requests
                // into the shared DBSP graph (which can drive subscriptions/trading scopes). Emit
                // combo-leg graph edges strictly from released post-close `RfqClosed` frames!
                if matches!(
                    proj.kind,
                    pmus_ws_retail::MessageKind::RfqEvent(
                        pmus_ws_retail::RfqVariant::RfqClosed { .. }
                    )
                ) {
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
                let ack_correlation_id =
                    if matches!(proj.kind, pmus_ws_retail::MessageKind::Error { .. }) {
                        None
                    } else {
                        proj.request_id.clone()
                    };
                FrameProjection {
                    subscription_id: proj.request_id,
                    seq: SeqField::Unsequenced,
                    subject_key,
                    used_field_dependencies: deps,
                    next_cursor: None,
                    graph_deltas,
                    ack_correlation_id,
                }
            }
            Err(_) => FrameProjection {
                subscription_id: None,
                seq: SeqField::Unreadable,
                subject_key: None,
                used_field_dependencies: Vec::new(),
                next_cursor: None,
                graph_deltas: Vec::new(),
                ack_correlation_id: None,
            },
        }
    }

    fn encode_intent(&mut self, intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        Ok(self.encode_intent_correlated(intent)?.map(|(p, _)| p))
    }

    fn encode_intent_correlated(
        &mut self,
        intent: &ActIntent,
    ) -> Result<Option<(OutboundPayload, Option<String>)>, String> {
        let (corr_id, req) = match intent {
            ActIntent::Subscribe { subjects, .. } => {
                let req_id = format!("req-{}", self.next_req_id);
                self.next_req_id = self.next_req_id.checked_add(1).expect("req_id fits u64");
                let req = if self.is_private {
                    let opt_slugs = if subjects.is_empty() {
                        None
                    } else {
                        Some(subjects.clone())
                    };
                    let subscription = match self.feed.as_deref() {
                        None | Some("rfq") => pmus_ws_retail::PrivateSubscription::Rfq,
                        Some("order") => pmus_ws_retail::PrivateSubscription::Order {
                            market_slugs: opt_slugs,
                        },
                        Some("order_snapshot") => {
                            pmus_ws_retail::PrivateSubscription::OrderSnapshot {
                                market_slugs: opt_slugs,
                            }
                        }
                        Some("position") => pmus_ws_retail::PrivateSubscription::Position {
                            market_slugs: opt_slugs,
                        },
                        Some("account_balance") => {
                            pmus_ws_retail::PrivateSubscription::AccountBalance
                        }
                        Some(other) => {
                            return Err(format!("unknown PMUS private WS feed {other:?}"));
                        }
                    };
                    pmus_ws_retail::Request::SubscribePrivate {
                        request_id: req_id.clone(),
                        subscription,
                    }
                } else {
                    let scope = if subjects.is_empty() {
                        pmus_ws_retail::MarketSlugScope::AllUnfiltered
                    } else {
                        pmus_ws_retail::MarketSlugScope::Explicit(subjects.clone())
                    };
                    let opt_slugs = if subjects.is_empty() {
                        None
                    } else {
                        Some(subjects.clone())
                    };
                    let subscription = match self.feed.as_deref() {
                        Some("trade" | "trades") => {
                            pmus_ws_retail::MarketsSubscription::Trade { slugs: opt_slugs }
                        }
                        Some("market_data_lite") => {
                            pmus_ws_retail::MarketsSubscription::MarketDataLite {
                                slugs: scope,
                                responses_debounced: self.responses_debounced,
                            }
                        }
                        None | Some("market_data" | "books") => {
                            pmus_ws_retail::MarketsSubscription::MarketData {
                                slugs: scope,
                                responses_debounced: self.responses_debounced,
                            }
                        }
                        Some(other) => {
                            return Err(format!("unknown PMUS markets WS feed {other:?}"));
                        }
                    };
                    pmus_ws_retail::Request::SubscribeMarkets {
                        request_id: req_id.clone(),
                        subscription,
                    }
                };
                (Some(req_id), req)
            }
            ActIntent::Unsubscribe { subjects, .. } => {
                let req_id = match subjects.first() {
                    Some(id) => id.clone(),
                    None => return Err("PMUS unsubscribe requires request_id".to_owned()),
                };
                (
                    Some(req_id.clone()),
                    pmus_ws_retail::Request::Unsubscribe { request_id: req_id },
                )
            }
            ActIntent::OpenStream { .. }
            | ActIntent::RotateDepthSlot { .. }
            | ActIntent::PagedRead { .. }
            | ActIntent::FetchDocument { .. }
            | ActIntent::NtpSync { .. }
            | ActIntent::CloseStream { .. }
            | ActIntent::StopDesk { .. } => return Ok(None),
        };
        let bytes = req
            .to_json_bytes_bounded(self.max_subjects)
            .map_err(|err| err.to_string())?;
        let text = String::from_utf8(bytes).map_err(|err| err.to_string())?;
        Ok(Some((OutboundPayload::WsText(text), corr_id)))
    }
}

// --- 5. Polymarket US Retail REST (`polymarket-us/v1/rest`) --------------------------------------

/// The channel of the Polymarket US activities read. A REST entry's channel is its endpoint,
/// so which reply an entry's stream carries is known from the entry and is not guessed from
/// the reply.
pub const PMUS_ACTIVITIES_CHANNEL: &str = "pmus/v1/portfolio/activities";

/// What a page of a paged read says follows it.
enum Following {
    /// The page says it is the last.
    End,
    /// The page gives what a client sends to read the next.
    Cursor(String),
}

/// What a Polymarket US activities page says follows it, or how the reply is not the page its
/// publisher's schema describes (`PortfolioService_GetActivities`, `GET
/// /v1/portfolio/activities`): it holds `activities`; `eof` says whether it is the last page;
/// and where it is not, `nextCursor` is what a client sends as `cursor` to read the next one.
fn pmus_activities_following(bytes: &[u8]) -> Result<Following, Refusal> {
    let page = codec::json::parse_object(bytes)?;
    let _activities = page.req_array("activities")?;
    if page.req_bool("eof")? {
        return Ok(Following::End);
    }
    let cursor = page.req_str("nextCursor")?;
    if cursor.is_empty() {
        return Err(Refusal::MissingField {
            field: "nextCursor",
        });
    }
    Ok(Following::Cursor(cursor.to_owned()))
}

pub struct PmusRestRetailProjector {
    /// The entry's channel without its parameters: the endpoint whose replies this reads.
    channel: String,
    deduper: DeltaDeduper,
}

impl PmusRestRetailProjector {
    pub fn for_channel(channel: &str) -> Self {
        Self {
            channel: channel.to_owned(),
            deduper: DeltaDeduper::default(),
        }
    }
}

impl FrameProjector for PmusRestRetailProjector {
    fn project_bytes(&mut self, bytes: &[u8]) -> FrameProjection {
        self.project_response("", bytes)
    }

    fn project_response(&mut self, request_target: &str, bytes: &[u8]) -> FrameProjection {
        let mut graph_deltas = Vec::new();
        let mut next_cursor = None;
        let mut seq = SeqField::Unsequenced;
        if self.channel == PMUS_ACTIVITIES_CHANNEL {
            // The read goes on from the cursor the reply states until the reply says `eof`,
            // and holds nothing else from one page to the next. A reply that is not the page
            // its endpoint's schema describes is not read on from.
            match pmus_activities_following(bytes) {
                Ok(Following::End) => {}
                Ok(Following::Cursor(cursor)) => {
                    if request_target.is_empty() {
                        seq = SeqField::Unreadable;
                    } else {
                        match target_with_query_updates(request_target, &[("cursor", cursor)]) {
                            Ok(next) => next_cursor = Some(next),
                            Err(_) => seq = SeqField::Unreadable,
                        }
                    }
                }
                Err(_) => seq = SeqField::Unreadable,
            }
        } else if let Ok(page) = pmus_rest_retail::decode_markets_catalog_page(bytes) {
            for mkt in &page.markets {
                self.deduper.emit_subject_and_refs(
                    &mkt.subject_keys,
                    &mkt.pull_references,
                    &mut graph_deltas,
                );
            }
            if let Some(token) = page.next_page_token {
                if request_target.is_empty() {
                    seq = SeqField::Unreadable;
                } else {
                    match target_with_query_updates(request_target, &[("pageToken", token)]) {
                        Ok(next) => next_cursor = Some(next),
                        Err(_) => seq = SeqField::Unreadable,
                    }
                }
            } else if !request_target.is_empty() && !page.markets.is_empty() {
                // Live PMUS `GET /v1/markets` paginates by `offset` (omitting `nextPageToken`):
                // when a page returns at least the requested `limit`, advance `offset` equivariantly
                // from the requested target URL without hidden per-projector state.
                match parse_query(request_target) {
                    Ok(pairs) => {
                        let mut limit: Option<usize> = None;
                        let mut current_offset = 0usize;
                        for (k, v) in pairs {
                            if k == "limit" {
                                if let Ok(n) = v.parse::<usize>() {
                                    limit = Some(n);
                                }
                            } else if k == "offset" {
                                if let Ok(n) = v.parse::<usize>() {
                                    current_offset = n;
                                }
                            }
                        }
                        if let Some(lim) = limit {
                            if lim > 0 && page.markets.len() >= lim {
                                if let Some(next_off) =
                                    current_offset.checked_add(page.markets.len())
                                {
                                    match target_with_query_updates(
                                        request_target,
                                        &[("offset", next_off.to_string())],
                                    ) {
                                        Ok(next) => next_cursor = Some(next),
                                        Err(_) => seq = SeqField::Unreadable,
                                    }
                                }
                            }
                        }
                    }
                    Err(_) => seq = SeqField::Unreadable,
                }
            }
        } else if let Ok(proj) = pmus_rest_retail::decode_market_slug(bytes) {
            self.deduper.emit_subject_and_refs(
                &proj.subject_keys,
                &proj.pull_references,
                &mut graph_deltas,
            );
        } else if codec::json::parse_object(bytes).is_err() {
            seq = SeqField::Unreadable;
        }
        FrameProjection {
            subscription_id: None,
            seq,
            subject_key: None,
            used_field_dependencies: Vec::new(),
            next_cursor,
            graph_deltas,
            ack_correlation_id: None,
        }
    }

    fn encode_intent(&mut self, _intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        Ok(None)
    }
}

// --- 6. IBKR TWS API (`ibkr/tws-api`, v226..228 protobuf + v100..187 text) -----------------------

/// Strictly parse a canonical multi-asset IBKR contract descriptor with zero exchange narrowing
/// and zero silent fallback:
/// - `"conid:<id>@<exchange>"` (e.g. `"conid:751234567@FORECASTX"`, `"conid:495512552@CME"`)
/// - `"conid:<id>"` (routes via `"SMART"`)
/// - `"<symbol>:<sec_type>:<exchange>:<currency>"` (e.g. `"XSP:OPT:SMART:USD"`, `"ZQ:FUT:CBOT:USD"`)
/// - `"<con_id>"` (bare integer `con_id`, routes via `"SMART"`)
pub fn parse_ibkr_contract_spec(raw: &str) -> Result<ibkr_tws::ContractSpec, String> {
    if let Some(rest) = raw.strip_prefix("conid:") {
        let (id_str, exch) = match rest.split_once('@') {
            Some((id, ex)) if !ex.trim().is_empty() => (id, ex.to_owned()),
            Some(_) => {
                return Err(format!(
                    "invalid IBKR contract descriptor {raw:?}: empty exchange after `@`"
                ));
            }
            None => (rest, "SMART".to_owned()),
        };
        let id = id_str.parse::<i32>().map_err(|_| {
            format!("invalid IBKR contract descriptor {raw:?}: non-integer conid `{id_str}`")
        })?;
        return Ok(ibkr_tws::ContractSpec {
            con_id: Some(id),
            exchange: Some(exch),
            ..ibkr_tws::ContractSpec::default()
        });
    }
    let parts: Vec<&str> = raw.split(':').collect();
    if parts.len() == 4 {
        if parts.iter().any(|p| p.trim().is_empty()) {
            return Err(format!(
                "invalid IBKR contract descriptor {raw:?}: empty component in `<symbol>:<sec_type>:<exchange>:<currency>`"
            ));
        }
        return Ok(ibkr_tws::ContractSpec {
            symbol: Some(parts[0].to_owned()),
            sec_type: Some(parts[1].to_owned()),
            exchange: Some(parts[2].to_owned()),
            currency: Some(parts[3].to_owned()),
            ..ibkr_tws::ContractSpec::default()
        });
    }
    if let Ok(id) = raw.parse::<i32>() {
        return Ok(ibkr_tws::ContractSpec {
            con_id: Some(id),
            exchange: Some("SMART".to_owned()),
            ..ibkr_tws::ContractSpec::default()
        });
    }
    Err(format!(
        "invalid IBKR contract descriptor {raw:?}: expected `conid:<id>[@<exchange>]`, `<symbol>:<sec_type>:<exchange>:<currency>`, or integer `<con_id>`"
    ))
}

/// The request identifiers of the account feed's two requests that take one.
const IBKR_ACCOUNT_SUMMARY_REQ_ID: i32 = 9_001;
const IBKR_EXECUTIONS_REQ_ID: i32 = 9_002;

/// The account summary's tags, by the names the TWS API gives them.
const IBKR_ACCOUNT_SUMMARY_TAGS: &str = "NetLiquidation,TotalCashValue,SettledCash,AvailableFunds,BuyingPower,GrossPositionValue,ExcessLiquidity,FullInitMarginReq,FullMaintMarginReq";

pub struct IbkrTwsProjector {
    server_version: Option<u32>,
    feed: Option<String>,
    client_id: i32,
    depth_rows: i32,
    is_smart_depth: bool,
    next_req_id: i32,
    subject_req_ids: BTreeMap<String, i32>,
    deduper: DeltaDeduper,
}

impl IbkrTwsProjector {
    pub fn resolve_client_id(entry_id: &str, explicit_client_id: Option<i32>) -> i32 {
        match explicit_client_id {
            Some(cid) => cid,
            None => {
                // Deterministic non-colliding client_id in 100..=30_099 derived from entry_id hash.
                let hashed = hash_key_u64(entry_id) % 30_000;
                let offset = i32::try_from(hashed).expect("modulo 30_000 fits i32");
                100 + offset
            }
        }
    }

    pub fn new(
        entry_id: String,
        feed: Option<String>,
        explicit_client_id: Option<i32>,
        depth_rows: Option<i32>,
        is_smart_depth: Option<bool>,
    ) -> Result<Self, String> {
        let resolved_depth_rows = match depth_rows {
            Some(rows) if rows >= 1 => rows,
            Some(other) => {
                return Err(format!(
                    "IBKR TWS entry {entry_id:?} depth_rows must be >= 1, got {other}"
                ));
            }
            None => 10,
        };
        let client_id = Self::resolve_client_id(&entry_id, explicit_client_id);
        Ok(Self {
            server_version: None,
            feed,
            client_id,
            depth_rows: resolved_depth_rows,
            is_smart_depth: is_smart_depth == Some(true),
            next_req_id: 2_000,
            subject_req_ids: BTreeMap::new(),
            deduper: DeltaDeduper::default(),
        })
    }

    pub fn client_id(&self) -> i32 {
        self.client_id
    }

    pub fn negotiated_server_version(&self) -> Option<u32> {
        self.server_version
    }
}

impl Default for IbkrTwsProjector {
    fn default() -> Self {
        Self::new("ibkr_default".to_owned(), None, None, None, None)
            .expect("default IBKR TWS projector parameters are valid")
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
                    ack_correlation_id: None,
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
                let ack_correlation_id = proj.req_id.map(|r| format!("req-{r}"));
                FrameProjection {
                    subscription_id: ack_correlation_id.clone(),
                    seq: SeqField::Unsequenced,
                    subject_key: proj.subject_keys.first().map(|k| k.key.clone()),
                    used_field_dependencies: Vec::new(),
                    next_cursor: None,
                    graph_deltas,
                    ack_correlation_id,
                }
            }
            Err(_) => FrameProjection {
                subscription_id: None,
                seq: SeqField::Unreadable,
                subject_key: None,
                used_field_dependencies: Vec::new(),
                next_cursor: None,
                graph_deltas: Vec::new(),
                ack_correlation_id: None,
            },
        }
    }

    fn encode_intent(&mut self, intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        Ok(self
            .encode_intent_batch(intent)?
            .into_iter()
            .next()
            .map(|(p, _)| p))
    }

    fn encode_intent_correlated(
        &mut self,
        intent: &ActIntent,
    ) -> Result<Option<(OutboundPayload, Option<String>)>, String> {
        Ok(self.encode_intent_batch(intent)?.into_iter().next())
    }

    fn encode_intent_batch(
        &mut self,
        intent: &ActIntent,
    ) -> Result<Vec<(OutboundPayload, Option<String>)>, String> {
        match intent {
            ActIntent::Subscribe { subjects, .. } => {
                if subjects.is_empty() {
                    let req = ibkr_tws::Request::StartApi {
                        client_id: self.client_id,
                        optional_capabilities: String::new(),
                    };
                    let payload = req.to_v228_payload().map_err(|err| err.to_string())?;
                    let mut opening = vec![(OutboundPayload::TwsUnit(payload), None)];
                    if self.feed.as_deref() == Some("account") {
                        // The account as its broker states it, read-only: the summary of every
                        // account the session manages, the positions, and the executions.
                        let summary = ibkr_tws::Request::ReqAccountSummary {
                            req_id: IBKR_ACCOUNT_SUMMARY_REQ_ID,
                            group: "All".to_owned(),
                            tags: IBKR_ACCOUNT_SUMMARY_TAGS.to_owned(),
                        };
                        opening.push((
                            OutboundPayload::TwsUnit(
                                summary.to_v228_payload().map_err(|err| err.to_string())?,
                            ),
                            Some(format!("req-{IBKR_ACCOUNT_SUMMARY_REQ_ID}")),
                        ));
                        opening.push((
                            OutboundPayload::TwsUnit(
                                ibkr_tws::Request::ReqPositions
                                    .to_v228_payload()
                                    .map_err(|err| err.to_string())?,
                            ),
                            None,
                        ));
                        let executions = ibkr_tws::Request::ReqExecutions {
                            req_id: IBKR_EXECUTIONS_REQ_ID,
                            acct_code: None,
                            symbol: None,
                            sec_type: None,
                            exchange: None,
                        };
                        opening.push((
                            OutboundPayload::TwsUnit(
                                executions
                                    .to_v228_payload()
                                    .map_err(|err| err.to_string())?,
                            ),
                            Some(format!("req-{IBKR_EXECUTIONS_REQ_ID}")),
                        ));
                    }
                    return Ok(opening);
                }
                let mut out = Vec::with_capacity(subjects.len());
                for subject in subjects {
                    let req_id = self.next_req_id;
                    self.next_req_id = self
                        .next_req_id
                        .checked_add(1)
                        .ok_or_else(|| "IBKR req_id overflow".to_owned())?;
                    let contract = parse_ibkr_contract_spec(subject)?;
                    let req = match self.feed.as_deref() {
                        Some("mkt_depth") => ibkr_tws::Request::ReqMktDepth {
                            req_id,
                            contract,
                            num_rows: self.depth_rows,
                            is_smart_depth: self.is_smart_depth,
                        },
                        Some(_) | None => ibkr_tws::Request::ReqMktData {
                            req_id,
                            contract,
                            generic_tick_list: String::new(),
                            snapshot: false,
                        },
                    };
                    let payload = req.to_v228_payload().map_err(|err| err.to_string())?;
                    self.subject_req_ids.insert(subject.clone(), req_id);
                    out.push((
                        OutboundPayload::TwsUnit(payload),
                        Some(format!("req-{req_id}")),
                    ));
                }
                Ok(out)
            }
            ActIntent::Unsubscribe { subjects, .. } => {
                let mut out = Vec::new();
                let is_depth = self.feed.as_deref() == Some("mkt_depth");
                for subject in subjects {
                    let Some(req_id) = self.subject_req_ids.remove(subject) else {
                        continue;
                    };
                    let req = if is_depth {
                        ibkr_tws::Request::CancelMktDepth {
                            req_id,
                            is_smart_depth: self.is_smart_depth,
                        }
                    } else {
                        ibkr_tws::Request::CancelMktData { req_id }
                    };
                    let payload = req.to_v228_payload().map_err(|err| err.to_string())?;
                    out.push((OutboundPayload::TwsUnit(payload), None));
                }
                Ok(out)
            }
            ActIntent::RotateDepthSlot {
                slot,
                cancel_subject,
                request_subject,
                ..
            } => {
                let req_id = i32::try_from(*slot)
                    .map_err(|_| "IBKR slot exceeds i32".to_owned())?
                    .checked_add(1_000)
                    .ok_or_else(|| "IBKR req_id overflow".to_owned())?;
                let mut out = Vec::new();
                if let Some(old_subj) = cancel_subject {
                    let _ = self.subject_req_ids.remove(old_subj);
                    let cancel_req = ibkr_tws::Request::CancelMktDepth {
                        req_id,
                        is_smart_depth: self.is_smart_depth,
                    };
                    let cancel_payload = cancel_req
                        .to_v228_payload()
                        .map_err(|err| err.to_string())?;
                    out.push((OutboundPayload::TwsUnit(cancel_payload), None));
                }
                let contract = parse_ibkr_contract_spec(request_subject)?;
                let req = ibkr_tws::Request::ReqMktDepth {
                    req_id,
                    contract,
                    num_rows: self.depth_rows,
                    is_smart_depth: self.is_smart_depth,
                };
                let payload = req.to_v228_payload().map_err(|err| err.to_string())?;
                self.subject_req_ids.insert(request_subject.clone(), req_id);
                out.push((
                    OutboundPayload::TwsUnit(payload),
                    Some(format!("req-{req_id}")),
                ));
                Ok(out)
            }
            ActIntent::OpenStream { .. }
            | ActIntent::PagedRead { .. }
            | ActIntent::FetchDocument { .. }
            | ActIntent::NtpSync { .. }
            | ActIntent::CloseStream { .. }
            | ActIntent::StopDesk { .. } => Ok(Vec::new()),
        }
    }

    fn encode_intent_batch_at(
        &mut self,
        intent: &ActIntent,
        _gate_at: Stamp,
    ) -> Result<Vec<(OutboundPayload, Option<String>)>, String> {
        self.encode_intent_batch(intent)
    }
}

// --- 7. Coinbase Advanced Trade WS (`coinbase/advanced-trade/ws/{public,user}`) ------------------

pub struct CoinbaseWsProjector {
    is_user: bool,
    key_domain: Option<String>,
    feed: Option<String>,
    auth: Option<AuthSpec>,
    entry_id: String,
    max_subjects: Option<usize>,
    jwt_ttl_secs: u64,
}

impl CoinbaseWsProjector {
    pub fn new(
        is_user: bool,
        key_domain: Option<String>,
        feed: Option<String>,
        auth: Option<AuthSpec>,
        entry_id: String,
        max_subjects: Option<usize>,
        jwt_ttl_secs: Option<u64>,
    ) -> Result<Self, String> {
        let ttl = match jwt_ttl_secs {
            Some(secs) if secs >= 1 => secs,
            Some(other) => {
                return Err(format!(
                    "Coinbase WS entry {entry_id:?} jwt_ttl_secs must be >= 1, got {other}"
                ));
            }
            None => 120,
        };
        Ok(Self {
            is_user,
            key_domain,
            feed,
            auth,
            entry_id,
            max_subjects,
            jwt_ttl_secs: ttl,
        })
    }

    fn channel_spec_for(
        &self,
        subjects: &[String],
    ) -> Result<coinbase_ws_advanced::ChannelSpec, String> {
        match self.feed.as_deref() {
            Some("heartbeats") => Ok(coinbase_ws_advanced::ChannelSpec::Heartbeats),
            Some("ticker") => Ok(coinbase_ws_advanced::ChannelSpec::Ticker {
                product_ids: subjects.to_vec(),
            }),
            Some("ticker_batch") => Ok(coinbase_ws_advanced::ChannelSpec::TickerBatch {
                product_ids: subjects.to_vec(),
            }),
            Some("market_trades") => Ok(coinbase_ws_advanced::ChannelSpec::MarketTrades {
                product_ids: subjects.to_vec(),
            }),
            Some("status") => Ok(coinbase_ws_advanced::ChannelSpec::Status {
                product_ids: subjects.to_vec(),
            }),
            Some("level2") => Ok(coinbase_ws_advanced::ChannelSpec::Level2 {
                product_ids: subjects.to_vec(),
            }),
            Some("candles") => Ok(coinbase_ws_advanced::ChannelSpec::Candles {
                product_ids: subjects.to_vec(),
            }),
            Some("user") => Ok(coinbase_ws_advanced::ChannelSpec::User {
                product_ids: subjects.to_vec(),
            }),
            Some("futures_balance_summary") => {
                Ok(coinbase_ws_advanced::ChannelSpec::FuturesBalanceSummary)
            }
            Some(other) => Err(format!("unknown Coinbase WS feed {other:?}")),
            None => {
                if self.is_user {
                    Ok(coinbase_ws_advanced::ChannelSpec::User {
                        product_ids: subjects.to_vec(),
                    })
                } else if subjects.is_empty() {
                    Ok(coinbase_ws_advanced::ChannelSpec::Heartbeats)
                } else {
                    Ok(coinbase_ws_advanced::ChannelSpec::Level2 {
                        product_ids: subjects.to_vec(),
                    })
                }
            }
        }
    }

    fn sign_user_ws_frame(
        &self,
        msg_type: &str,
        channel: &coinbase_ws_advanced::ChannelSpec,
        gate_at: Stamp,
    ) -> Result<(String, String), String> {
        let Some(AuthSpec::JwtBearer {
            key_name_env,
            private_key_env,
        }) = &self.auth
        else {
            return Err(format!(
                "Coinbase user WS entry {:?} requires AuthSpec::JwtBearer",
                self.entry_id
            ));
        };
        let key_name = std::env::var(key_name_env).map_err(|_| {
            format!(
                "missing required JWT key env {key_name_env:?} for entry {:?}",
                self.entry_id
            )
        })?;
        let private_key = std::env::var(private_key_env).map_err(|_| {
            format!(
                "missing required JWT private key env {private_key_env:?} for entry {:?}",
                self.entry_id
            )
        })?;
        let signer = wire::sign::JwtBearerSigner::new(key_name, &private_key, &self.entry_id)
            .map_err(|err| err.to_string())?;
        let now_secs = gate_at.wall_ns / 1_000_000_000;
        let (ch_name, products): (&str, &[String]) = match channel {
            coinbase_ws_advanced::ChannelSpec::Heartbeats => ("heartbeats", &[]),
            coinbase_ws_advanced::ChannelSpec::Ticker { product_ids } => ("ticker", product_ids),
            coinbase_ws_advanced::ChannelSpec::TickerBatch { product_ids } => {
                ("ticker_batch", product_ids)
            }
            coinbase_ws_advanced::ChannelSpec::MarketTrades { product_ids } => {
                ("market_trades", product_ids)
            }
            coinbase_ws_advanced::ChannelSpec::Level2 { product_ids } => ("level2", product_ids),
            coinbase_ws_advanced::ChannelSpec::Status { product_ids } => ("status", product_ids),
            coinbase_ws_advanced::ChannelSpec::Candles { product_ids } => ("candles", product_ids),
            coinbase_ws_advanced::ChannelSpec::User { product_ids } => ("user", product_ids),
            coinbase_ws_advanced::ChannelSpec::FuturesBalanceSummary => {
                ("futures_balance_summary", &[])
            }
        };
        let product_refs: Vec<&str> = products.iter().map(String::as_str).collect();
        signer
            .build_ws_frame_with_redaction(
                msg_type,
                ch_name,
                &product_refs,
                now_secs,
                self.jwt_ttl_secs,
            )
            .map_err(|err| err.to_string())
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
                let ack_correlation_id = match &proj.kind {
                    coinbase_ws_advanced::MessageKind::Subscriptions { .. } => {
                        Some("subscriptions".to_owned())
                    }
                    coinbase_ws_advanced::MessageKind::Heartbeats { .. }
                    | coinbase_ws_advanced::MessageKind::Ticker { .. }
                    | coinbase_ws_advanced::MessageKind::TickerBatch { .. }
                    | coinbase_ws_advanced::MessageKind::MarketTrades { .. }
                    | coinbase_ws_advanced::MessageKind::L2Data { .. }
                    | coinbase_ws_advanced::MessageKind::Status { .. }
                    | coinbase_ws_advanced::MessageKind::Candles { .. }
                    | coinbase_ws_advanced::MessageKind::User
                    | coinbase_ws_advanced::MessageKind::FuturesBalanceSummary
                    | coinbase_ws_advanced::MessageKind::Error { .. } => None,
                };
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
                    ack_correlation_id,
                }
            }
            Err(_) => FrameProjection {
                subscription_id: Some("connection".to_owned()),
                seq: SeqField::Unreadable,
                subject_key: None,
                used_field_dependencies: vec!["sequence_num".to_owned()],
                next_cursor: None,
                graph_deltas: Vec::new(),
                ack_correlation_id: None,
            },
        }
    }

    fn encode_intent(&mut self, intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        Ok(self.encode_intent_correlated(intent)?.map(|(p, _)| p))
    }

    fn encode_intent_correlated(
        &mut self,
        intent: &ActIntent,
    ) -> Result<Option<(OutboundPayload, Option<String>)>, String> {
        if self.is_user {
            return Err(
                "Coinbase user WS signing requires an explicit gate_at Stamp via encode_intent_correlated_at"
                    .to_owned(),
            );
        }
        let req = match intent {
            ActIntent::Subscribe { subjects, .. } => coinbase_ws_advanced::Request::Subscribe {
                channel: self.channel_spec_for(subjects)?,
            },
            ActIntent::Unsubscribe { subjects, .. } => coinbase_ws_advanced::Request::Unsubscribe {
                channel: self.channel_spec_for(subjects)?,
            },
            ActIntent::OpenStream { .. }
            | ActIntent::RotateDepthSlot { .. }
            | ActIntent::PagedRead { .. }
            | ActIntent::FetchDocument { .. }
            | ActIntent::NtpSync { .. }
            | ActIntent::CloseStream { .. }
            | ActIntent::StopDesk { .. } => return Ok(None),
        };
        let bytes = req
            .to_json_bytes_bounded(None, self.max_subjects)
            .map_err(|err| err.to_string())?;
        let text = String::from_utf8(bytes).map_err(|err| err.to_string())?;
        Ok(Some((
            OutboundPayload::WsText(text),
            Some("subscriptions".to_owned()),
        )))
    }

    fn encode_intent_correlated_at(
        &mut self,
        intent: &ActIntent,
        gate_at: Stamp,
    ) -> Result<Option<(OutboundPayload, Option<String>)>, String> {
        let req = match intent {
            ActIntent::Subscribe { subjects, .. } => coinbase_ws_advanced::Request::Subscribe {
                channel: self.channel_spec_for(subjects)?,
            },
            ActIntent::Unsubscribe { subjects, .. } => coinbase_ws_advanced::Request::Unsubscribe {
                channel: self.channel_spec_for(subjects)?,
            },
            ActIntent::OpenStream { .. }
            | ActIntent::RotateDepthSlot { .. }
            | ActIntent::PagedRead { .. }
            | ActIntent::FetchDocument { .. }
            | ActIntent::NtpSync { .. }
            | ActIntent::CloseStream { .. }
            | ActIntent::StopDesk { .. } => return Ok(None),
        };
        if self.is_user {
            // Validate codec syntax + plan subject bound before sealing JWT in `wire` at `gate_at`.
            let _ = req
                .to_json_bytes_bounded(Some("validation-placeholder"), self.max_subjects)
                .map_err(|err| err.to_string())?;
            let (msg_type, channel) = match &req {
                coinbase_ws_advanced::Request::Subscribe { channel } => ("subscribe", channel),
                coinbase_ws_advanced::Request::Unsubscribe { channel } => ("unsubscribe", channel),
            };
            let (wire_text, tape_text) = self.sign_user_ws_frame(msg_type, channel, gate_at)?;
            return Ok(Some((
                OutboundPayload::WsRedactedText {
                    wire_text,
                    tape_text,
                },
                Some("subscriptions".to_owned()),
            )));
        }
        let bytes = req
            .to_json_bytes_bounded(None, self.max_subjects)
            .map_err(|err| err.to_string())?;
        let text = String::from_utf8(bytes).map_err(|err| err.to_string())?;
        Ok(Some((
            OutboundPayload::WsText(text),
            Some("subscriptions".to_owned()),
        )))
    }
}

// --- 8. Coinbase REST v3 (`coinbase/api/v3/brokerage`) -------------------------------------------

/// The channel of Coinbase's accounts read.
pub const COINBASE_ACCOUNTS_CHANNEL: &str = "coinbase/api/v3/brokerage/accounts";

/// What a Coinbase accounts page says follows it, or how the reply is not the page Coinbase
/// describes (`GET /api/v3/brokerage/accounts`): it holds `accounts`; `has_next` says
/// "whether there are additional pages for this query"; and where there are, `cursor` is the
/// string to pass in the next call.
fn coinbase_accounts_following(bytes: &[u8]) -> Result<Following, Refusal> {
    let page = codec::json::parse_object(bytes)?;
    let _accounts = page.req_array("accounts")?;
    if !page.req_bool("has_next")? {
        return Ok(Following::End);
    }
    let cursor = page.req_str("cursor")?;
    if cursor.is_empty() {
        return Err(Refusal::MissingField { field: "cursor" });
    }
    Ok(Following::Cursor(cursor.to_owned()))
}

pub struct CoinbaseRestV3Projector {
    /// The entry's channel without its parameters: the endpoint whose replies this reads.
    channel: String,
    deduper: DeltaDeduper,
}

impl CoinbaseRestV3Projector {
    pub fn for_channel(channel: &str) -> Self {
        Self {
            channel: channel.to_owned(),
            deduper: DeltaDeduper::default(),
        }
    }
}

impl FrameProjector for CoinbaseRestV3Projector {
    fn project_bytes(&mut self, bytes: &[u8]) -> FrameProjection {
        self.project_response("", bytes)
    }

    fn project_response(&mut self, request_target: &str, bytes: &[u8]) -> FrameProjection {
        let mut graph_deltas = Vec::new();
        let mut next_cursor = None;
        let mut seq = SeqField::Unsequenced;
        if self.channel == COINBASE_ACCOUNTS_CHANNEL {
            match coinbase_accounts_following(bytes) {
                Ok(Following::End) => {}
                Ok(Following::Cursor(cursor)) => {
                    if request_target.is_empty() {
                        seq = SeqField::Unreadable;
                    } else {
                        match target_with_query_updates(request_target, &[("cursor", cursor)]) {
                            Ok(next) => next_cursor = Some(next),
                            Err(_) => seq = SeqField::Unreadable,
                        }
                    }
                }
                Err(_) => seq = SeqField::Unreadable,
            }
        } else if let Ok(page) = coinbase_rest_v3::decode_products_page(bytes) {
            for prod in &page.products {
                self.deduper.emit_subject_and_refs(
                    &prod.subject_keys,
                    &prod.pull_references,
                    &mut graph_deltas,
                );
            }
            if page.has_next == Some(true) && !page.products.is_empty() {
                // Derive current offset equivariantly from the actual requested HTTP target
                // (never hidden mutable per-projector state, never a hardcoded URL fallback).
                if request_target.is_empty() {
                    seq = SeqField::Unreadable;
                } else {
                    match parse_query(request_target) {
                        Ok(pairs) => {
                            let mut current_offset = 0u32;
                            for (k, v) in pairs {
                                if k == "offset" {
                                    if let Ok(parsed) = v.parse::<u32>() {
                                        current_offset = parsed;
                                    }
                                }
                            }
                            if let Ok(page_len) = u32::try_from(page.products.len()) {
                                if let Some(next_off) = current_offset.checked_add(page_len) {
                                    match target_with_query_updates(
                                        request_target,
                                        &[("offset", next_off.to_string())],
                                    ) {
                                        Ok(next) => next_cursor = Some(next),
                                        Err(_) => seq = SeqField::Unreadable,
                                    }
                                }
                            }
                        }
                        Err(_) => seq = SeqField::Unreadable,
                    }
                }
            }
        } else if let Ok(prod) = coinbase_rest_v3::decode_product(bytes) {
            self.deduper.emit_subject_and_refs(
                &prod.subject_keys,
                &prod.pull_references,
                &mut graph_deltas,
            );
        } else if codec::json::parse_object(bytes).is_err() {
            seq = SeqField::Unreadable;
        }
        FrameProjection {
            subscription_id: None,
            seq,
            subject_key: None,
            used_field_dependencies: Vec::new(),
            next_cursor,
            graph_deltas,
            ack_correlation_id: None,
        }
    }

    fn encode_intent(&mut self, _intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        Ok(None)
    }
}

// --- 9. ForecastEx public S3 (`forecastex/public-s3`) --------------------------------------------

pub struct ForecastExS3Projector {
    deduper: DeltaDeduper,
}

impl ForecastExS3Projector {
    pub fn new(_endpoint: String) -> Self {
        Self {
            deduper: DeltaDeduper::default(),
        }
    }
}

impl Default for ForecastExS3Projector {
    fn default() -> Self {
        Self::new(String::new())
    }
}

impl FrameProjector for ForecastExS3Projector {
    fn project_bytes(&mut self, bytes: &[u8]) -> FrameProjection {
        self.project_response("", bytes)
    }

    fn project_response(&mut self, request_target: &str, bytes: &[u8]) -> FrameProjection {
        let mut graph_deltas = Vec::new();
        let mut next_cursor = None;
        let mut seq = SeqField::Unsequenced;
        let trimmed = bytes.iter().position(|b| !b.is_ascii_whitespace());
        if let Some(pos) = trimmed {
            if bytes[pos] == b'<' {
                match parse_s3_list_bucket_xml(bytes) {
                    Ok(list) => {
                        for key in &list.keys {
                            let sk = SubjectKey::new("forecastex.s3_key", key.clone());
                            let url =
                                format!("https://{}/{key}", catalog_sources::FORECASTEX_S3_HOST);
                            let pr = PullReference::new("s3_object", "forecastex.s3_url", url);
                            self.deduper
                                .emit_subject_and_refs(&[sk], &[pr], &mut graph_deltas);
                        }
                        if list.is_truncated {
                            if let Some(tok) = list.next_continuation_token {
                                if request_target.is_empty() {
                                    seq = SeqField::Unreadable;
                                } else {
                                    match target_with_query_updates(
                                        request_target,
                                        &[
                                            ("list-type", "2".to_owned()),
                                            ("continuation-token", tok),
                                        ],
                                    ) {
                                        Ok(next) => next_cursor = Some(next),
                                        Err(_) => seq = SeqField::Unreadable,
                                    }
                                }
                            }
                        }
                    }
                    Err(_) => seq = SeqField::Unreadable,
                }
                return FrameProjection {
                    subscription_id: None,
                    seq,
                    subject_key: None,
                    used_field_dependencies: Vec::new(),
                    next_cursor,
                    graph_deltas,
                    ack_correlation_id: None,
                };
            }
        }
        match std::str::from_utf8(bytes) {
            Ok(text) => {
                let mut lines = text.lines().filter(|l| !l.trim().is_empty());
                if let Some(header_line) = lines.next() {
                    match parse_csv_line(header_line) {
                        Ok(headers) => {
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
                        Err(_) => seq = SeqField::Unreadable,
                    }
                } else {
                    seq = SeqField::Unreadable;
                }
            }
            Err(_) => seq = SeqField::Unreadable,
        }
        FrameProjection {
            subscription_id: None,
            seq,
            subject_key: None,
            used_field_dependencies: Vec::new(),
            next_cursor,
            graph_deltas,
            ack_correlation_id: None,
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
        let mut seq = SeqField::Unsequenced;
        match std::str::from_utf8(bytes) {
            Ok(text) => {
                let mut lines = text.lines().filter(|l| !l.trim().is_empty());
                if let Some(header_line) = lines.next() {
                    if header_line.contains(',') {
                        match parse_csv_line(header_line) {
                            Ok(headers) => {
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
                            Err(_) => seq = SeqField::Unreadable,
                        }
                    } else {
                        match parse_ftp_nlst_entries(bytes) {
                            Ok(entries) => {
                                for entry in entries {
                                    let sk = SubjectKey::new("cme.ftp_entry", entry);
                                    self.deduper.emit_subject_and_refs(
                                        &[sk],
                                        &[],
                                        &mut graph_deltas,
                                    );
                                }
                            }
                            Err(_) => seq = SeqField::Unreadable,
                        }
                    }
                } else {
                    seq = SeqField::Unreadable;
                }
            }
            Err(_) => seq = SeqField::Unreadable,
        }
        FrameProjection {
            subscription_id: None,
            seq,
            subject_key: None,
            used_field_dependencies: Vec::new(),
            next_cursor: None,
            graph_deltas,
            ack_correlation_id: None,
        }
    }

    fn select_directory_entry(&self, listing_bytes: &[u8]) -> Result<Option<String>, String> {
        let entries = parse_ftp_nlst_entries(listing_bytes).map_err(|err| err.to_string())?;
        Ok(select_latest_cme_event_contracts(&entries))
    }

    fn encode_intent(&mut self, _intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        Ok(None)
    }
}
