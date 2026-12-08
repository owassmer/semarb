//! Polymarket US Retail WebSocket session grammar (`polymarket-us/v1/ws`: `/v1/ws/markets`
//! and `/v1/ws/private`).
//!
//! Enforces documented subscription limits (`<= 100` explicit slugs per `MARKET_DATA`
//! subscription) and preserves absent wire fields explicitly (`settlement_preliminary: Option<bool>`
//! is `None` when omitted on retail frames — never defaulted to `false`).

use serde_json::{Map, Value};

use crate::json::{parse_object, JsonObject};
use crate::{PullReference, Refusal, SourceInstant, SubjectKey};

/// Grammar identifiers matching Polymarket US Retail WebSocket endpoints.
pub const GRAMMAR_MARKETS: &str = "polymarket-us/v1/ws/markets";
pub const GRAMMAR_PRIVATE: &str = "polymarket-us/v1/ws/private";

/// Documented maximum explicit market slugs per subscription (`markets.md`).
pub const MAX_SLUGS_PER_SUB: usize = 100;

/// Explicit scope of market slugs for `SUBSCRIPTION_TYPE_MARKET_DATA` / `_LITE`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MarketSlugScope {
    /// Explicit list of `1..=100` market slugs.
    Explicit(Vec<String>),
    /// Unfiltered empty list `[]` (subscribes all markets on the retail server).
    AllUnfiltered,
}

/// Markets WebSocket subscription specification (`/v1/ws/markets`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MarketsSubscription {
    MarketData {
        slugs: MarketSlugScope,
        responses_debounced: bool,
    },
    MarketDataLite {
        slugs: MarketSlugScope,
        responses_debounced: bool,
    },
    Trade {
        slugs: Option<Vec<String>>,
    },
}

/// Private WebSocket subscription specification (`/v1/ws/private`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PrivateSubscription {
    Order { market_slugs: Option<Vec<String>> },
    OrderSnapshot { market_slugs: Option<Vec<String>> },
    Position { market_slugs: Option<Vec<String>> },
    AccountBalance,
    Rfq,
}

/// Outbound command on Polymarket US Retail WebSockets (zero order/quote constructors).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Request {
    SubscribeMarkets {
        request_id: String,
        subscription: MarketsSubscription,
    },
    SubscribePrivate {
        request_id: String,
        subscription: PrivateSubscription,
    },
    Unsubscribe {
        request_id: String,
    },
}

fn validate_request_id(request_id: &str) -> Result<(), Refusal> {
    if request_id.is_empty() {
        return Err(Refusal::RequestBound {
            parameter: "requestId",
            detail: "must be non-empty".to_owned(),
        });
    }
    Ok(())
}

fn validate_slugs(list: &[String], max_subjects: Option<usize>) -> Result<Value, Refusal> {
    if list.is_empty() {
        return Err(Refusal::RequestBound {
            parameter: "marketSlugs",
            detail: "explicit marketSlugs list must not be empty".to_owned(),
        });
    }
    if let Some(cap) = max_subjects {
        if list.len() > cap {
            return Err(Refusal::RequestBound {
                parameter: "marketSlugs",
                detail: format!(
                    "contains {} slugs, exceeding configured cap {cap}",
                    list.len()
                ),
            });
        }
    }
    Ok(Value::Array(
        list.iter().map(|s| Value::String(s.clone())).collect(),
    ))
}

impl Request {
    /// Encode this typed command to canonical JSON UTF-8 bytes (pure wire grammar validation;
    /// pass operational plan quotas via [`Self::to_json_bytes_bounded`]).
    pub fn to_json_bytes(&self) -> Result<Vec<u8>, Refusal> {
        self.to_json_bytes_bounded(None)
    }

    /// Encode this typed command to canonical JSON UTF-8 bytes enforcing an optional data-driven
    /// operational `max_subjects` cap from the active plan / world specification.
    pub fn to_json_bytes_bounded(&self, max_subjects: Option<usize>) -> Result<Vec<u8>, Refusal> {
        let mut root = Map::new();
        match self {
            Request::SubscribeMarkets {
                request_id,
                subscription,
            } => {
                validate_request_id(request_id)?;
                let mut sub = Map::new();
                sub.insert("requestId".to_owned(), Value::String(request_id.clone()));
                match subscription {
                    MarketsSubscription::MarketData {
                        slugs,
                        responses_debounced,
                    } => {
                        sub.insert(
                            "subscriptionType".to_owned(),
                            Value::String("SUBSCRIPTION_TYPE_MARKET_DATA".to_owned()),
                        );
                        let slugs_val = match slugs {
                            MarketSlugScope::Explicit(list) => validate_slugs(list, max_subjects)?,
                            MarketSlugScope::AllUnfiltered => Value::Array(Vec::new()),
                        };
                        sub.insert("marketSlugs".to_owned(), slugs_val);
                        if *responses_debounced {
                            sub.insert("responsesDebounced".to_owned(), Value::Bool(true));
                        }
                    }
                    MarketsSubscription::MarketDataLite {
                        slugs,
                        responses_debounced,
                    } => {
                        sub.insert(
                            "subscriptionType".to_owned(),
                            Value::String("SUBSCRIPTION_TYPE_MARKET_DATA_LITE".to_owned()),
                        );
                        let slugs_val = match slugs {
                            MarketSlugScope::Explicit(list) => validate_slugs(list, max_subjects)?,
                            MarketSlugScope::AllUnfiltered => Value::Array(Vec::new()),
                        };
                        sub.insert("marketSlugs".to_owned(), slugs_val);
                        if *responses_debounced {
                            sub.insert("responsesDebounced".to_owned(), Value::Bool(true));
                        }
                    }
                    MarketsSubscription::Trade { slugs } => {
                        sub.insert(
                            "subscriptionType".to_owned(),
                            Value::String("SUBSCRIPTION_TYPE_TRADE".to_owned()),
                        );
                        if let Some(list) = slugs {
                            sub.insert(
                                "marketSlugs".to_owned(),
                                validate_slugs(list, max_subjects)?,
                            );
                        }
                    }
                }
                root.insert("subscribe".to_owned(), Value::Object(sub));
            }
            Request::SubscribePrivate {
                request_id,
                subscription,
            } => {
                validate_request_id(request_id)?;
                let mut sub = Map::new();
                sub.insert("requestId".to_owned(), Value::String(request_id.clone()));
                match subscription {
                    PrivateSubscription::Order { market_slugs } => {
                        sub.insert(
                            "subscriptionType".to_owned(),
                            Value::String("SUBSCRIPTION_TYPE_ORDER".to_owned()),
                        );
                        if let Some(list) = market_slugs {
                            sub.insert(
                                "marketSlugs".to_owned(),
                                validate_slugs(list, max_subjects)?,
                            );
                        }
                    }
                    PrivateSubscription::OrderSnapshot { market_slugs } => {
                        sub.insert(
                            "subscriptionType".to_owned(),
                            Value::String("SUBSCRIPTION_TYPE_ORDER_SNAPSHOT".to_owned()),
                        );
                        if let Some(list) = market_slugs {
                            sub.insert(
                                "marketSlugs".to_owned(),
                                validate_slugs(list, max_subjects)?,
                            );
                        }
                    }
                    PrivateSubscription::Position { market_slugs } => {
                        sub.insert(
                            "subscriptionType".to_owned(),
                            Value::String("SUBSCRIPTION_TYPE_POSITION".to_owned()),
                        );
                        if let Some(list) = market_slugs {
                            sub.insert(
                                "marketSlugs".to_owned(),
                                validate_slugs(list, max_subjects)?,
                            );
                        }
                    }
                    PrivateSubscription::AccountBalance => {
                        sub.insert(
                            "subscriptionType".to_owned(),
                            Value::String("SUBSCRIPTION_TYPE_ACCOUNT_BALANCE".to_owned()),
                        );
                    }
                    PrivateSubscription::Rfq => {
                        sub.insert(
                            "subscriptionType".to_owned(),
                            Value::String("SUBSCRIPTION_TYPE_RFQ".to_owned()),
                        );
                    }
                }
                root.insert("subscribe".to_owned(), Value::Object(sub));
            }
            Request::Unsubscribe { request_id } => {
                validate_request_id(request_id)?;
                let mut unsub = Map::new();
                unsub.insert("requestId".to_owned(), Value::String(request_id.clone()));
                root.insert("unsubscribe".to_owned(), Value::Object(unsub));
            }
        }
        serde_json::to_vec(&Value::Object(root)).map_err(|err| Refusal::BadFraming {
            part: "pmus_ws_retail::Request",
            detail: err.to_string(),
        })
    }
}

/// Closed `marketData.state` enumeration as stated on the wire.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MarketState {
    Unspecified,
    Preopen,
    Open,
    Suspended,
    Halted,
    Closed,
    Expired,
    Terminated,
    MatchAndCloseAuction,
}

impl MarketState {
    fn parse(raw: &str) -> Result<Self, Refusal> {
        match raw {
            "MARKET_STATE_UNSPECIFIED" => Ok(MarketState::Unspecified),
            "MARKET_STATE_PREOPEN" => Ok(MarketState::Preopen),
            "MARKET_STATE_OPEN" => Ok(MarketState::Open),
            "MARKET_STATE_SUSPENDED" => Ok(MarketState::Suspended),
            "MARKET_STATE_HALTED" => Ok(MarketState::Halted),
            "MARKET_STATE_CLOSED" => Ok(MarketState::Closed),
            "MARKET_STATE_EXPIRED" => Ok(MarketState::Expired),
            "MARKET_STATE_TERMINATED" => Ok(MarketState::Terminated),
            "MARKET_STATE_MATCH_AND_CLOSE_AUCTION" => Ok(MarketState::MatchAndCloseAuction),
            other => Err(Refusal::UnknownVariant {
                field: "marketData.state",
                value: other.to_owned(),
            }),
        }
    }
}

/// Closed `stats.settlementPriceCalculationMethod` enumeration as stated on the wire.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SettlementCalculationMethod {
    Unspecified,
    EventTier1,
    EventTier2,
    EventTier3,
    EventTier4,
    FuturesTier1,
    FuturesTier2,
    FuturesTier3,
    FuturesTier4,
}

impl SettlementCalculationMethod {
    fn parse(raw: &str) -> Result<Self, Refusal> {
        match raw {
            "SETTLEMENT_PRICE_CALCULATION_METHOD_UNSPECIFIED" => {
                Ok(SettlementCalculationMethod::Unspecified)
            }
            "SETTLEMENT_PRICE_CALCULATION_METHOD_EVENT_TIER_1" => {
                Ok(SettlementCalculationMethod::EventTier1)
            }
            "SETTLEMENT_PRICE_CALCULATION_METHOD_EVENT_TIER_2" => {
                Ok(SettlementCalculationMethod::EventTier2)
            }
            "SETTLEMENT_PRICE_CALCULATION_METHOD_EVENT_TIER_3" => {
                Ok(SettlementCalculationMethod::EventTier3)
            }
            "SETTLEMENT_PRICE_CALCULATION_METHOD_EVENT_TIER_4" => {
                Ok(SettlementCalculationMethod::EventTier4)
            }
            "SETTLEMENT_PRICE_CALCULATION_METHOD_FUTURES_TIER_1" => {
                Ok(SettlementCalculationMethod::FuturesTier1)
            }
            "SETTLEMENT_PRICE_CALCULATION_METHOD_FUTURES_TIER_2" => {
                Ok(SettlementCalculationMethod::FuturesTier2)
            }
            "SETTLEMENT_PRICE_CALCULATION_METHOD_FUTURES_TIER_3" => {
                Ok(SettlementCalculationMethod::FuturesTier3)
            }
            "SETTLEMENT_PRICE_CALCULATION_METHOD_FUTURES_TIER_4" => {
                Ok(SettlementCalculationMethod::FuturesTier4)
            }
            other => Err(Refusal::UnknownVariant {
                field: "marketData.stats.settlementPriceCalculationMethod",
                value: other.to_owned(),
            }),
        }
    }
}

/// Closed `rfqEvent` variant enumeration (`private.md`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RfqVariant {
    RfqCreated {
        rfq_id: String,
        symbol: String,
    },
    RfqClosed {
        rfq_id: String,
        symbol: String,
    },
    RfqTrade {
        trade_id: String,
        symbol: String,
    },
    QuoteCreated {
        quote_id: Option<String>,
        rfq_id: Option<String>,
    },
    QuoteDeleted {
        quote_id: Option<String>,
        rfq_id: Option<String>,
    },
    QuoteAccepted {
        quote_id: Option<String>,
        rfq_id: Option<String>,
    },
    QuoteConfirmed {
        quote_id: Option<String>,
        rfq_id: Option<String>,
    },
    QuoteExecuted {
        quote_id: Option<String>,
        rfq_id: Option<String>,
    },
}

/// Closed message kind enumeration for Polymarket US Retail WebSocket frames.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MessageKind {
    Heartbeat,
    Error {
        subscription_type: Option<String>,
        message: String,
    },
    MarketData {
        market_slug: String,
        state: Option<MarketState>,
        settlement_method: Option<SettlementCalculationMethod>,
        /// Explicitly `None` when omitted on the wire (never defaulted to `false`).
        settlement_preliminary: Option<bool>,
        settlement_set_time: Option<SourceInstant>,
    },
    MarketDataLite {
        market_slug: String,
    },
    Trade {
        trade_id: Option<String>,
        market_slug: String,
    },
    RfqEvent(RfqVariant),
    OrderSnapshot {
        eof: Option<bool>,
    },
    OrderUpdate {
        trade_id: Option<String>,
    },
    PositionUpdate {
        trade_id: Option<String>,
    },
    AccountBalancesSnapshot,
    AccountBalancesUpdate,
}

/// Decoded wire projection of one Polymarket US Retail WS frame (zero semantic assertions).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Projection {
    pub request_id: Option<String>,
    pub kind: MessageKind,
    pub source_instant: Option<SourceInstant>,
    pub subject_keys: Vec<SubjectKey>,
    pub pull_references: Vec<PullReference>,
}

fn extract_combo_legs(refs: &mut Vec<PullReference>, rfq: &JsonObject) -> Result<(), Refusal> {
    if let Some(legs) = rfq.opt_array("comboLegs")? {
        for item in legs {
            let leg = item.as_obj("rfq.comboLegs[]")?;
            if let Some(sym) = leg.opt_nonempty_str("symbol")? {
                refs.push(PullReference::new("combo_leg", "pmus.market_slug", sym));
            }
        }
    }
    Ok(())
}

fn decode_rfq_event(
    rfq_event: &JsonObject,
    keys: &mut Vec<SubjectKey>,
    refs: &mut Vec<PullReference>,
) -> Result<(RfqVariant, Option<SourceInstant>), Refusal> {
    if let Some(ev) = rfq_event.opt_obj("rfqCreated")? {
        let rfq = ev.req_obj("rfq")?;
        let rfq_id = rfq.req_str("id")?.to_owned();
        let symbol = rfq.req_str("symbol")?.to_owned();
        keys.push(SubjectKey::new("pmus.rfq_id", rfq_id.clone()));
        keys.push(SubjectKey::new("pmus.combo_symbol", symbol.clone()));
        extract_combo_legs(refs, rfq)?;
        let instant = match rfq.opt_nonempty_str("updatedTime")? {
            Some(s) => Some(SourceInstant::Rfc3339(s.to_owned())),
            None => rfq
                .opt_nonempty_str("createdTime")?
                .map(|s| SourceInstant::Rfc3339(s.to_owned())),
        };
        return Ok((RfqVariant::RfqCreated { rfq_id, symbol }, instant));
    }
    if let Some(ev) = rfq_event.opt_obj("rfqClosed")? {
        let rfq = ev.req_obj("rfq")?;
        let rfq_id = rfq.req_str("id")?.to_owned();
        let symbol = rfq.req_str("symbol")?.to_owned();
        keys.push(SubjectKey::new("pmus.rfq_id", rfq_id.clone()));
        keys.push(SubjectKey::new("pmus.combo_symbol", symbol.clone()));
        extract_combo_legs(refs, rfq)?;
        let instant = match rfq.opt_nonempty_str("updatedTime")? {
            Some(s) => Some(SourceInstant::Rfc3339(s.to_owned())),
            None => rfq
                .opt_nonempty_str("createdTime")?
                .map(|s| SourceInstant::Rfc3339(s.to_owned())),
        };
        return Ok((RfqVariant::RfqClosed { rfq_id, symbol }, instant));
    }
    if let Some(ev) = rfq_event.opt_obj("rfqTrade")? {
        let trade = ev.req_obj("trade")?;
        let trade_id = trade.req_str("tradeId")?.to_owned();
        let symbol = trade.req_str("symbol")?.to_owned();
        keys.push(SubjectKey::new("pmus.combo_symbol", symbol.clone()));
        let instant = trade
            .opt_nonempty_str("executedTime")?
            .map(|s| SourceInstant::Rfc3339(s.to_owned()));
        return Ok((RfqVariant::RfqTrade { trade_id, symbol }, instant));
    }
    let quote_fields = [
        "quoteCreated",
        "quoteDeleted",
        "quoteAccepted",
        "quoteConfirmed",
        "quoteExecuted",
    ];
    for field in quote_fields {
        if let Some(ev) = rfq_event.opt_obj(field)? {
            let (quote_id, rfq_id, instant) = match ev.opt_obj("quote")? {
                Some(q) => {
                    let qid = q.opt_nonempty_str("id")?.map(str::to_owned);
                    let rid = q.opt_nonempty_str("rfqId")?.map(str::to_owned);
                    if let Some(ref id) = qid {
                        keys.push(SubjectKey::new("pmus.quote_id", id.clone()));
                    }
                    if let Some(ref id) = rid {
                        keys.push(SubjectKey::new("pmus.rfq_id", id.clone()));
                    }
                    let ts = match q.opt_nonempty_str("updatedTime")? {
                        Some(s) => Some(SourceInstant::Rfc3339(s.to_owned())),
                        None => q
                            .opt_nonempty_str("createdTime")?
                            .map(|s| SourceInstant::Rfc3339(s.to_owned())),
                    };
                    (qid, rid, ts)
                }
                None => (None, None, None),
            };
            let variant = match field {
                "quoteCreated" => RfqVariant::QuoteCreated { quote_id, rfq_id },
                "quoteDeleted" => RfqVariant::QuoteDeleted { quote_id, rfq_id },
                "quoteAccepted" => RfqVariant::QuoteAccepted { quote_id, rfq_id },
                "quoteConfirmed" => RfqVariant::QuoteConfirmed { quote_id, rfq_id },
                "quoteExecuted" => RfqVariant::QuoteExecuted { quote_id, rfq_id },
                other => {
                    return Err(Refusal::UnknownVariant {
                        field: "rfqEvent",
                        value: other.to_owned(),
                    });
                }
            };
            return Ok((variant, instant));
        }
    }
    let found: Vec<&str> = rfq_event.keys().collect();
    Err(Refusal::UnknownVariant {
        field: "rfqEvent",
        value: found.join(","),
    })
}

/// Strictly decode one Polymarket US Retail WS JSON frame into its wire projection.
pub fn decode(bytes: &[u8]) -> Result<Projection, Refusal> {
    let root = parse_object(bytes)?;
    let request_id = root.opt_nonempty_str("requestId")?.map(str::to_owned);
    let mut subject_keys = Vec::new();
    let mut pull_references = Vec::new();
    let mut source_instant = None;

    if root.opt_obj("heartbeat")?.is_some() {
        return Ok(Projection {
            request_id,
            kind: MessageKind::Heartbeat,
            source_instant: None,
            subject_keys,
            pull_references,
        });
    }

    if let Some(err_msg) = root.opt_str("error")? {
        let subscription_type = root
            .opt_nonempty_str("subscriptionType")?
            .map(str::to_owned);
        return Ok(Projection {
            request_id,
            kind: MessageKind::Error {
                subscription_type,
                message: err_msg.to_owned(),
            },
            source_instant: None,
            subject_keys,
            pull_references,
        });
    }

    if let Some(md) = root.opt_obj("marketData")? {
        let market_slug = md.req_str("marketSlug")?.to_owned();
        subject_keys.push(SubjectKey::new("pmus.market_slug", market_slug.clone()));
        let state = match md.opt_nonempty_str("state")? {
            Some(s) => Some(MarketState::parse(s)?),
            None => None,
        };
        source_instant = md
            .opt_nonempty_str("transactTime")?
            .map(|s| SourceInstant::Rfc3339(s.to_owned()));
        let (settlement_method, settlement_preliminary, settlement_set_time) =
            match md.opt_obj("stats")? {
                Some(stats) => {
                    let method = match stats.opt_nonempty_str("settlementPriceCalculationMethod")? {
                        Some(m) => Some(SettlementCalculationMethod::parse(m)?),
                        None => None,
                    };
                    // Check both retail (`settlementPreliminaryFlag`) and docs (`settlementPreliminary`)
                    // without ever defaulting an absent field to `false`.
                    let prelim = match stats.opt_bool("settlementPreliminaryFlag")? {
                        Some(v) => Some(v),
                        None => stats.opt_bool("settlementPreliminary")?,
                    };
                    let set_time = stats
                        .opt_nonempty_str("settlementSetTime")?
                        .map(|s| SourceInstant::Rfc3339(s.to_owned()));
                    (method, prelim, set_time)
                }
                None => (None, None, None),
            };
        return Ok(Projection {
            request_id,
            kind: MessageKind::MarketData {
                market_slug,
                state,
                settlement_method,
                settlement_preliminary,
                settlement_set_time,
            },
            source_instant,
            subject_keys,
            pull_references,
        });
    }

    if let Some(mdl) = root.opt_obj("marketDataLite")? {
        let market_slug = mdl.req_str("marketSlug")?.to_owned();
        subject_keys.push(SubjectKey::new("pmus.market_slug", market_slug.clone()));
        return Ok(Projection {
            request_id,
            kind: MessageKind::MarketDataLite { market_slug },
            source_instant: None,
            subject_keys,
            pull_references,
        });
    }

    if let Some(trade) = root.opt_obj("trade")? {
        let market_slug = trade.req_str("marketSlug")?.to_owned();
        let trade_id = trade.opt_nonempty_str("id")?.map(str::to_owned);
        subject_keys.push(SubjectKey::new("pmus.market_slug", market_slug.clone()));
        source_instant = trade
            .opt_nonempty_str("tradeTime")?
            .map(|s| SourceInstant::Rfc3339(s.to_owned()));
        return Ok(Projection {
            request_id,
            kind: MessageKind::Trade {
                trade_id,
                market_slug,
            },
            source_instant,
            subject_keys,
            pull_references,
        });
    }

    if let Some(rfq_event) = root.opt_obj("rfqEvent")? {
        let (variant, instant) =
            decode_rfq_event(rfq_event, &mut subject_keys, &mut pull_references)?;
        return Ok(Projection {
            request_id,
            kind: MessageKind::RfqEvent(variant),
            source_instant: instant,
            subject_keys,
            pull_references,
        });
    }

    if let Some(snap) = root.opt_obj("orderSubscriptionSnapshot")? {
        let eof = snap.opt_bool("eof")?;
        if let Some(orders) = snap.opt_array("orders")? {
            for item in orders {
                let order = item.as_obj("orderSubscriptionSnapshot.orders[]")?;
                if let Some(slug) = order.opt_nonempty_str("marketSlug")? {
                    subject_keys.push(SubjectKey::new("pmus.market_slug", slug));
                }
            }
        }
        return Ok(Projection {
            request_id,
            kind: MessageKind::OrderSnapshot { eof },
            source_instant: None,
            subject_keys,
            pull_references,
        });
    }

    if let Some(upd) = root.opt_obj("orderSubscriptionUpdate")? {
        let trade_id = match upd.opt_obj("execution")? {
            Some(exec) => {
                if let Some(order) = exec.opt_obj("order")? {
                    if let Some(slug) = order.opt_nonempty_str("marketSlug")? {
                        subject_keys.push(SubjectKey::new("pmus.market_slug", slug));
                    }
                }
                source_instant = exec
                    .opt_nonempty_str("transactTime")?
                    .map(|s| SourceInstant::Rfc3339(s.to_owned()));
                exec.opt_nonempty_str("tradeId")?.map(str::to_owned)
            }
            None => None,
        };
        return Ok(Projection {
            request_id,
            kind: MessageKind::OrderUpdate { trade_id },
            source_instant,
            subject_keys,
            pull_references,
        });
    }

    if let Some(pos) = root.opt_obj("positionSubscription")? {
        let trade_id = pos.opt_nonempty_str("tradeId")?.map(str::to_owned);
        source_instant = pos
            .opt_nonempty_str("updateTime")?
            .map(|s| SourceInstant::Rfc3339(s.to_owned()));
        if let Some(slug) = pos.opt_nonempty_str("marketSlug")? {
            subject_keys.push(SubjectKey::new("pmus.market_slug", slug));
        }
        return Ok(Projection {
            request_id,
            kind: MessageKind::PositionUpdate { trade_id },
            source_instant,
            subject_keys,
            pull_references,
        });
    }

    if root.opt_obj("accountBalancesSnapshot")?.is_some() {
        return Ok(Projection {
            request_id,
            kind: MessageKind::AccountBalancesSnapshot,
            source_instant: None,
            subject_keys,
            pull_references,
        });
    }

    if let Some(bal) = root.opt_obj("accountBalancesUpdate")? {
        source_instant = match bal.opt_obj("balanceChange")? {
            Some(bc) => bc
                .opt_nonempty_str("updateTime")?
                .map(|s| SourceInstant::Rfc3339(s.to_owned())),
            None => None,
        };
        return Ok(Projection {
            request_id,
            kind: MessageKind::AccountBalancesUpdate,
            source_instant,
            subject_keys,
            pull_references,
        });
    }

    let found: Vec<&str> = root.keys().collect();
    Err(Refusal::UnknownVariant {
        field: "pmus_ws_retail.envelope",
        value: found.join(","),
    })
}

/// Project one Polymarket US Retail WS JSON frame into the canonical §2 [`exact::tree::Node`],
/// slicing PMUS RFC 3339 timestamps into verbatim calendar field tokens (§3.3).
pub fn project_node(bytes: &[u8]) -> Result<crate::tree::Node, Refusal> {
    use crate::tree::{slice_datetime_fields, DateTimeGrammar, SliceStep};
    const DT_PATHS: &[(&[SliceStep], DateTimeGrammar)] = &[
        (
            &[SliceStep::Key(b"trade"), SliceStep::Key(b"tradeTime")],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[
                SliceStep::Key(b"marketData"),
                SliceStep::Key(b"transactTime"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[
                SliceStep::Key(b"rfqEvent"),
                SliceStep::Key(b"rfqCreated"),
                SliceStep::Key(b"rfq"),
                SliceStep::Key(b"createdTime"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[
                SliceStep::Key(b"rfqEvent"),
                SliceStep::Key(b"rfqClosed"),
                SliceStep::Key(b"rfq"),
                SliceStep::Key(b"createdTime"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[
                SliceStep::Key(b"rfqEvent"),
                SliceStep::Key(b"rfqTrade"),
                SliceStep::Key(b"trade"),
                SliceStep::Key(b"executedTime"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[
                SliceStep::Key(b"positionSubscription"),
                SliceStep::Key(b"updateTime"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[
                SliceStep::Key(b"accountBalancesUpdate"),
                SliceStep::Key(b"balanceChange"),
                SliceStep::Key(b"updateTime"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
    ];
    let mut node = crate::tree::parse_json_node(bytes)?;
    slice_datetime_fields(&mut node, DT_PATHS)?;
    Ok(node)
}
