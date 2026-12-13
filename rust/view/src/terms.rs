//! Declarative venue term records loaded from primary governing documents into [`crate::View`].
//!
//! Every published venue fee, rebate, rounding fold, balance precision, minimum fill increment,
//! contract spec, and order endpoint enters [`crate::View`] as data carrying its archived document
//! SHA-256 digest, verbatim passage, and `[effective_from, effective_until)` UTC validity window.
//! Neither the order gate, nor the scanner, nor replay hardcodes venue rates, dates, or precisions.

use std::collections::BTreeMap;

use exact::amount::Rounding;
use exact::amount::ScalarExpr;
use exact::fees::FeeSchedule;
use exact::instant::{Precision, UtcInstant};
use exact::name::{Clock, Scoped};
use exact::num::{Cmp, Int, Mag, PosMag, PosQ, Sign, Q};
use exact::schema::{Digest, ParamValue};

use crate::state::Listing;

/// Trading liquidity role governed by a fee or rebate term.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum TermRole {
    Taker,
    Maker,
}

/// Verbatim provenance anchor binding a venue term to an archived primary source document.
#[derive(Clone, PartialEq, Eq)]
pub struct TermCitation {
    pub doc_key: String,
    pub sha256: Digest,
    pub file: String,
    pub from: String,
    pub through: String,
}

/// One positive matching condition on listing/order context tags (`term in values`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TermCondition {
    pub term: String,
    pub values: Vec<String>,
}

/// Declarative applicability scope for a [`VenueTermRecord`].
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct TermScope {
    pub role: Option<TermRole>,
    pub when: Vec<TermCondition>,
}

/// Exact rational rate source for a fee formula — either a document-stated constant or a live
/// parameter inherited from the listing (`market -> event -> series`) or account agreement in `View`.
#[derive(Clone, PartialEq, Eq)]
pub enum RateSource {
    Const(Q),
    ListingParam(String),
    ListingParamScaled { param: String, factor: Q },
    AccountParam(String),
}

/// Declarative per-fill fee formula stated in a venue's fee schedule document.
#[derive(Clone, PartialEq, Eq)]
pub enum FeeFormulaSpec {
    Zero,
    Quadratic {
        rate: RateSource,
        trade_rounding: Option<(Rounding, PosQ)>,
    },
    Notional {
        rate: RateSource,
        rounding: Rounding,
        quantum: PosQ,
    },
    PerContract {
        rate: RateSource,
        rounding: Rounding,
        quantum: PosQ,
    },
    MinTicketPerContract {
        rate: RateSource,
        min_fee: Q,
        rounding: Rounding,
        quantum: PosQ,
    },
    MinTicketNotional {
        rate: RateSource,
        min_fee: Q,
        rounding: Rounding,
        quantum: PosQ,
    },
    FlatTicket {
        fee: Q,
    },
}

/// Declarative order-level fee aggregation/rounding fold across fills of one order.
#[derive(Clone, PartialEq, Eq)]
pub enum OrderFeeFoldSpec {
    /// Each fill is charged and rounded independently.
    PerFill,
    /// Order total is capped at `rounding(quantum, sum raw_i)` (e.g. Polymarket US).
    /// `empirical_buy_per_price_level` explicitly flags empirical per-price-level buy accumulation
    /// separately from the published order-cap rule.
    CumulativeCap {
        rounding: Rounding,
        quantum: PosQ,
        empirical_buy_per_price_level: bool,
    },
    /// Per-order rounding-fee accumulator aligned to the active `BalancePrecision` (e.g. Kalshi).
    FeeAccumulator,
}

/// Whether a rebate credits immediately on fill or settles later in arrears.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RebateTiming {
    /// Paid in arrears (e.g. daily): custody reserves gross cash at execution while economic
    /// valuation nets the rebate.
    InArrearsDaily,
    /// Credited directly at execution.
    AtFill,
}

/// Declarative rebate program with explicit rate, rounding, quantum, and timing.
#[derive(Clone, PartialEq, Eq)]
pub struct RebateSpec {
    pub rate: Q,
    pub rounding: Rounding,
    pub quantum: PosQ,
    pub timing: RebateTiming,
}

/// Declarative contract-class mechanics (binary vs. linear, settlement scale, short liability,
/// and direct-sell admissibility).
#[derive(Clone, PartialEq, Eq)]
pub struct ContractSpecRule {
    pub is_binary: bool,
    pub full_payout: Option<Q>,
    pub contract_size: Option<Q>,
    pub short_unbounded: bool,
    pub admits_sell: bool,
}

/// Wire transport protocol used to dispatch orders on an origin.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OrderTransport {
    /// Signed HTTP/1.1 over TLS (REST venues).
    Http1Tls,
    /// Persistent length-prefixed TCP protobuf session (IBKR TWS API v228).
    TwsProto,
}

/// One allowlisted venue order endpoint or protocol operation template (e.g. `POST /v1/orders`,
/// `DELETE /trade-api/v2/portfolio/events/orders/{id}`, or `TWS PlaceOrder` / `CancelOrder/{id}`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OrderEndpointRule {
    pub method: String,
    pub path: String,
    pub is_cancel: bool,
    pub allowed_query_keys: Vec<String>,
}

/// Declarative per-venue order transport, host, ack-recording channel, idempotency body keys, and
/// allowlisted submit/cancel endpoints.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OrderEndpointConfig {
    pub transport: OrderTransport,
    pub default_host: String,
    pub ack_channel: Option<String>,
    pub idempotency_body_keys: Vec<String>,
    pub endpoints: Vec<OrderEndpointRule>,
}

/// Declarative per-origin published rate-limit quota parameters loaded from venue documentation
/// into [`crate::View`] and adapted dynamically by live venue headers and limit endpoints.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RateQuotaSpec {
    pub permits_per_sec: u32,
    pub burst: u32,
    pub cancel_reserve: u32,
}

/// Source-attributed shared-liquidity mirror-book equivalence rule.
///
/// Strictly distinct from complementary payoff structure (`A + B = F` / `Conduct.convert`):
/// complementary claims MAY have independent orderbooks, so [`crate::View`] NEVER deduplicates
/// books from payoff complementarity alone. Deduplication activates ONLY when a venue's governing
/// rulebook explicitly establishes that two listing books expose the SAME underlying matching-engine
/// order capacity (e.g. ForecastEx Rule 401(d) Inverse Pricing: a bid on `*_NO` at `p` is the
/// exact same resting order as an offer on `*_YES` at `full_payout - p`).
#[derive(Clone, PartialEq, Eq)]
pub struct SharedBookMirrorRule {
    pub canonical_suffix: String,
    pub mirror_suffix: String,
    pub full_payout: Q,
}

/// Publisher-declared account history scope. A completed recorded unfiltered request/response
/// chain under this law can establish inception coverage bound to a keeper attestation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CashHistorySpec {
    /// The private snapshot that starts an ordered roster/history traversal.
    pub balance_stream: Option<String>,
    pub supports_genesis_from_api: bool,
    pub required_streams: Vec<String>,
    /// Exact unfiltered endpoint paths governed by the coverage assertion. Pagination controls
    /// may be appended; arbitrary account/type/market/time filters cannot establish inception.
    pub unfiltered_paths: BTreeMap<String, String>,
    pub position_inventory_stream: Option<String>,
}

/// Request priority tier declared on a feed endpoint (mapped directly onto `RateGovernor`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FeedPriority {
    LiveDiscovery,
    HistoryBackfill,
}

/// Which declared host on [`FeedManifestSpec`] a REST endpoint targets.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RestHostKind {
    Primary,
    Public,
}

/// Declarative pagination grammar for one REST endpoint (driven by the generic REST poller with
/// cycle-safe cursor tracking and zero arbitrary page cap).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PaginationSpec {
    Single,
    Cursor {
        cursor_param: String,
        cursor_field: String,
        limit: u32,
        /// Optional boolean EOF field (e.g. PMUS `"eof"`).
        eof_field: Option<String>,
        /// Optional boolean has-next guard (e.g. Coinbase `"has_next"`).
        has_next_field: Option<String>,
        /// If `true`, walk all pages once at startup (then page 1 incrementally); otherwise walk
        /// all pages every scheduled cycle.
        full_walk_once: bool,
        /// If `true`, stamp `FRAME_KIND_HISTORY_COMPLETE` on the final EOF page of the unbroken
        /// genesis walk.
        stamp_genesis: bool,
    },
    Offset {
        limit: usize,
        array_field: String,
        /// If `true`, walk all pages once at startup (then page 1 incrementally).
        full_walk_once: bool,
    },
    PageToken {
        token_param: String,
        token_field: String,
    },
    /// Traverse every wallet UUID extracted from `account_channel` using `path_template`
    /// (containing `{uuid}`) and nested cursor path (e.g. `["pagination", "next_starting_after"]`).
    PerAccountWallet {
        path_template: String,
        cursor_param: String,
        cursor_path: Vec<String>,
        limit: u32,
        stamp_genesis: bool,
    },
}

/// Declarative symbol-list extractor feeding discovered tradable symbols from REST responses
/// directly into sharded WebSocket workers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SymbolExtractSpec {
    /// Nested array of markets inside events: `events[].markets[].<field>` (e.g. Kalshi `ticker`,
    /// PMUS `slug`).
    NestedEventMarkets {
        events_field: String,
        markets_field: String,
        symbol_field: String,
    },
    /// Flat products array filtered by online/tradable status & optional quote currencies
    /// (e.g. Coinbase `SPOT` + `FUTURE`).
    OnlineProducts {
        array_field: String,
        symbol_field: String,
        status_field: String,
        online_value: String,
        disabled_field: Option<String>,
        allowed_quotes: Vec<String>,
    },
}

/// Declarative REST endpoint entry inside [`FeedManifestSpec`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RestEndpointSpec {
    pub channel: String,
    pub path: String,
    pub host_kind: RestHostKind,
    pub require_auth: bool,
    pub auth_only: bool,
    pub priority: FeedPriority,
    pub pagination: PaginationSpec,
    /// Run when `cycle % every_n_cycles == phase_offset` (`1` = every cycle).
    pub every_n_cycles: u32,
    pub phase_offset: u32,
    /// Additional non-200 HTTP statuses explicitly licensed by publisher schema (e.g. `[403]`).
    pub accept_statuses: Vec<u16>,
    pub extract_governing_urls: bool,
    pub extract_symbols: Option<SymbolExtractSpec>,
    /// Extract wallet UUIDs from `accounts[].uuid` into the poller's wallet set.
    pub extract_wallet_uuids: bool,
    /// JSON path to an integer carrying a live sustained read rate-limit override (e.g.
    /// `["read", "refill_rate"]`), divided by `live_rate_limit_divisor` to yield requests/sec.
    pub live_rate_limit_path: Option<Vec<String>>,
    pub live_rate_limit_divisor: u32,
    /// When `true`, skip re-recording byte-identical catalog/discovery pages onto permanent
    /// storage if the page's SHA-256 matches the last recorded page for that endpoint/key.
    pub dedup_unchanged: bool,
    /// Optional endpoint-specific dedicated rate-limit bucket published by the venue (e.g.
    /// Kalshi `GET /portfolio/balance` is metered in its own 1 req/s bucket separate from the
    /// general read bucket). When `Some`, requests acquire from a dedicated bucket instead of
    /// drawing down the shared origin read quota.
    pub dedicated_quota: Option<RateQuotaSpec>,
}

/// Authentication mechanism for a WebSocket stream.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WsAuthMode {
    None,
    OptionalHeader,
    RequiredHeader,
    PerMessageJwt,
    RequiredPerMessageJwt,
}

/// Protocol-level subscription wire grammar for a WebSocket stream (pure wire envelope syntax,
/// zero venue identities or channel strings in Rust).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WsSubscribeGrammar {
    /// JSON command/params envelope:
    /// `{"id": N, "cmd": "subscribe", "params": {"channels": [...], "<symbol_field>": [...]}}`
    /// with optional `update_subscription` deletion via tracked `sid`.
    JsonCmdParams {
        symbol_field: String,
        symbol_channels: Vec<String>,
        symbol_requires_auth: bool,
        delete_action: Option<String>,
        /// Additional declarative key -> string-array parameters merged into `params` on initial
        /// subscribe (e.g., `{"index_ids": ["all"]}` for CF Benchmarks or
        /// `{"underlying_tickers": ["all"]}` for Pyth feeds).
        extra_params: BTreeMap<String, Vec<String>>,
        /// When `true` and `shards > 1`, pass server-side sharding coordinates
        /// (`"shard_factor": shard_count, "shard_key": shard_idx`) in initial `params` so high-rate
        /// global streams partition natively on the venue server with zero duplication.
        server_shard: bool,
    },
    /// Nested subscribe envelope:
    /// `{"subscribe": {"requestId": "...", "<type_field>": ch, "<symbol_field>"?: [...]}}`.
    NestedSubscribeObject {
        type_field: String,
        symbol_field: String,
        symbol_channels: Vec<String>,
        empty_symbol_channels: Vec<String>,
    },
    /// Flat typed-channel envelope:
    /// `{"type": "subscribe", "channel": ch, "<symbol_field>"?: [...], "jwt"?: "..."}`.
    TypedChannelEnvelope {
        symbol_field: String,
        symbol_channels: Vec<String>,
    },
}

/// Declarative WebSocket stream entry inside [`FeedManifestSpec`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WsStreamSpec {
    pub channel: String,
    pub default_hosts: Vec<String>,
    pub server_override_key: Option<String>,
    pub path: String,
    /// Optional RFC 6455 `Sec-WebSocket-Protocol` subprotocol to negotiate on handshake (e.g.
    /// `"kalshi.predictions.sbe.v1"` for zero-JSON SBE binary frames). Verified strictly on HTTP
    /// 101 response echo.
    pub subprotocol: Option<String>,
    pub auth_mode: WsAuthMode,
    pub shards: usize,
    pub chunk_size: usize,
    /// Optional per-connection symbol capacity ceiling published/enforced by the venue. When set,
    /// the generic WS connection pool dynamically scales connections to
    /// `max(shards, ceil(symbols / max_symbols_per_connection))` with zero fixed universe cap.
    pub max_symbols_per_connection: Option<usize>,
    /// Optional per-connection cumulative subscribe-message limit enforced by the venue (e.g.
    /// PMUS enforces 10 subscribe messages per WS connection). When incremental symbol discovery
    /// would exceed this budget due to prior partial chunks, the worker cleanly reconnects to
    /// consolidate into full `chunk_size` messages without ever triggering a venue error frame.
    pub max_subs_per_connection: Option<usize>,
    pub grammar: WsSubscribeGrammar,
    pub global_channels: Vec<String>,
    pub authed_channels: Vec<String>,
    pub uses_discovered_symbols: bool,
    /// When `true`, wait for REST discovery to populate at least one symbol for this shard before
    /// dialing the WebSocket connection (prevents idle disconnects on symbol-only endpoints).
    pub wait_for_symbols: bool,
}

/// Declarative contract-discovery and market-data query seed for a request-scoped brokerage
/// session (e.g. TWS protobuf). Zero hardcoded symbols or exchanges live in Rust!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContractDiscoveryQuery {
    pub symbol: String,
    pub sec_type: String,
    pub exchange: String,
    pub currency: String,
    pub right: Option<String>,
    /// If `true`, on discovering an index/underlying contract, also expand option chain params
    /// and option contract details.
    pub expand_options: bool,
    /// Optional local_symbol suffix filter for L2 depth / `whatIf` preview (e.g. `"_YES"`).
    pub canonical_suffix_filter: Option<String>,
    pub subscribe_depth: bool,
    pub subscribe_top: bool,
    pub whatif_preview: bool,
    /// If `true`, assemble one read-only atomic 2-leg `BAG` spread `whatIfOrder` preview across
    /// two distinct strikes of the same expiry.
    pub whatif_bag_spread: bool,
}

/// Declarative session specification for a stateful request-scoped brokerage protocol (e.g. TWS).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BrokerageSessionSpec {
    pub channel: String,
    pub max_depth_subs: usize,
    pub max_top_subs: usize,
    pub market_data_type: u8,
    pub account_summary_tags: String,
    pub execution_lookback_days: i32,
    pub refresh_interval_secs: u64,
    pub discovery_queries: Vec<ContractDiscoveryQuery>,
}

/// Declarative protocol kind for an external public governing-document archive root (`B1` / `D1`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GoverningRootKind {
    /// Publisher report keyed by a calendar label. The range names labels
    /// to request, not the publication instant, timezone or settlement date.
    DailyDocuments { url_template: String, first_unix_day: u64 },
    /// Public HTTPS collection with publisher-provided JSON pointers (RFC 6901).
    /// Absence of a continuation field in the declaration means a single document index.
    JsonIndex {
        index_url: String,
        entries: String,
        link: String,
        continuation: Option<String>,
        document_prefix: String,
    },
    /// AWS S3 public `ListObjectsV2` XML bucket root (`https://<bucket_host>/?list-type=2...`),
    /// paginating `IsTruncated`/`NextContinuationToken` to EOF and enqueueing matching objects
    /// with RFC 3986 path encoding.
    S3ListV2 {
        bucket_host: String,
        prefix: String,
        allowed_suffixes: Vec<String>,
    },
    /// Polite, rate-governed HTML index crawl separating horizontal same-path pagination (depth 0
    /// to EOF) from vertical child link depth (`max_depth`), persisting each fetched index/detail
    /// page via `BlobStore` + `http/governing` (with HTTP conditional GET `304` + ordered revision
    /// lineage on content change) and enqueueing every attachment link matching
    /// `attachment_path_prefixes` (regardless of file extension/media type) or reached at
    /// `max_depth` with referring-page provenance. Fails closed on HTTP `403`/`429`.
    HtmlIndex {
        index_url: String,
        allowed_hosts: Vec<String>,
        allowed_path_prefixes: Vec<String>,
        attachment_path_prefixes: Vec<String>,
        max_depth: u8,
    },
}

/// Declarative governing-document archive root specification inside [`FeedManifestSpec`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GoverningRootSpec {
    pub name: String,
    pub kind: GoverningRootKind,
    /// Recheck interval in poll cycles (`poll_interval_secs * every_n_cycles`; minimum 1).
    pub every_n_cycles: u64,
    /// Polite minimum pause in milliseconds between sequential page/index HTTP requests.
    pub min_interval_ms: u64,
}

/// Complete declarative venue feed & discovery manifest loaded from `rows/sources/<origin>.json`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FeedManifestSpec {
    /// Shared across all unauthenticated control messages, separately from connection upgrades.
    pub unauthenticated_ws_messages_per_sec: Option<u32>,
    pub rest_host: Option<String>,
    pub public_rest_host: Option<String>,
    pub poll_interval_secs: u64,
    pub rest_endpoints: Vec<RestEndpointSpec>,
    pub ws_streams: Vec<WsStreamSpec>,
    pub brokerage_session: Option<BrokerageSessionSpec>,
    pub governing_roots: Vec<GoverningRootSpec>,
}

/// Either an authenticated remote host mapping, or the exact issuer entity
/// code on the retained statement for a currently managed account.
/// No account spelling, balance size or local port identifies a domain.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapitalEnvironmentSpec {
    pub statement_entity: Option<String>,
    pub hosts: BTreeMap<String, String>,
    pub domain: String,
}

/// Orthogonal MECE rule carried by one [`VenueTermRecord`].
#[derive(Clone, PartialEq, Eq)]
pub enum VenueTermRule {
    PostingFormula(PostingFormulaSpec),
    FeeFormula(FeeFormulaSpec),
    OrderFeeFold(OrderFeeFoldSpec),
    Rebate(RebateSpec),
    BalancePrecision { asset: String, quantum: PosQ },
    LeastFill { quantum: PosQ },
    PriceTick { quantum: PosQ },
    ContractSpec(ContractSpecRule),
    OrderEndpoints(OrderEndpointConfig),
    RateQuota(RateQuotaSpec),
    SharedBookMirror(SharedBookMirrorRule),
    CashHistoryStreams(CashHistorySpec),
    FeedManifest(FeedManifestSpec),
    CapitalEnvironment(CapitalEnvironmentSpec),
}

/// A published posting law evaluated on named, independently recorded occurrence values.
/// The declaration's normal provenance, time window and listing scope govern applicability.
#[derive(Clone, PartialEq, Eq)]
pub struct PostingFormulaSpec {
    pub posting_kind: String,
    pub inputs: Vec<String>,
    pub expression: ScalarExpr<usize>,
}

/// One source-attributed, effective-dated venue term record folded into [`crate::View`].
#[derive(Clone, PartialEq, Eq)]
pub struct VenueTermRecord {
    pub id: String,
    pub origin: String,
    pub effective_from: Option<UtcInstant>,
    pub effective_until: Option<UtcInstant>,
    pub provenance: Vec<TermCitation>,
    pub why: String,
    pub scope: TermScope,
    pub rule: VenueTermRule,
}

/// Result of checking a `(method, target)` against a venue's active `OrderEndpoints` terms in `View`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EndpointDecision {
    AllowedSubmit,
    AllowedCancel,
    Denied,
}

/// Fully resolved, venue-agnostic economic and execution terms for one `(origin, account, listing)`
/// evaluated at a specific `UtcInstant`, combining live payload parameters with active document terms
/// from [`crate::View`].
#[derive(Clone, PartialEq, Eq)]
pub struct ResolvedVenueTerms {
    pub origin: String,
    pub is_binary: bool,
    pub short_unbounded: bool,
    pub admits_sell: bool,
    pub full_payout: Q,
    pub contract_size: Q,
    pub least_fill: PosQ,
    pub price_tick: PosQ,
    pub balance_grid: PosQ,
    pub taker_fee: FeeSchedule,
    pub maker_fee: Option<FeeSchedule>,
    pub order_fold: OrderFeeFoldSpec,
    pub taker_rebate: Option<RebateSpec>,
    pub flat_ticket_fee: Q,
    pub taker_rate: Q,
    pub maker_rate: Option<Q>,
    pub taker_trade_rounding: Option<(Rounding, PosQ)>,
    pub maker_trade_rounding: Option<(Rounding, PosQ)>,
    pub term_ids_used: Vec<String>,
}

/// Convert a nanosecond Unix UTC timestamp (`u64`) into an exact `UtcInstant`.
pub fn utc_from_wall_ns(wall_ns: u64) -> UtcInstant {
    let ticks = match PosMag::from_u64(wall_ns) {
        Some(pm) => Int::Of {
            sign: Sign::Pos,
            mag: pm,
        },
        None => Int::Zero,
    };
    UtcInstant::on(
        Clock::of(Scoped::of(b"clock", b"host_utc")),
        ticks,
        Precision::of(PosMag::one()),
    )
}

/// Exact half-open `[effective_from, effective_until)` activity check at `at`.
pub fn is_term_active_at(record: &VenueTermRecord, at: &UtcInstant) -> bool {
    let after_start = match &record.effective_from {
        None => true,
        Some(from) => !matches!(at.ticks_ns().compare(from.ticks_ns()), Cmp::Less),
    };
    let before_end = match &record.effective_until {
        None => true,
        Some(until) => matches!(at.ticks_ns().compare(until.ticks_ns()), Cmp::Less),
    };
    after_start && before_end
}

/// Check whether `scope` matches `(role, ctx)`, returning specificity (`when.len()`) on match.
pub fn scope_specificity(
    scope: &TermScope,
    role: Option<TermRole>,
    ctx: &BTreeMap<String, String>,
) -> Option<usize> {
    if scope.role != role {
        return None;
    }
    for cond in &scope.when {
        let actual = ctx.get(&cond.term)?;
        if !cond.values.iter().any(|v| v == actual) {
            return None;
        }
    }
    Some(scope.when.len())
}

/// Build the exact matching context from a resolved listing's symbolic `Quantity` parameters plus
/// explicit caller/order tags and `listing_code`.
pub fn build_term_context(
    listing_code: &str,
    listing: Option<&Listing>,
    extra_tags: &[(String, String)],
) -> BTreeMap<String, String> {
    let mut ctx = BTreeMap::new();
    ctx.insert("listing_code".to_owned(), listing_code.to_owned());
    if let Some(l) = listing {
        for p in &l.params {
            if let ParamValue::Quantity { quantity } = &p.value {
                let k = String::from_utf8_lossy(p.quantity.id().code()).into_owned();
                let v = String::from_utf8_lossy(quantity.id().code()).into_owned();
                ctx.insert(k, v);
            }
        }
    }
    for (k, v) in extra_tags {
        ctx.insert(k.clone(), v.clone());
    }
    ctx
}

/// Maximum order-level rounding slack for a cumulative-cap fold (`quantum / 2` for half-rounding,
/// `quantum` for ceiling, `0` for floor).
pub fn cumulative_rounding_slack(rounding: Rounding, quantum: &PosQ) -> Q {
    match rounding {
        Rounding::HalfEven | Rounding::HalfUp => {
            let two = PosQ::whole(PosMag::from_u64(2).expect("2 != 0"));
            quantum.to_q().over(Sign::Pos, &two)
        }
        Rounding::Up => quantum.to_q(),
        Rounding::Down => Q::zero(),
    }
}

fn valid_id_segment(seg: &str) -> bool {
    !seg.is_empty()
        && seg != "."
        && seg != ".."
        && seg
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_' || b == b'.')
}

fn target_has_forbidden_money_movement_segment(target: &str) -> bool {
    if target.is_empty()
        || target
            .bytes()
            .any(|b| matches!(b, b'\r' | b'\n' | b'?' | b'#' | b' ' | b'\t'))
    {
        return true;
    }
    if target.split('/').any(|s| s == "." || s == "..") {
        return true;
    }
    let lower = target.to_ascii_lowercase();
    for seg in lower.split(['/', '-', '_']) {
        if matches!(
            seg,
            "withdraw"
                | "withdrawal"
                | "withdrawals"
                | "transfer"
                | "transfers"
                | "deposit"
                | "deposits"
                | "payout"
                | "payouts"
                | "bank"
                | "ach"
                | "wire"
                | "wallet"
                | "wallets"
                | "send"
                | "crypto"
        ) {
            return true;
        }
    }
    false
}

fn valid_query_value(val: &str) -> bool {
    !val.is_empty()
        && val
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
}

/// Exact segment-by-segment match of a wire `target` path (and optional allowlisted query string)
/// against a declared [`OrderEndpointRule`]. Rejects any forbidden money-movement segment, path
/// traversal, control char, or undeclared query parameter.
pub fn endpoint_rule_matches(rule: &OrderEndpointRule, target: &str) -> bool {
    if target
        .bytes()
        .any(|b| matches!(b, b'\r' | b'\n' | b'#' | b' ' | b'\t'))
    {
        return false;
    }
    let (path, query_opt) = match target.split_once('?') {
        Some((p, q)) => (p, Some(q)),
        None => (target, None),
    };
    if !endpoint_path_matches(&rule.path, path) {
        return false;
    }
    if let Some(qs) = query_opt {
        if qs.is_empty() || rule.allowed_query_keys.is_empty() {
            return false;
        }
        for pair in qs.split('&') {
            let Some((k, v)) = pair.split_once('=') else {
                return false;
            };
            if !rule.allowed_query_keys.iter().any(|ak| ak == k) || !valid_query_value(v) {
                return false;
            }
        }
    }
    true
}

/// Exact segment-by-segment match of a wire `target` path against a declared `path_template`
/// (supporting `{id}` parameter segments validated as safe non-empty identifiers).
pub fn endpoint_path_matches(template: &str, target: &str) -> bool {
    if target_has_forbidden_money_movement_segment(target) {
        return false;
    }
    let t_segs: Vec<&str> = template.split('/').collect();
    let a_segs: Vec<&str> = target.split('/').collect();
    if t_segs.len() != a_segs.len() {
        return false;
    }
    for (ts, asg) in t_segs.iter().zip(a_segs.iter()) {
        let is_param = ts.as_bytes().first() == Some(&b'{')
            && ts.as_bytes().last() == Some(&b'}')
            && ts.len() >= 3;
        if is_param {
            if !valid_id_segment(asg) {
                return false;
            }
        } else if ts != asg {
            return false;
        }
    }
    true
}

/// Instantiated fee schedule alongside its resolved scalar rate, optional per-trade rounding, and
/// exact order-level rounding/ticket slack.
pub struct InstantiatedFee {
    pub schedule: FeeSchedule,
    pub rate: Q,
    pub trade_rounding: Option<(Rounding, PosQ)>,
    pub order_slack: Q,
}

/// Construct a `FeeSchedule` and its resolved scalar rate + optional trade rounding from a
/// [`FeeFormulaSpec`], [`OrderFeeFoldSpec`], `balance_grid`, and optional active [`RebateSpec`].
#[allow(clippy::too_many_arguments)]
pub fn instantiate_fee_schedule(
    formula: &FeeFormulaSpec,
    fold: &OrderFeeFoldSpec,
    balance_grid: &PosQ,
    rebate: Option<&RebateSpec>,
    resolve_rate: &dyn Fn(&RateSource) -> Result<Q, &'static str>,
) -> Result<InstantiatedFee, &'static str> {
    let rebate_rate = match rebate {
        Some(r) => r.rate.clone(),
        None => Q::zero(),
    };
    match formula {
        FeeFormulaSpec::Zero => Ok(InstantiatedFee {
            schedule: FeeSchedule::Zero,
            rate: Q::zero(),
            trade_rounding: None,
            order_slack: Q::zero(),
        }),
        FeeFormulaSpec::Quadratic {
            rate,
            trade_rounding,
        } => {
            let resolved = resolve_rate(rate)?;
            if resolved.is_negative() {
                return Err("invalid_venue_fee_rate");
            }
            if resolved.is_zero() {
                return Ok(InstantiatedFee {
                    schedule: FeeSchedule::Zero,
                    rate: Q::zero(),
                    trade_rounding: trade_rounding.clone(),
                    order_slack: Q::zero(),
                });
            }
            match fold {
                OrderFeeFoldSpec::CumulativeCap {
                    rounding, quantum, ..
                } => {
                    let slack = cumulative_rounding_slack(*rounding, quantum);
                    Ok(InstantiatedFee {
                        schedule: FeeSchedule::QuadraticCumulative {
                            rate: resolved.clone(),
                            rounding: *rounding,
                            quantum: quantum.clone(),
                            rebate_rate,
                        },
                        rate: resolved,
                        trade_rounding: Some((*rounding, quantum.clone())),
                        order_slack: slack,
                    })
                }
                OrderFeeFoldSpec::FeeAccumulator => {
                    let Some((_, trade_q)) = trade_rounding else {
                        return Err("missing_venue_trade_quantum");
                    };
                    let slack = balance_grid.to_q().add(&trade_q.to_q());
                    Ok(InstantiatedFee {
                        schedule: FeeSchedule::QuadraticAccumulator {
                            rate: resolved.clone(),
                            trade_quantum: trade_q.clone(),
                            balance_precision: balance_grid.clone(),
                        },
                        rate: resolved,
                        trade_rounding: trade_rounding.clone(),
                        order_slack: slack,
                    })
                }
                OrderFeeFoldSpec::PerFill => {
                    let (r, q) = match trade_rounding {
                        Some((r, q)) => (*r, q.clone()),
                        None => (Rounding::Up, balance_grid.clone()),
                    };
                    Ok(InstantiatedFee {
                        schedule: FeeSchedule::Quadratic {
                            rate: resolved.clone(),
                            rounding: r,
                            quantum: q.clone(),
                        },
                        rate: resolved,
                        trade_rounding: Some((r, q)),
                        order_slack: Q::zero(),
                    })
                }
            }
        }
        FeeFormulaSpec::Notional {
            rate,
            rounding,
            quantum,
        } => {
            let resolved = resolve_rate(rate)?;
            if resolved.is_negative() {
                return Err("invalid_venue_fee_rate");
            }
            Ok(InstantiatedFee {
                schedule: FeeSchedule::Notional {
                    rate: resolved.clone(),
                    rounding: *rounding,
                    quantum: quantum.clone(),
                },
                rate: resolved,
                trade_rounding: Some((*rounding, quantum.clone())),
                order_slack: Q::zero(),
            })
        }
        FeeFormulaSpec::PerContract {
            rate,
            rounding,
            quantum,
        } => {
            let resolved = resolve_rate(rate)?;
            if resolved.is_negative() {
                return Err("invalid_venue_fee_rate");
            }
            Ok(InstantiatedFee {
                schedule: FeeSchedule::PerContract {
                    rate: resolved.clone(),
                    rounding: *rounding,
                    quantum: quantum.clone(),
                },
                rate: resolved,
                trade_rounding: Some((*rounding, quantum.clone())),
                order_slack: Q::zero(),
            })
        }
        FeeFormulaSpec::MinTicketPerContract {
            rate,
            min_fee,
            rounding,
            quantum,
        } => {
            let resolved = resolve_rate(rate)?;
            if resolved.is_negative() || min_fee.is_negative() {
                return Err("invalid_venue_fee_rate");
            }
            Ok(InstantiatedFee {
                schedule: FeeSchedule::MinTicketPerContract {
                    rate: resolved.clone(),
                    min_fee: min_fee.clone(),
                    rounding: *rounding,
                    quantum: quantum.clone(),
                },
                rate: resolved,
                trade_rounding: Some((*rounding, quantum.clone())),
                order_slack: min_fee.clone(),
            })
        }
        FeeFormulaSpec::MinTicketNotional {
            rate,
            min_fee,
            rounding,
            quantum,
        } => {
            let resolved = resolve_rate(rate)?;
            if resolved.is_negative() || min_fee.is_negative() {
                return Err("invalid_venue_fee_rate");
            }
            Ok(InstantiatedFee {
                schedule: FeeSchedule::MinTicketNotional {
                    rate: resolved.clone(),
                    min_fee: min_fee.clone(),
                    rounding: *rounding,
                    quantum: quantum.clone(),
                },
                rate: resolved,
                trade_rounding: Some((*rounding, quantum.clone())),
                order_slack: min_fee.clone(),
            })
        }
        FeeFormulaSpec::FlatTicket { fee } => {
            if fee.is_negative() {
                return Err("invalid_venue_fee_rate");
            }
            Ok(InstantiatedFee {
                schedule: FeeSchedule::FlatTicket { fee: fee.clone() },
                rate: fee.clone(),
                trade_rounding: None,
                order_slack: fee.clone(),
            })
        }
    }
}

/// Convert `Mag` to `u64` when small (utility for timestamp construction).
pub fn utc_instant_from_ns_i64(ns: i64) -> UtcInstant {
    let ticks = if ns == 0 {
        Int::Zero
    } else if ns > 0 {
        let m = u64::try_from(ns).expect("positive i64 fits u64");
        Int::Of {
            sign: Sign::Pos,
            mag: PosMag::from_u64(m).expect("non-zero"),
        }
    } else {
        let abs_u = ns.unsigned_abs();
        Int::Of {
            sign: Sign::Neg,
            mag: PosMag::from_u64(abs_u).expect("non-zero"),
        }
    };
    let _ = Mag::zero();
    UtcInstant::on(
        Clock::of(Scoped::of(b"clock", b"utc")),
        ticks,
        Precision::of(PosMag::one()),
    )
}
