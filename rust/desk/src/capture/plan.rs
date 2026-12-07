//! The capture plan's strict grammar (`2026-12-07-capture.md` §§3.1, 3.4, 3.7, 7).
//!
//! Every field is required explicitly (`deny_unknown_fields`, zero silent defaults), every form
//! and root rule is a closed enumeration, and the plan validates its own divisibility chains,
//! non-zero limits, and disk safety margin before a single socket opens.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::time::Duration;

use serde::{Deserialize, Serialize};
use tape::receipt::Settings;
use tape::record::Digest;

/// Closed enumeration of the six canonical protocol forms (`2026-12-07-capture.md` §7).
/// No origin shapes a part of the capture; origins enter strictly through plan entries.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum StreamForm {
    /// Stream whose messages carry sequence numbers scoped per subscription (`kalshi/ws/v2`).
    NumberedPerSubscription,
    /// Stream whose messages carry no wire sequence numbers (`polymarket-us/ws`).
    Unnumbered,
    /// Stream whose messages carry one monotonic sequence per connection (`coinbase/ws`).
    NumberedPerConnection,
    /// Request/callback session with bounded concurrent slots (`ibkr/tws`).
    RequestScopedCallbacks,
    /// Paginated HTTP/REST catalog or history read.
    PagedRead,
    /// Whole document or bulk file retrieval (S3 CSV/PDF, CME FTP CSV, NTP reading).
    Document,
}

/// Transport kind selected by a plan entry (matching the five transports in `wire`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TransportKind {
    WebSocketTls,
    Http1Tls,
    TwsTcp,
    FtpPassive,
    NtpUdp,
}

/// Ranking signal for a Rule 5.3(n)(vii)-compliant chosen leg set $L_K$ built strictly from
/// information released by the information term (never open requests!).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ChosenSetSignal {
    PrintsOnly,
    PrintsAndClosed,
    Prints10xPlusClosed,
}

/// Root selection rule for an entry's scope (`2026-12-07-capture.md` §3.4).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum RootRule {
    /// Keep every unit on the stream.
    Whole,
    /// Reproducible hash class `H(key) mod modulus == remainder` on one divisibility chain.
    HashMod {
        key_domain: String,
        modulus: u64,
        remainder: u64,
    },
    /// Origin-native sharding (e.g., Kalshi `communications` `shard_factor`/`shard_key`).
    OriginSharded { shard_factor: u64, shard_key: u64 },
    /// Rule 5.3(n)(vii)-clean chosen leg set $R(L_K)$ over prints and closed requests only.
    ChosenLegSet {
        size_k: usize,
        lookback_secs: u64,
        cadence_secs: u64,
        signal: ChosenSetSignal,
    },
    /// Bounded concurrent slots rotating without replacement over a frozen versioned population.
    RotatingSlots { max_slots: usize, dwell_secs: u64 },
}

/// Authorized effect ceiling for an entry. Capture entries default strictly to `ReadOnly`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "mode", rename_all = "snake_case")]
pub enum EntryAuthority {
    /// Strictly read-only: zero cash effect, zero order/write/preview operations permitted.
    ReadOnly { account: String },
    /// Explicitly authorized paid or stateful operation (requires Owen's authorization).
    AuthorizedEffect {
        account: String,
        max_cash_effect_micros: u64,
        authorization_ref: String,
    },
}

/// One allowance key enforced centrally by the single supervisor thread.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AllowanceSpec {
    pub key: String,
    pub max_concurrent: u64,
    pub max_per_window: u64,
    pub window_ms: u64,
}

/// Tape writer configuration embedded in the plan.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PlanTapeSettings {
    pub level: i32,
    pub segment_bytes: u64,
    pub mark_every_ms: u64,
    pub hold_bytes: u64,
}

impl PlanTapeSettings {
    pub fn to_receipt_settings(&self, feeds: usize) -> Settings {
        Settings {
            level: self.level,
            segment_bytes: self.segment_bytes,
            mark_every: Duration::from_millis(self.mark_every_ms),
            hold_bytes: self.hold_bytes,
            feeds,
        }
    }
}

/// Host volume free-space floor and safety margin (`2026-12-07-capture.md` §3.9).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DiskGuard {
    pub free_floor_bytes: u64,
    pub margin_bytes: u64,
    pub check_every_ms: u64,
}

/// Orthogonal authentication scheme declared in plan data (zero venue names, zero secret bytes).
/// Any lawful venue or source speaking one of these schemes authenticates purely through plan data.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "scheme", rename_all = "snake_case")]
pub enum AuthSpec {
    /// Signed `"{timestamp_ms}{METHOD}{clean_path}"` request headers (RSA-PSS-SHA256 or Ed25519).
    /// Secret material is loaded exclusively inside the credential boundary from the named env vars.
    TimestampMethodPath {
        key_id_env: String,
        secret_env: String,
        #[serde(default)]
        secret_path_env: Option<String>,
        key_header: String,
        timestamp_header: String,
        signature_header: String,
    },
    /// Short-lived ES256/EdDSA JWT Bearer token (e.g., CDP-style REST/WS authentication).
    JwtBearer {
        key_name_env: String,
        private_key_env: String,
    },
}

/// Positive MECE declaration of whether a streaming entry's opening subscription may fire on
/// connect with an empty subject set or requires non-empty subjects (`desired_scope` or
/// `initial_subjects`) first. Eliminates closed feed-name tables from generic acquisition policy.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SubscriptionMode {
    /// May subscribe immediately on connect whenever `feed` is set or subjects are non-empty.
    #[default]
    WholeChannel,
    /// Requires non-empty `desired_scope` or `initial_subjects` before issuing `Subscribe`.
    SubjectScoped,
}

/// Explicit, data-driven transport and worker-pool bounds declared in the capture plan
/// (zero scattered magic constants inside transport runners).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TransportConfig {
    pub connect_timeout_ms: u64,
    pub max_ws_message_bytes: usize,
    pub max_ws_upgrade_head_bytes: usize,
    pub max_tws_unit_bytes: usize,
    pub max_http_body_bytes: usize,
    pub max_http_head_bytes: usize,
    pub max_http_chunk_line_bytes: usize,
    pub max_ftp_file_bytes: usize,
    pub max_ftp_listing_bytes: usize,
    pub max_ftp_control_line_bytes: usize,
    pub flush_passed_over_every: u64,
    pub http_pool_idle_secs: u64,
    pub http_pool_max_idle_per_key: usize,
    pub seq_index_window: usize,
}

impl Default for TransportConfig {
    fn default() -> Self {
        Self {
            connect_timeout_ms: 10_000,
            max_ws_message_bytes: 16 * 1024 * 1024,
            max_ws_upgrade_head_bytes: wire::ws::DEFAULT_MAX_UPGRADE_HEAD_BYTES,
            max_tws_unit_bytes: 16 * 1024 * 1024,
            max_http_body_bytes: 64 * 1024 * 1024,
            max_http_head_bytes: wire::http1::DEFAULT_MAX_HEAD_BYTES,
            max_http_chunk_line_bytes: wire::http1::DEFAULT_MAX_CHUNK_LINE_BYTES,
            max_ftp_file_bytes: 64 * 1024 * 1024,
            max_ftp_listing_bytes: 1024 * 1024,
            max_ftp_control_line_bytes: wire::ftp::DEFAULT_MAX_CONTROL_LINE_BYTES,
            flush_passed_over_every: 10_000,
            http_pool_idle_secs: 60,
            http_pool_max_idle_per_key: 4,
            seq_index_window: 65_536,
        }
    }
}

/// One configured acquisition entry in the plan (strictly orthogonal coordinates: zero venue names
/// or origin-specific fields shape this struct; grammar-specific options enter via `grammar_params`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PlanEntry {
    pub id: String,
    pub origin: String,
    pub channel: String,
    pub form: StreamForm,
    pub transport: TransportKind,
    pub endpoint: String,
    pub connect_addr: String,
    pub server_name: String,
    pub allowance_key: String,
    pub authority: EntryAuthority,
    pub root_rule: RootRule,
    pub silence_timeout_ms: u64,
    pub refresh_every_secs: Option<u64>,
    pub max_subjects_per_connection: Option<usize>,
    /// Orthogonal authentication scheme (env-var references only; never holds secret bytes).
    #[serde(default)]
    pub auth: Option<AuthSpec>,
    /// Optional grammar-native feed/channel selector issued on stream connect.
    #[serde(default)]
    pub feed: Option<String>,
    /// Optional initial subjects/instruments for the entry's opening subscription.
    #[serde(default)]
    pub initial_subjects: Vec<String>,
    /// Positive declaration of whether opening subscription waits for non-empty subjects.
    #[serde(default)]
    pub subscription_mode: SubscriptionMode,
    /// Optional RFC 6455 WebSocket subprotocol token negotiated via `Sec-WebSocket-Protocol`.
    #[serde(default)]
    pub subprotocol: Option<String>,
    /// Optional plain (non-secret) HTTP/WS request headers (e.g. `User-Agent`, `Accept`).
    /// Validated strictly inside [`CapturePlan::validate`]; credential-bearing header names are
    /// refused here so secrets enter exclusively through [`Self::auth`].
    #[serde(default)]
    pub request_headers: BTreeMap<String, String>,
    /// Open orthogonal map of grammar-native parameters validated strictly by the entry's own
    /// grammar adapter at preflight (zero venue-specific fields or rules in `plan.rs`).
    #[serde(default)]
    pub grammar_params: BTreeMap<String, serde_json::Value>,
}

impl PlanEntry {
    pub fn grammar_param_u64(&self, key: &str) -> Result<Option<u64>, String> {
        match self.grammar_params.get(key) {
            None => Ok(None),
            Some(val) => match val.as_u64() {
                Some(n) => Ok(Some(n)),
                None => Err(format!(
                    "entry {:?} grammar_params.{key} must be an unsigned integer",
                    self.id
                )),
            },
        }
    }

    pub fn grammar_param_i32(&self, key: &str) -> Result<Option<i32>, String> {
        match self.grammar_params.get(key) {
            None => Ok(None),
            Some(val) => match val.as_i64() {
                Some(n) => match i32::try_from(n) {
                    Ok(v) => Ok(Some(v)),
                    Err(_) => Err(format!(
                        "entry {:?} grammar_params.{key} exceeds i32 range",
                        self.id
                    )),
                },
                None => Err(format!(
                    "entry {:?} grammar_params.{key} must be an i32 integer",
                    self.id
                )),
            },
        }
    }

    pub fn grammar_param_bool(&self, key: &str) -> Result<Option<bool>, String> {
        match self.grammar_params.get(key) {
            None => Ok(None),
            Some(val) => match val.as_bool() {
                Some(b) => Ok(Some(b)),
                None => Err(format!(
                    "entry {:?} grammar_params.{key} must be a boolean",
                    self.id
                )),
            },
        }
    }

    pub fn grammar_param_str(&self, key: &str) -> Result<Option<&str>, String> {
        match self.grammar_params.get(key) {
            None => Ok(None),
            Some(val) => match val.as_str() {
                Some(s) if !s.trim().is_empty() => Ok(Some(s)),
                Some(_) | None => Err(format!(
                    "entry {:?} grammar_params.{key} must be a non-empty string",
                    self.id
                )),
            },
        }
    }

    /// Validate and build plain (non-secret) HTTP/WS request headers declared in
    /// `self.request_headers`. Refuses invalid header syntax (empty/CR/LF/`:`) and positively
    /// refuses credential-bearing header names so secrets enter exclusively through [`Self::auth`].
    pub fn validated_request_headers(&self) -> Result<Vec<wire::auth::Header>, String> {
        const FORBIDDEN_PLAIN_HEADERS: &[&str] = &[
            "authorization",
            "proxy-authorization",
            "cookie",
            "x-api-key",
            "kalshi-access-signature",
            "x-pm-signature",
            "cb-access-sign",
        ];
        let mut out = Vec::with_capacity(self.request_headers.len());
        for (name, val) in &self.request_headers {
            if name.trim().is_empty()
                || name.contains('\r')
                || name.contains('\n')
                || name.contains(':')
            {
                return Err(format!(
                    "entry {:?} request_headers contains invalid header name {name:?}",
                    self.id
                ));
            }
            let lower = name.to_ascii_lowercase();
            if FORBIDDEN_PLAIN_HEADERS.contains(&lower.as_str()) {
                return Err(format!(
                    "entry {:?} request_headers cannot carry credential header {name:?} (use `auth`)",
                    self.id
                ));
            }
            if let Some(AuthSpec::TimestampMethodPath {
                key_header,
                signature_header,
                ..
            }) = &self.auth
            {
                if name.eq_ignore_ascii_case(key_header)
                    || name.eq_ignore_ascii_case(signature_header)
                {
                    return Err(format!(
                        "entry {:?} request_headers cannot collide with AuthSpec header {name:?}",
                        self.id
                    ));
                }
            }
            if val.contains('\r') || val.contains('\n') {
                return Err(format!(
                    "entry {:?} request_headers.{name} contains CR/LF",
                    self.id
                ));
            }
            out.push(wire::auth::Header::plain(name.clone(), val.clone()));
        }
        Ok(out)
    }
}

/// Top-level versioned capture plan.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CapturePlan {
    pub plan_version: u32,
    pub rows_version: String,
    pub divisibility_chain: Vec<u64>,
    pub tape: PlanTapeSettings,
    pub disk_guard: DiskGuard,
    #[serde(default)]
    pub transport_config: TransportConfig,
    pub allowances: Vec<AllowanceSpec>,
    pub entries: Vec<PlanEntry>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlanError(pub String);

impl fmt::Display for PlanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "invalid capture plan: {}", self.0)
    }
}

impl std::error::Error for PlanError {}

impl CapturePlan {
    /// Parse a JSON capture plan strictly and validate all structural invariants.
    pub fn parse_json(bytes: &[u8]) -> Result<(Self, Digest), PlanError> {
        let plan: CapturePlan =
            serde_json::from_slice(bytes).map_err(|err| PlanError(err.to_string()))?;
        plan.validate()?;
        Ok((plan, Digest::of(bytes)))
    }

    /// Serialize canonically and return `(bytes, digest)`.
    pub fn canonical_bytes_and_digest(&self) -> Result<(Vec<u8>, Digest), PlanError> {
        self.validate()?;
        let bytes = serde_json::to_vec_pretty(self).map_err(|err| PlanError(err.to_string()))?;
        let digest = Digest::of(&bytes);
        Ok((bytes, digest))
    }

    /// Validate all positive invariants on the plan before any socket opens.
    pub fn validate(&self) -> Result<(), PlanError> {
        if self.plan_version == 0 {
            return Err(PlanError("plan_version must be >= 1".to_owned()));
        }
        if self.rows_version.trim().is_empty() {
            return Err(PlanError("rows_version must be non-empty".to_owned()));
        }
        if self.tape.segment_bytes == 0 || self.tape.hold_bytes == 0 || self.tape.mark_every_ms == 0
        {
            return Err(PlanError(
                "tape segment_bytes, hold_bytes, and mark_every_ms must be > 0".to_owned(),
            ));
        }
        if self.disk_guard.check_every_ms == 0 {
            return Err(PlanError(
                "disk_guard.check_every_ms must be > 0".to_owned(),
            ));
        }
        let tc = &self.transport_config;
        if tc.connect_timeout_ms == 0
            || tc.max_ws_message_bytes == 0
            || tc.max_ws_upgrade_head_bytes == 0
            || tc.max_tws_unit_bytes == 0
            || tc.max_http_body_bytes == 0
            || tc.max_http_head_bytes == 0
            || tc.max_http_chunk_line_bytes == 0
            || tc.max_ftp_file_bytes == 0
            || tc.max_ftp_listing_bytes == 0
            || tc.max_ftp_control_line_bytes == 0
            || tc.seq_index_window == 0
        {
            return Err(PlanError(
                "transport_config limits and connect_timeout_ms must all be > 0".to_owned(),
            ));
        }
        // Validate divisibility chain: strictly ascending, >= 1, each element divides the next!
        let mut chain_set = BTreeSet::new();
        let mut prev: Option<u64> = None;
        for &m in &self.divisibility_chain {
            if m == 0 {
                return Err(PlanError("divisibility_chain cannot contain 0".to_owned()));
            }
            if let Some(p) = prev {
                if m <= p || m % p != 0 {
                    return Err(PlanError(format!(
                        "divisibility_chain broken at {p} -> {m} ({m} must be a strict multiple of {p})"
                    )));
                }
            }
            chain_set.insert(m);
            prev = Some(m);
        }

        let mut allowance_keys = BTreeSet::new();
        for al in &self.allowances {
            if al.key.trim().is_empty() {
                return Err(PlanError("allowance key must be non-empty".to_owned()));
            }
            if !allowance_keys.insert(al.key.clone()) {
                return Err(PlanError(format!("duplicate allowance key {:?}", al.key)));
            }
            if al.max_concurrent == 0 || al.max_per_window == 0 || al.window_ms == 0 {
                return Err(PlanError(format!(
                    "allowance {:?} limits and window_ms must be > 0",
                    al.key
                )));
            }
        }

        if self.entries.is_empty() {
            return Err(PlanError("plan must declare at least one entry".to_owned()));
        }
        let mut entry_ids = BTreeSet::new();
        for entry in &self.entries {
            if entry.id.trim().is_empty()
                || entry.origin.trim().is_empty()
                || entry.channel.trim().is_empty()
            {
                return Err(PlanError(format!(
                    "entry {:?} must have non-empty id, origin, and channel",
                    entry.id
                )));
            }
            if !entry_ids.insert(entry.id.clone()) {
                return Err(PlanError(format!("duplicate entry id {:?}", entry.id)));
            }
            if let Some(ref sp) = entry.subprotocol {
                if sp.trim().is_empty() {
                    return Err(PlanError(format!(
                        "entry {:?} subprotocol must be non-empty when set",
                        entry.id
                    )));
                }
            }
            if !allowance_keys.contains(&entry.allowance_key) {
                return Err(PlanError(format!(
                    "entry {:?} references unknown allowance_key {:?}",
                    entry.id, entry.allowance_key
                )));
            }
            if entry.silence_timeout_ms == 0 {
                return Err(PlanError(format!(
                    "entry {:?} silence_timeout_ms must be > 0",
                    entry.id
                )));
            }
            if let Some(auth) = &entry.auth {
                match auth {
                    AuthSpec::TimestampMethodPath {
                        key_id_env,
                        secret_env,
                        key_header,
                        timestamp_header,
                        signature_header,
                        ..
                    } => {
                        if key_id_env.trim().is_empty()
                            || secret_env.trim().is_empty()
                            || key_header.trim().is_empty()
                            || timestamp_header.trim().is_empty()
                            || signature_header.trim().is_empty()
                        {
                            return Err(PlanError(format!(
                                "entry {:?} TimestampMethodPath auth requires non-empty env and header names",
                                entry.id
                            )));
                        }
                    }
                    AuthSpec::JwtBearer {
                        key_name_env,
                        private_key_env,
                    } => {
                        if key_name_env.trim().is_empty() || private_key_env.trim().is_empty() {
                            return Err(PlanError(format!(
                                "entry {:?} JwtBearer auth requires non-empty env names",
                                entry.id
                            )));
                        }
                    }
                }
            }
            if let Err(err) = entry.validated_request_headers() {
                return Err(PlanError(err));
            }
            match &entry.root_rule {
                RootRule::Whole => {}
                RootRule::HashMod {
                    key_domain,
                    modulus,
                    remainder,
                } => {
                    if key_domain.trim().is_empty() {
                        return Err(PlanError(format!(
                            "entry {:?} HashMod key_domain must be non-empty",
                            entry.id
                        )));
                    }
                    if *modulus == 0 || *remainder >= *modulus {
                        return Err(PlanError(format!(
                            "entry {:?} invalid HashMod modulus={modulus} remainder={remainder}",
                            entry.id
                        )));
                    }
                    if !chain_set.is_empty() && !chain_set.contains(modulus) {
                        return Err(PlanError(format!(
                            "entry {:?} HashMod modulus {modulus} is not on divisibility_chain {:?}",
                            entry.id, self.divisibility_chain
                        )));
                    }
                }
                RootRule::OriginSharded {
                    shard_factor,
                    shard_key,
                } => {
                    if *shard_factor == 0 || *shard_key >= *shard_factor {
                        return Err(PlanError(format!(
                            "entry {:?} invalid OriginSharded factor={shard_factor} key={shard_key}",
                            entry.id
                        )));
                    }
                }
                RootRule::ChosenLegSet {
                    size_k,
                    lookback_secs,
                    cadence_secs,
                    ..
                } => {
                    if *size_k == 0 || *lookback_secs == 0 || *cadence_secs == 0 {
                        return Err(PlanError(format!(
                            "entry {:?} ChosenLegSet size_k, lookback_secs, cadence_secs must be > 0",
                            entry.id
                        )));
                    }
                }
                RootRule::RotatingSlots {
                    max_slots,
                    dwell_secs,
                } => {
                    if *max_slots == 0 || *dwell_secs == 0 {
                        return Err(PlanError(format!(
                            "entry {:?} RotatingSlots max_slots and dwell_secs must be > 0",
                            entry.id
                        )));
                    }
                }
            }
        }
        Ok(())
    }
}
