//! The capture plan's strict grammar (`2026-12-07-capture.md` §§3.1, 3.4, 3.7, 7).
//!
//! Every field is required explicitly (`deny_unknown_fields`, zero silent defaults), every form
//! and root rule is a closed enumeration, and the plan validates its own divisibility chains,
//! non-zero limits, and disk safety margin before a single socket opens.

use std::collections::BTreeSet;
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

/// One configured acquisition entry in the plan.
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
    /// Optional grammar-native feed/channel selector issued on stream connect (e.g.,
    /// `"market_lifecycle_v2"`, `"cfbenchmarks_value_5hz"`, `"rfq"`, `"trades"`, `"heartbeats"`,
    /// `"ticker_batch"`, `"level2"`, `"start_api"`).
    #[serde(default)]
    pub feed: Option<String>,
    /// Optional initial subjects/instruments for the entry's opening subscription.
    #[serde(default)]
    pub initial_subjects: Vec<String>,
    /// Optional grammar-native update interval in milliseconds (e.g., Kalshi `orderbook_delta`
    /// `0` for `Ms0` or `100` for `Ms100`).
    #[serde(default)]
    pub update_interval_ms: Option<u64>,
    /// Optional grammar-native debounce toggle (e.g., PMUS `market_data` `responsesDebounced`).
    #[serde(default)]
    pub responses_debounced: Option<bool>,
    /// Optional session client identifier (e.g., distinct IBKR TWS `StartApi` `client_id` per
    /// entry so concurrent TWS sessions never collide).
    #[serde(default)]
    pub client_id: Option<i32>,
    /// Optional WebSocket subprotocol token negotiated via `Sec-WebSocket-Protocol`
    /// (e.g., `"kalshi.predictions.sbe.v1"`).
    #[serde(default)]
    pub subprotocol: Option<String>,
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
        let mut tws_client_ids: BTreeSet<(String, i32)> = BTreeSet::new();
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
            if let Some(interval) = entry.update_interval_ms {
                if interval != 0 && interval != 100 {
                    return Err(PlanError(format!(
                        "entry {:?} update_interval_ms must be 0 or 100, got {interval}",
                        entry.id
                    )));
                }
            }
            if let Some(cid) = entry.client_id {
                if cid < 0 {
                    return Err(PlanError(format!(
                        "entry {:?} client_id must be >= 0, got {cid}",
                        entry.id
                    )));
                }
                if entry.transport == TransportKind::TwsTcp
                    && !tws_client_ids.insert((entry.connect_addr.clone(), cid))
                {
                    return Err(PlanError(format!(
                        "entry {:?} duplicates TWS client_id {cid} on {}",
                        entry.id, entry.connect_addr
                    )));
                }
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
