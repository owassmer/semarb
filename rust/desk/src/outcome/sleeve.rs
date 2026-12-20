//! Prospective order attribution and sequential diagnostics. These never certify cash or
//! solvency. A test of bounded return scores is not a test of unbounded dollar profit.

use crate::{markout::Sha256, outcome::observation::q_f64};
use exact::num::Q;
use intake::bus::Receipt;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use view::{scoped_key, Event, Key, OrderIntent, View};

// classified(estimated_band): 1% total calibration risk split across 8 sleeves (alpha_sleeve = 1/800)
pub const SLEEVE_ALPHA_DENOM: u64 = 800;

// Each stake is <= 1/2, so even the worst score difference -2 is admissible.
// classified(estimated_band): equal capital in three precommitted tests.
const STAKES: [f64; 3] = [0.10, 0.25, 0.45];

// classified(measured_machine): minimum capital-at-risk denominator ($0.01) avoiding division blowup on dust fills
const MIN_RISK_USD: f64 = 0.01;

// classified(measured_machine): positive lot dust floor for FIFO position matching
const MIN_LOT_QTY: f64 = 1e-9;

/// Attribution for measuring calibration, independent of portfolio allocation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Sleeve {
    /// Exact Tier-1 certified surplus & risk-free conversion circuits over `Γ`.
    CertifiedSurplus,
    /// Venue liquidity incentive program (LIP) resting quotes.
    LipQuoting,
    /// Two-sided `$0`-fee / low-fee spread capture and short-horizon resale market making.
    SpreadMm,
    /// Full-life upstream spot + Deribit IV + benchmark fixing fair value (takes & reprices).
    CryptoUpstream,
    /// Cross-venue global observable price discovery (e.g., Polymarket-Intl → executable venues).
    CrossVenueIntl,
    /// Combinatorial / parlay RFQ quoting (`ActKind::RfqQuote`).
    MveRfq,
    /// Futures/perpetual basis & funding carry and portfolio delta hedging.
    CarryHedge,
    /// Learned `$Z^*$` `JointRead` conditional forecasts.
    ZStarLatent,
}

impl Sleeve {
    pub const ALL: [Self; 8] = [
        Self::CertifiedSurplus,
        Self::LipQuoting,
        Self::SpreadMm,
        Self::CryptoUpstream,
        Self::CrossVenueIntl,
        Self::MveRfq,
        Self::CarryHedge,
        Self::ZStarLatent,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Self::CertifiedSurplus => "certified_surplus",
            Self::LipQuoting => "lip_quoting",
            Self::SpreadMm => "spread_mm",
            Self::CryptoUpstream => "crypto_upstream",
            Self::CrossVenueIntl => "cross_venue_intl",
            Self::MveRfq => "mve_rfq",
            Self::CarryHedge => "carry_hedge",
            Self::ZStarLatent => "zstar_latent",
        }
    }
}

/// Persisted prequential statistics for one hypothesis.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct SleeveStats {
    /// Realized out-of-sample episodes scored on this sleeve.
    pub trials: u64,
    /// Log wealth of the mixture of predictable start-time tests, including idle mass.
    pub log_e_value: f64,
    /// Each stake compounds its own balance, including idle start times.
    log_by_stake: [f64; STAKES.len()],
    /// Cumulative predicted return-on-risk lower bound across scored episodes.
    pub sum_pred_return: f64,
    /// Cumulative realized after-fee return-on-risk across scored episodes.
    pub sum_realized_return: f64,
    /// Latched `true` once `M_t >= SLEEVE_ALPHA_DENOM` (fail-closed sleeve halt).
    pub halted: bool,
}

/// One leg of a recorded policy. After submission, live or replayed `OrderState`,
/// `Fill`, `Determination`, `SettlementFinalized`, and `CashPosting` events attribute realized
/// after-fee returns directly to the originating strategy sleeve.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct SleeveOrderRecord {
    pub client_order_id: String,
    pub origin: String,
    pub account: String,
    pub listing: Key,
    pub sleeve: Sleeve,
    /// `true` for long-NO / short-YES leg (`BuyShort`/`SellShort`), `false` for YES/long leg.
    pub is_short_leg: bool,
    /// `true` for opening buy (`BuyLong`/`BuyShort`), `false` for sell (`SellLong`/`SellShort`).
    pub is_buy: bool,
    /// Declared combined payoff per contract for complementary claims.
    pub complement_scale: Option<f64>,
    pub remaining_qty: f64,
    pub limit: f64,
    /// Certified expected after-fee return on risked capital lower bound (`>= 0`) at decision time.
    pub predicted_return: f64,
}

impl SleeveOrderRecord {
    pub fn missing_complement(&self) -> bool {
        self.is_short_leg && self.complement_scale.is_none_or(|v| !v.is_finite() || v <= 0.0)
    }
}

/// A policy's portfolio comparison, shared by every leg it authorizes.
/// Monetary and log-growth bounds are exact ratios. They are never summed
/// across legs or included in keeper cash.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ForecastAttribution {
    pub cut: u64,
    pub digest: String,
    pub revision: String,
    pub comparison_id: String,
    pub issued_monotonic_ns: u64,
    pub valid_until_ns: Option<u64>,
    pub branch: Option<usize>,
    pub same_law_log_growth_lower: Option<String>,
    pub modeled_discounted_net_lower_usd: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct AttributedOrder {
    #[serde(flatten)]
    pub leg: SleeveOrderRecord,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub forecast: Option<ForecastAttribution>,
}

// The WAL uses arbitrary-precision JSON. Serde flatten buffers numeric
// tokens as maps, so decode the original leg through the JSON number reader.
impl<'de> Deserialize<'de> for AttributedOrder {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        use serde::de::Error;
        let mut row = serde_json::Value::deserialize(deserializer)?;
        let forecast = row.as_object_mut()
            .and_then(|object| object.remove("forecast"))
            .map(serde_json::from_value)
            .transpose().map_err(D::Error::custom)?;
        let leg = serde_json::from_value(row).map_err(D::Error::custom)?;
        Ok(Self { leg, forecast })
    }
}

/// Permanent association with the WAL, independent of pending quote
/// retirement, statistical lot matching and later grant replacement.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct Commitment {
    cut: u64,
    wall_ns: u64,
    sleeves: BTreeSet<Sleeve>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    forecast: Option<ForecastAttribution>,
}

/// One open filled lot tracked FIFO until unwound via an opposite fill or settled at final
/// determination, persisting across restarts inside `SeedEvidence`.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct OpenSleeveLot {
    pub sleeve: Sleeve,
    pub qty: f64,
    pub cost_usd: f64,
    /// Maximum contract payoff notional (`qty * payout_scale`), keeping unit-notional return
    /// `(payout - cost) / max_notional` strictly inside `[-1.0, +1.0]` with zero tail-binary
    /// clamping bias!
    pub max_notional_usd: f64,
    pub complement_scale: Option<f64>,
    pub predicted_return: f64,
}

/// Key for open FIFO lots: `(origin, listing_key, is_short_leg)`.
pub type LotKey = (String, String, Key, bool);
type KeeperId = (String, String, String);

/// Serialize/deserialize a `BTreeMap<K, V>` with non-string keys as a sorted JSON array of
/// `[K, V]` pairs so `serde_json` persists `order_id_map` and `open_lots` cleanly.
mod map_as_pairs {
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    use std::collections::BTreeMap;

    pub fn serialize<S, K, V>(map: &BTreeMap<K, V>, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
        K: Serialize,
        V: Serialize,
    {
        let pairs: Vec<(&K, &V)> = map.iter().collect();
        pairs.serialize(serializer)
    }

    pub fn shared<'de, D, K, V>(deserializer: D) -> Result<std::sync::Arc<BTreeMap<K, V>>, D::Error>
    where
        D: Deserializer<'de>,
        K: Ord + Deserialize<'de>,
        V: Deserialize<'de>,
    {
        deserialize(deserializer).map(std::sync::Arc::new)
    }

    pub fn deserialize<'de, D, K, V>(deserializer: D) -> Result<BTreeMap<K, V>, D::Error>
    where
        D: Deserializer<'de>,
        K: Ord + Deserialize<'de>,
        V: Deserialize<'de>,
    {
        let pairs: Vec<(K, V)> = Vec::deserialize(deserializer)?;
        Ok(pairs.into_iter().collect())
    }
}

/// Portfolio-level ledger tracking anytime-valid calibration across all strategy sleeves,
/// including live order/fill/settlement/reward-credit attribution with exact replay parity.
#[derive(Clone, Debug, Default)]
pub struct SleeveLedger(std::sync::Arc<SleeveVersion>);

#[derive(Clone, Debug, Default)]
struct SleeveVersion {
    state: SleeveState,
    digest: std::sync::OnceLock<[u8; 32]>,
}

impl std::ops::Deref for SleeveLedger {
    type Target = SleeveState;

    fn deref(&self) -> &SleeveState {
        &self.0.state
    }
}

// A worker and a pending checkpoint can retain different cuts. Detach only
// on a custody write, including writes through the public field interface.
impl std::ops::DerefMut for SleeveLedger {
    fn deref_mut(&mut self) -> &mut SleeveState {
        let version = std::sync::Arc::make_mut(&mut self.0);
        version.digest.take();
        &mut version.state
    }
}

impl PartialEq for SleeveLedger {
    fn eq(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.0, &other.0) || self.0.state == other.0.state
    }
}

impl Serialize for SleeveLedger {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.0.state.serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for SleeveLedger {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Ok(Self(std::sync::Arc::new(SleeveVersion {
            state: SleeveState::deserialize(deserializer)?,
            digest: std::sync::OnceLock::new(),
        })))
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
struct Staged {
    seq: u64,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    scope: String,
    binding: intake::execution::PolicyBinding,
    columns: BTreeMap<String, u64>,
    incomplete: BTreeSet<String>,
    orders: BTreeMap<String, Vec<AttributedOrder>>,
}

impl Staged {
    fn new(seq: u64, digest: [u8; 32], clients: &[String], orders: &str,
        cursor: &intake::execution::PolicyCursor, run: Option<(u64, u64)>) -> Result<Self, String> {
        if run != Some((cursor.owner.epoch, cursor.owner.run)) || seq <= cursor.owner.epoch
            || cursor.prior.as_ref().is_some_and(|prior| prior.seq >= seq) {
            return Err("foreign or stale policy staging".into());
        }
        let members = clients.iter().cloned().collect::<BTreeSet<_>>();
        if members.is_empty() || members.len() != clients.len() || members.iter().any(String::is_empty) {
            return Err("invalid policy membership".into());
        }
        #[derive(Deserialize)]
        struct Act { column: u64, kind: Option<String> }
        #[derive(Deserialize)]
        struct Grant { client_order_id: String, alternative: u64, pin: Option<(String, Key)> }
        type AttributionPayload3 = (Option<Vec<AttributedOrder>>, Vec<Act>, Vec<Grant>);
        type AttributionPayload4 = (Option<Vec<AttributedOrder>>, Vec<Act>, Vec<Grant>, String);
        let (legs, acts, grants, scope) = match serde_json::from_str::<AttributionPayload4>(orders) {
            Ok((legs, acts, grants, scope)) => (legs, acts, grants, scope),
            Err(_) => {
                let (legs, acts, grants) = serde_json::from_str::<AttributionPayload3>(orders)
                    .map_err(|e| format!("invalid order attribution: {e}"))?;
                (legs, acts, grants, cursor.scope.clone())
            }
        };
        let binding = intake::execution::PolicyBinding::successor_for_scope(
            &cursor.owner,
            &scope,
            cursor.policy(),
            digest,
        )?;
        let mut kinds = BTreeMap::new();
        for act in acts {
            if kinds.insert(act.column, act.kind).is_some() {
                return Err("duplicate policy column".into());
            }
        }
        let mut policy = BTreeMap::<String, Vec<AttributedOrder>>::new();
        for order in legs.into_iter().flatten() {
            if order.leg.missing_complement() {
                return Err("short order without declared complementary payoff".into());
            }
            if !members.contains(&order.leg.client_order_id) {
                return Err("attribution outside the staged policy".into());
            }
            let sides = policy.entry(order.leg.client_order_id.clone()).or_default();
            if sides.first().is_some_and(|first| first.forecast != order.forecast) {
                return Err("conflicting forecast attribution for one order".into());
            }
            if let Some(first) = sides.first() {
                let a = &first.leg;
                let b = &order.leg;
                if sides.len() != 1 || a.origin != b.origin || a.account != b.account
                    || a.listing != b.listing || a.is_short_leg == b.is_short_leg
                {
                    return Err("ambiguous order attribution".into());
                }
            }
            sides.push(order);
        }
        let mut columns = BTreeMap::new();
        let mut incomplete = BTreeSet::new();
        let rfq = format!("{:?}", super::menu::ActKind::RfqQuote);
        for grant in grants {
            let id = grant.client_order_id;
            let kind = kinds.get(&grant.alternative).ok_or("missing policy column")?;
            if !members.contains(&id) || columns.insert(id.clone(), grant.alternative).is_some() {
                return Err("invalid policy authorization".into());
            }
            let complete = policy.get(&id).is_some_and(|sides| {
                kind.as_ref().is_some_and(|kind| sides.len() == if kind == &rfq { 2 } else { 1 })
                    && grant.pin.as_ref().is_some_and(|(origin, listing)|
                        sides.iter().all(|a| &a.leg.origin == origin && &a.leg.listing == listing))
            });
            if !complete {
                incomplete.insert(id);
            }
        }
        if columns.len() != clients.len() {
            return Err("missing policy authorization".into());
        }
        Ok(Self { seq, scope, binding, columns, incomplete, orders: policy })
    }

    fn verify(&self, grant: &intake::execution::GrantReady) -> Result<(), String> {
        if grant.binding != self.binding {
            return Err("activation differs from staged owner or payload".into());
        }
        if grant.seq != self.seq || grant.ready.len() + grant.failed.len() != self.columns.len() {
            return Err("activation differs from its staged membership".into());
        }
        let mut ready = BTreeMap::new();
        for id in grant.ready.iter().chain(grant.failed.keys()) {
            let column = *self.columns.get(id).ok_or("foreign activation order")?;
            let available = !grant.failed.contains_key(id);
            if ready.insert(column, available).is_some_and(|old| old != available) {
                return Err("partial policy column activation".into());
            }
        }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
struct Serving {
    seq: u64,
    unattributed: BTreeSet<String>,
}

#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct SleeveState {
    #[serde(default)]
    pub sleeves: BTreeMap<Sleeve, SleeveStats>,
    #[serde(default, serialize_with = "map_as_pairs::serialize", deserialize_with = "map_as_pairs::shared", skip_serializing_if = "BTreeMap::is_empty")]
    commitments: std::sync::Arc<BTreeMap<view::ReserveKey, Commitment>>,
    #[serde(default, serialize_with = "map_as_pairs::serialize", deserialize_with = "map_as_pairs::shared", skip_serializing_if = "BTreeMap::is_empty")]
    release_wall_ns: std::sync::Arc<BTreeMap<u64, u64>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    staged: Option<Staged>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    staged_scopes: BTreeMap<u64, Staged>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    serving: Option<Serving>,
    /// Attribution for the current grant set, replaced at the same WAL boundary as
    /// capture's grants. A bilateral quote has two legs under one client ID.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    policy: BTreeMap<String, Vec<AttributedOrder>>,
    /// Keep orders across restarts and late fills. Only keeper evidence retires them.
    pub pending_orders: BTreeMap<String, SleeveOrderRecord>,
    /// Only bilateral quotes have a second contingent outcome. Both
    /// outcomes retire on refusal or on selection of the opposite side.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    alternate_orders: BTreeMap<String, SleeveOrderRecord>,
    #[serde(with = "map_as_pairs")]
    pub order_id_map: BTreeMap<KeeperId, String>,
    #[serde(default, with = "map_as_pairs")]
    pub open_lots: BTreeMap<LotKey, VecDeque<OpenSleeveLot>>,
    /// Exposure and predicted reward by funding account.
    #[serde(with = "map_as_pairs")]
    pub lip_risk_by_origin: BTreeMap<(String, String), (f64, f64)>,
    /// Acknowledgement, resting state and fills can all attest the same quote.
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    participating: BTreeSet<String>,
    seen_fills: BTreeSet<KeeperId>,
    seen_postings: BTreeSet<KeeperId>,
}

fn is_liquidity_reward_posting_kind(kind: &str) -> bool {
    matches!(
        kind,
        "liquidity_reward"
            | "liquidity_incentive"
            | "incentive_reward"
            | "incentive_payout"
            | "maker_rebate"
            | "rebate"
            | "reward"
    )
}

impl SleeveLedger {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn pending_sides(&self) -> impl Iterator<Item = &SleeveOrderRecord> {
        self.pending_orders.values().chain(self.alternate_orders.values())
    }

    pub fn attributed_sides(&self) -> impl Iterator<Item = &SleeveOrderRecord> {
        self.pending_sides().chain(self.policy.values().flatten().map(|order| &order.leg))
    }

    /// Direct in-process sleeve attribution update from a raw tape [`tape::record::Record`].
    ///
    /// Supports both single-process ONE-`View` `Record::EconomicDecision` records carrying direct
    /// `order_attribution` (with no legacy `issuance`/`GrantActivation` staging dance) and legacy
    /// staged/activated decision records identically across live execution and deterministic replay.
    pub fn observe_record(
        &mut self,
        record: &tape::record::Record,
        seq: u64,
        run: Option<(u64, u64)>,
    ) -> Result<(), String> {
        if let tape::record::Record::EconomicDecision {
            schema: tape::record::ECONOMIC_INLINE_SCHEMA,
            payload,
            ..
        } = record
        {
            #[derive(serde::Deserialize)]
            struct DirectDecision {
                #[serde(default)]
                issuance: Option<serde_json::Value>,
                #[serde(default)]
                order_attribution: Vec<AttributedOrder>,
                #[serde(default)]
                scope_origins: BTreeSet<String>,
            }
            if let Ok(direct) = serde_json::from_slice::<DirectDecision>(payload) {
                if direct.issuance.is_none() && !direct.scope_origins.is_empty() {
                    self.apply_direct_attribution(&direct.scope_origins, direct.order_attribution);
                    return Ok(());
                }
            }
        }
        let receipt = Receipt::of(record);
        self.observe_receipt(&receipt, seq, run)
    }

    /// Install direct ONE-`View` order attribution for `scope_origins` into `self.policy`.
    pub fn apply_direct_attribution(
        &mut self,
        scope_origins: &BTreeSet<String>,
        orders: Vec<AttributedOrder>,
    ) {
        if scope_origins.is_empty() {
            self.policy.clear();
        } else {
            self.policy.retain(|_, legs| {
                legs.iter()
                    .all(|order| !scope_origins.contains(order.leg.origin.as_str()))
            });
        }
        for order in orders {
            self.policy
                .entry(order.leg.client_order_id.clone())
                .or_default()
                .push(order);
        }
    }

    /// Only the custody activation transfers the surviving rights. Staging,
    /// retry and retention cannot retire attribution for an earlier exercise.
    pub fn observe_receipt(&mut self, receipt: &Receipt, seq: u64, run: Option<(u64, u64)>) -> Result<(), String> {
        if self.staged.is_some() {
            if let Some(legacy) = self.staged.take() {
                self.staged_scopes.entry(legacy.seq).or_insert(legacy);
            }
        }
        match receipt {
            Receipt::RejectedDecision { .. } => return Err("malformed policy receipt".into()),
            Receipt::StagedDecision { digest, clients, orders, cursor } => {
                let staged = Staged::new(seq, *digest, clients, orders, cursor, run)?;
                if staged.scope.is_empty() {
                    self.staged_scopes.clear();
                }
                // Do not evict an earlier in-flight staged policy for the same scope before its
                // `GrantActivation` lands: concurrent island submissions can stage decision #2
                // while decision #1's custody activation is still in flight.
                self.staged_scopes.insert(seq, staged);
            }
            Receipt::GrantActivation { payload } => {
                let grant = intake::execution::GrantReady::decode_activation_body(payload, seq, run)?;
                let next = self.staged_scopes.get(&grant.seq).ok_or("activation without a staged policy")?;
                next.verify(&grant)?;
                let mut next = self.staged_scopes.remove(&grant.seq).expect("validated activation");
                // Retire only strictly older unactivated stagings for the same scope.
                self.staged_scopes.retain(|&other_seq, existing| {
                    other_seq > grant.seq || existing.scope != next.scope
                });
                for id in grant.failed.keys() {
                    next.orders.remove(id);
                }
                let unattributed = grant.ready.into_iter().filter(|id| next.incomplete.contains(id)).collect();
                self.serving = Some(Serving { seq: next.seq, unattributed });
                if next.scope.is_empty() {
                    self.policy = next.orders;
                } else {
                    let scope_origins: BTreeSet<&str> = next.scope.split('+').collect();
                    self.policy.retain(|_, legs| {
                        legs.iter()
                            .all(|order| !scope_origins.contains(order.leg.origin.as_str()))
                    });
                    self.policy.extend(next.orders);
                }
            }
            Receipt::Began { .. } | Receipt::Stopped { .. } | Receipt::EconomicDecision => {
                if !self.staged_scopes.is_empty() || self.serving.is_some() || !self.policy.is_empty() {
                    self.staged_scopes.clear();
                    self.serving = None;
                    self.policy.clear();
                }
            }
            Receipt::RetainedDecision | Receipt::Frame { .. } | Receipt::OrderIntent | Receipt::OrderOutcome
            | Receipt::Forecast | Receipt::Word => {}
        }
        Ok(())
    }

    /// A halted hypothesis can only leave the other rights alive when
    /// every outstanding order has complete, still-eligible attribution.
    pub fn retained_policy(&self) -> Option<(u64, Vec<&str>)> {
        let active = self.serving.as_ref()?;
        let safe = |policy: &BTreeMap<String, Vec<AttributedOrder>>| {
            policy.values().all(|legs| !legs.is_empty()
                && legs.iter().all(|order| self.is_active(order.leg.sleeve)))
        };
        if !active.unattributed.is_empty() || self.policy.is_empty() || !safe(&self.policy)
            || self.staged.as_ref().is_some_and(|next|
                !next.incomplete.is_empty() || !safe(&next.orders))
            || self.staged_scopes.values().any(|next|
                !next.incomplete.is_empty() || !safe(&next.orders))
        {
            return None;
        }
        Some((active.seq, self.policy.keys().map(String::as_str).collect()))
    }

    fn retire_order(&mut self, origin: &str, account: &str, client: &str) {
        if !self.pending_orders.get(client)
            .is_some_and(|o| o.origin == origin && o.account == account)
        {
            return;
        }
        self.pending_orders.remove(client);
        self.alternate_orders.remove(client);
        self.participating.remove(client);
    }

    fn register_order(&mut self, order: SleeveOrderRecord) {
        if let Some(entry) = self.pending_orders.get(&order.client_order_id) {
            if entry.is_short_leg != order.is_short_leg && entry.origin == order.origin
                && entry.account == order.account && entry.listing == order.listing {
                self.alternate_orders.entry(order.client_order_id.clone()).or_insert(order);
            }
            return;
        }
        self.pending_orders
            .insert(order.client_order_id.clone(), order);
    }

    fn note_participation(&mut self, origin: &str, account: &str, client: &str) {
        let state = &mut **self;
        let Some(order) = state.pending_orders.get(client) else { return };
        if order.origin == origin && order.account == account
            && order.sleeve == Sleeve::LipQuoting && order.remaining_qty > MIN_LOT_QTY
            && state.participating.insert(client.to_owned())
        {
            let unit_risk = if order.is_short_leg {
                (order
                    .complement_scale
                    .expect("NO requires complementary funding")
                    - order.limit)
                    .max(MIN_RISK_USD)
            } else {
                order.limit.max(MIN_RISK_USD)
            };
            let risk = (order.remaining_qty * unit_risk).max(MIN_RISK_USD);
            let entry = state
                .lip_risk_by_origin
                .entry((order.origin.clone(), order.account.clone()))
                .or_insert((0.0, 0.0));
            let next_risk = entry.0 + risk;
            let weighted_pred = (entry.0 * entry.1 + risk * order.predicted_return) / next_risk;
            *entry = (next_risk, weighted_pred);
        }
    }

    /// Observe every canonical event in one `FoldOutcome` step, automatically scoring realized
    /// after-fee outcomes from unwind fills, final settlements, and liquidity reward postings.
    pub fn observe_step(&mut self, view: &View, step: &intake::FoldOutcome) {
        for event in &step.events {
            match event {
                Event::OrderSubmitted {
                    origin, account, client_order_id, listing, order_intent, ..
                } => {
                    let key = (origin.clone(), account.clone(), client_order_id.clone());
                    if view.submission_cut(&key) == Some(step.cut) {
                        std::sync::Arc::make_mut(&mut self.commitments).entry(key.clone()).or_insert_with(|| Commitment {
                            cut: step.cut,
                            wall_ns: step.stamp.wall_ns,
                            sleeves: BTreeSet::new(),
                            forecast: None,
                        });
                    }
                    let state = &mut **self;
                    let Some(legs) = state.policy.get(client_order_id) else {
                        continue;
                    };
                    if !legs.iter().all(|order| {
                        let leg = &order.leg;
                        leg.origin == *origin && leg.account == *account
                            && listing.as_ref().is_none_or(|l| leg.listing == scoped_key(l.id()))
                            && order_intent.is_none_or(|intent| {
                                leg.is_buy == intent.is_buy() && leg.is_short_leg == intent.is_short_leg()
                            })
                    }) {
                        continue;
                    }
                    if let Some(commitment) = std::sync::Arc::make_mut(&mut state.commitments).get_mut(&key) {
                        if commitment.cut != step.cut {
                            continue;
                        }
                        commitment.sleeves.extend(legs.iter().map(|order| order.leg.sleeve));
                        commitment.forecast = legs.first().and_then(|order| order.forecast.clone());
                    }
                    if let Some(active) = &mut self.serving {
                        active.unattributed.remove(client_order_id);
                    }
                    for order in self.policy.remove(client_order_id).expect("matched policy") {
                        self.register_order(order.leg);
                    }
                    if self.policy.is_empty() && self.serving.as_ref().is_some_and(|s| s.unattributed.is_empty()) {
                        self.serving = None;
                    }
                }
                Event::OrderState {
                    origin,
                    account,
                    order_id,
                    client_order_id,
                    terminal,
                    filled,
                    ..
                } => {
                    if !order_id.is_empty() && !client_order_id.is_empty() {
                        let key = (origin.clone(), account.clone(), order_id.clone());
                        self.order_id_map
                            .entry(key)
                            .or_insert_with(|| client_order_id.clone());
                    }
                    // Only evict a terminal order when it provably closed with ZERO fills;
                    // filled/partially-filled orders stay until `Event::Fill` consumes their
                    // `remaining_qty` (since `OrderState(terminal: true)` often arrives before or
                    // in the same transition as `Event::Fill`).
                    if *terminal
                        && !client_order_id.is_empty()
                        && matches!(filled, Some(q) if q.is_zero())
                    {
                        self.retire_order(origin, account, client_order_id);
                    } else if !*terminal || filled.as_ref().is_some_and(Q::is_positive) {
                        self.note_participation(origin, account, client_order_id);
                    }
                }
                Event::OrderDispatched {
                    origin,
                    account,
                    client_order_id,
                    outcome,
                } => match outcome {
                    view::DispatchOutcome::PreSendRefused | view::DispatchOutcome::VenueRejected => {
                        self.retire_order(origin, account, client_order_id);
                    }
                    view::DispatchOutcome::Accepted => {
                        self.note_participation(origin, account, client_order_id);
                    }
                    view::DispatchOutcome::WireUncertain => {}
                },
                Event::Fill {
                    origin,
                    account,
                    listing,
                    order_id,
                    trade_id,
                    intent,
                    price,
                    qty,
                    fee,
                    ..
                } => {
                    if let Some(client) = view.client_order_id_for(origin, account, order_id) {
                        self.order_id_map.insert(
                            (origin.clone(), account.clone(), order_id.clone()), client.to_owned(),
                        );
                    }
                    self.observe_fill(
                        origin, account, listing, order_id, trade_id, *intent, price, qty, fee,
                    );
                }
                Event::Determination {
                    listing,
                    preliminary: false,
                    ..
                }
                | Event::SettlementFinalized { listing } => {
                    self.observe_settlement_for(view, listing);
                }
                Event::CashPosting {
                    origin,
                    account,
                    posting_id,
                    amount,
                    kind,
                    ..
                } => {
                    if amount.is_positive() && is_liquidity_reward_posting_kind(kind) {
                        if !self.seen_postings.insert((
                            origin.clone(),
                            account.clone(),
                            posting_id.clone(),
                        )) {
                            continue;
                        }
                        if let Some((risk_usd, pred_ret)) = self
                            .lip_risk_by_origin
                            .remove(&(origin.clone(), account.clone()))
                        {
                            let realized_ret = q_f64(amount) / risk_usd.max(MIN_RISK_USD);
                            self.observe_episode(Sleeve::LipQuoting, pred_ret, realized_ret);
                        }
                    }
                }
                Event::ListingDeclared { .. }
                | Event::AgreementTerms { .. }
                | Event::AccountTerms { .. }
                | Event::AccountLifecycle { .. }
                | Event::VenueTermDeclared(_)
                | Event::BookSnapshot { .. }
                | Event::BookUpdates { .. }
                | Event::TradePrint { .. }
                | Event::RfqSignal { .. }
                | Event::Determination {
                    preliminary: true, ..
                }
                | Event::StreamTick { .. }
                | Event::OfficialRelease { .. }
                | Event::LifecycleSignal { .. }
                | Event::ClockReading { .. }
                | Event::BalanceAttested { .. }
                | Event::PositionAttested { .. }
                | Event::AccountEvidence { .. }
                | Event::PositionEvidence { .. }
                | Event::SourceServed { .. }
                | Event::AccountSourceServed { .. }
                | Event::SourceUnavailable { .. }
                | Event::Maintenance { .. }
                | Event::WordStated { .. }
                | Event::ForecastIssued { .. } => {}
            }
        }
        if view.last_capital_change() == Some(step.cut)
            && view.capital_releases().last().is_some_and(|r| r.at == step.cut)
        {
            std::sync::Arc::make_mut(&mut self.release_wall_ns).entry(step.cut).or_insert(step.stamp.wall_ns);
        }
    }

    /// One row per keeper discharge, even when several clients or sleeves
    /// share a settlement. Corrections stay auditable but contribute no cash.
    /// Durations use receipt wall time across sessions, never sequence distance.
    pub fn realized_cash(&self, view: &View) -> Vec<serde_json::Value> {
        use intake::order_wire::format_ratio;
        use serde_json::json;

        // The previous valuation saw the half-open tape prefix [0, cut).
        // Include later changes even when several decisions were skipped.
        let first = view.decision_receipt().map(|(_, cut)| cut);
        view.release_changes_from(first).map(|release| {
            let (origin, account, asset) = release.pool();
            let recovered = self.release_wall_ns.get(&release.at).copied();
            let mut comparisons = BTreeMap::new();
            let clients = release.clients.iter().map(|key| {
                let sent = view.submission_cut(key);
                let commitment = self.commitments.get(key)
                    .filter(|c| Some(c.cut) == sent && !view.held_order(key));
                let forecast = commitment.and_then(|c| c.forecast.as_ref());
                if let Some(f) = forecast {
                    comparisons.insert(&f.comparison_id, f);
                }
                let started = commitment.map(|c| c.wall_ns);
                let duration = recovered.zip(started)
                    .filter(|_| release.retracted_at.is_none())
                    .and_then(|(end, start)| end.checked_sub(start));
                json!({
                    "client_order_id": key.2,
                    "held_at_adoption": view.held_order(key),
                    "commitment_cut": sent,
                    "commitment_wall_ns": started,
                    "tau_wall_ns": duration,
                    "forecast_comparison": forecast.map(|f| &f.comparison_id),
                    "sleeves": commitment.map(|c| c.sleeves.iter().map(|s| s.name()).collect::<Vec<_>>()),
                })
            }).collect::<Vec<_>>();
            json!({
                "origin": origin,
                "account_sha256": tape::blob::sha256_bytes(account.as_bytes()).iter()
                    .map(|b| format!("{b:02x}")).collect::<String>(),
                "asset": asset,
                "listing": release.listing(), "clients": clients,
                "forecast_comparisons": comparisons,
                "release_cut": release.at, "release_wall_ns": recovered,
                "inventory_cut": release.inventory, "available_cut": release.available,
                "retracted_at": release.retracted_at,
                "posting_ids": release.cash.postings.keys().collect::<Vec<_>>(),
                "net_native": release.retracted_at.is_none().then(|| format_ratio(&release.cash.net())),
            })
        }).collect()
    }

    #[allow(clippy::too_many_arguments)]
    fn observe_fill(
        &mut self,
        origin: &str,
        account: &str,
        listing: &exact::name::Agreement,
        order_id: &str,
        trade_id: &str,
        intent: OrderIntent,
        price: &Q,
        qty: &Q,
        fee: &Q,
    ) {
        if !self
            .seen_fills
            .insert((origin.to_owned(), account.to_owned(), trade_id.to_owned()))
        {
            return;
        }
        let qty_f = q_f64(qty);
        if !qty_f.is_finite() || qty_f <= MIN_LOT_QTY {
            return;
        }
        let yes_price_f = q_f64(price);
        let fee_f = q_f64(fee);
        let listing_key = scoped_key(listing.id());
        let is_short_leg = intent.is_short_leg();
        let is_buy = intent.is_buy();
        // Matching a side and a listing is not order attribution. Resolve the keeper's ID
        // in its account, then check all of the exposure coordinates before consuming it.
        let native = self.order_id_map.get(&(
            origin.to_owned(),
            account.to_owned(),
            order_id.to_owned(),
        )).cloned();
        let cid = match native.as_deref() {
            Some(client) => client,
            None => order_id,
        };
        let matches = |o: &SleeveOrderRecord| {
            o.origin == origin
                && o.account == account
                && o.listing == listing_key
                && o.is_short_leg == is_short_leg
                && o.is_buy == is_buy
        };
        if self.pending_orders.get(cid).is_some_and(matches) {
            self.note_participation(origin, account, cid);
        }
        let state = &mut **self;
        let matched_meta = state.pending_orders.get_mut(cid).and_then(|entry| {
            if !matches(entry) {
                state.alternate_orders.get(cid).filter(|other| matches(other))?;
                *entry = state.alternate_orders.remove(cid)?;
            } else {
                state.alternate_orders.remove(cid);
            }
            entry.remaining_qty = (entry.remaining_qty - qty_f).max(0.0);
            Some((entry.sleeve, entry.predicted_return, entry.complement_scale))
        });
        if matched_meta.is_some() && self.pending_orders.get(cid)
            .is_some_and(|entry| entry.remaining_qty <= MIN_LOT_QTY)
        {
            self.retire_order(origin, account, cid);
        }

        let lot_key: LotKey = (
            origin.to_owned(),
            account.to_owned(),
            listing_key,
            is_short_leg,
        );
        if is_buy {
            // Opening a long YES (`BuyLong`) or long NO (`BuyShort`) lot.
            let Some((sleeve, predicted_return, complement_scale)) = matched_meta else {
                return;
            };
            let unit_price = if is_short_leg {
                complement_scale.expect("NO requires complementary funding") - yes_price_f
            } else {
                yes_price_f
            };
            let cost_usd = qty_f * unit_price + fee_f;
            if cost_usd <= 0.0 {
                return;
            }
            self.open_lots
                .entry(lot_key)
                .or_default()
                .push_back(OpenSleeveLot {
                    sleeve,
                    qty: qty_f,
                    cost_usd,
                    max_notional_usd: match complement_scale {
                        Some(full) => (qty_f * full).max(cost_usd),
                        None => cost_usd,
                    },
                    complement_scale,
                    predicted_return,
                });
        } else {
            // Closing an open tracked lot via `SellLong` (closes long YES) or `SellShort` (closes
            // long NO): realize exact FIFO after-fee PnL normalized by `max_notional_usd` (strictly
            // bounded in `[-1.0, +1.0]` with zero asymmetric tail-binary clamping bias) and score
            // `observe_episode` immediately!
            let mut rem_qty = qty_f;
            let mut scored: Vec<(Sleeve, f64, f64)> = Vec::new();
            if let Some(queue) = self.open_lots.get_mut(&lot_key) {
                while rem_qty > MIN_LOT_QTY {
                    let Some(front) = queue.front_mut() else {
                        break;
                    };
                    let take = rem_qty.min(front.qty);
                    let frac_lot = (take / front.qty).clamp(0.0, 1.0);
                    let cost_share = front.cost_usd * frac_lot;
                    let notional_base = front.max_notional_usd.max(front.cost_usd);
                    let notional_share = notional_base * frac_lot;
                    let fee_share = fee_f * (take / qty_f);
                    let unit_price = if is_short_leg {
                        front.complement_scale.expect("NO lot has declared payoff") - yes_price_f
                    } else {
                        yes_price_f
                    };
                    let proceeds = take * unit_price - fee_share;
                    let pnl_usd = proceeds - cost_share;
                    // Scale predicted return from cost-basis to unit-notional basis consistently!
                    let pred_unit =
                        front.predicted_return * (cost_share / notional_share.max(MIN_RISK_USD));
                    let realized_unit = pnl_usd / notional_share.max(MIN_RISK_USD);
                    scored.push((front.sleeve, pred_unit, realized_unit));
                    front.qty -= take;
                    front.cost_usd -= cost_share;
                    front.max_notional_usd = (notional_base - notional_share).max(0.0);
                    rem_qty -= take;
                    if front.qty <= MIN_LOT_QTY {
                        queue.pop_front();
                    }
                }
                if queue.is_empty() {
                    self.open_lots.remove(&lot_key);
                }
            }
            for (sleeve, pred, real) in scored {
                self.observe_episode(sleeve, pred, real);
            }
        }
    }

    fn observe_settlement_for(&mut self, view: &View, listing: &exact::name::Agreement) {
        let Some(fix) = view.payout_fix(listing) else {
            return;
        };
        if fix.preliminary || fix.disputed {
            return;
        }
        let yes_payout = q_f64(&fix.value).max(0.0);
        let listing_key = scoped_key(listing.id());

        let matching_keys: Vec<LotKey> = self
            .open_lots
            .keys()
            .filter(|(_, _, k, _)| k == &listing_key)
            .cloned()
            .collect();
        for key in matching_keys {
            let is_short_leg = key.3;
            if let Some(queue) = self.open_lots.remove(&key) {
                for lot in queue {
                    let unit_payout = if is_short_leg {
                        lot.complement_scale.expect("NO lot has declared payoff") - yes_payout
                    } else {
                        yes_payout
                    };
                    let payout_usd = lot.qty * unit_payout;
                    let pnl_usd = payout_usd - lot.cost_usd;
                    let notional = lot.max_notional_usd.max(lot.cost_usd).max(MIN_RISK_USD);
                    let pred_unit = lot.predicted_return * (lot.cost_usd / notional);
                    let realized_unit = pnl_usd / notional;
                    self.observe_episode(lot.sleeve, pred_unit, realized_unit);
                }
            }
        }
    }

    /// Test the conditional mean of the bounded return score, not raw uncapped profit.
    /// The null requires the forecast to be predictable and no larger than the conditional
    /// expected score given all prior feedback. Correlated episodes need that joint null.
    pub fn observe_episode(&mut self, sleeve: Sleeve, predicted_return: f64, realized_return: f64) {
        if !predicted_return.is_finite() || !realized_return.is_finite() {
            return;
        }
        let stats = self.sleeves.entry(sleeve).or_default();
        if let Some(next) = stats.trials.checked_add(1) {
            stats.trials = next;
        }
        stats.sum_pred_return += predicted_return;
        stats.sum_realized_return += realized_return;
        // Allocate 1/(s(s+1)) of initial wealth to starting the test at s. At trial t,
        // 1/(t+1) remains idle. All other wealth takes the same predictable bet. Unlike
        // Page reflection this never replenishes a losing bet from outside the process.
        // Score each side before differencing; clipping the difference biases the null.
        if stats.halted {
            return;
        }
        let shortfall = predicted_return.clamp(-1.0, 1.0) - realized_return.clamp(-1.0, 1.0);
        let idle = 1.0 / (u64_to_f64(stats.trials) + 1.0);
        let mut total = 0.0;
        for (account, stake) in stats.log_by_stake.iter_mut().zip(STAKES) {
            let invested = (account.exp() - idle).max(0.0);
            let updated = idle + invested * (1.0 + stake * shortfall);
            *account = updated.ln();
            total += updated;
        }
        let wealth = total / u64_to_f64(u64::try_from(STAKES.len()).expect("stake count"));
        stats.log_e_value = wealth.ln();
        stats.halted = wealth >= u64_to_f64(SLEEVE_ALPHA_DENOM);
    }

    /// Eligibility only. The joint uncertainty set, cash constraints and portfolio
    /// objective determine size; a category is never a private capital budget.
    pub fn is_active(&self, sleeve: Sleeve) -> bool {
        sleeve == Sleeve::CertifiedSurplus || !self.sleeves.get(&sleeve).is_some_and(|s| s.halted)
    }

    /// Deterministic SHA-256 commitment over all sleeve calibration and open-lot states for
    /// `decide replay` byte-for-byte parity.
    pub fn digest(&self) -> [u8; 32] {
        *self.0.digest.get_or_init(|| {
            let mut h = Sha256::new();
            // One representation for persistence and replay, including pending identities,
            // order mapping, seen postings and fills, account boundaries and FIFO lot order.
            h.update(b"semarb:sleeve-ledger:v4");
            h.update(serde_json::to_vec(self).expect("ordered, serializable sleeve fields"));
            h.finalize()
        })
    }
}

/// Convert `u64` to `f64` without disallowed `as` casts.
pub fn u64_to_f64(n: u64) -> f64 {
    // classified(wire_fact): split u64 into exact high/low u32 halves (2^32 = 4294967296.0)
    let hi = u32::try_from(n >> 32).expect("high 32 bits fit u32");
    let lo = u32::try_from(n & 0xffff_ffff).expect("low 32 bits fit u32");
    f64::from(hi) * 4_294_967_296.0 + f64::from(lo)
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::name::{Agreement, Asset, Scoped as Name};
    use exact::num::{PosMag, PosQ, Sign};
    use exact::schema::Side;
    use exact::unit::{Denominator, Dimension, UnitSpec};
    use view::{Stamp, Transition};

    fn make_step(cut: u64, events: Vec<Event>) -> intake::FoldOutcome {
        intake::FoldOutcome {
            trade: None,
            reportable: None,
            cut,
            stamp: Stamp {
                wall_ns: 1_700_000_000_000_000_000 + cut * 1_000_000_000,
                monotonic_ns: cut * 1_000_000_000,
            },
            transition: Transition {
                cut,
                stamp: Stamp {
                    wall_ns: 1_700_000_000_000_000_000 + cut * 1_000_000_000,
                    monotonic_ns: cut * 1_000_000_000,
                },
                ops: Vec::new(),
            },
            events,
            observations: Vec::new(),
            bulletins: Vec::new(),
            decode_error: None,
            forecast_receipt: None,
            latency: Vec::new(),
            routes: Vec::new(),
            requests: Vec::new(),
            stated_by: None,
            public: false,
        }
    }

    #[test]
    fn a_fair_first_score_does_not_create_test_wealth() {
        let mut expectation = 0.0;
        for realized in [-1.0, 1.0] {
            let mut ledger = SleeveLedger::new();
            ledger.observe_episode(Sleeve::LipQuoting, 0.0, realized);
            expectation += ledger.sleeves[&Sleeve::LipQuoting].log_e_value.exp() / 2.0;
        }
        assert!((expectation - 1.0).abs() <= f64::EPSILON);
    }

    #[test]
    fn later_starting_tests_detect_a_change_after_good_realizations() {
        let mut ledger = SleeveLedger::new();
        assert!(ledger.is_active(Sleeve::LipQuoting));
        assert!(ledger.is_active(Sleeve::CertifiedSurplus));
        for _ in 0..20 {
            ledger.observe_episode(Sleeve::LipQuoting, 0.05, 0.08);
        }
        assert!(ledger.sleeves[&Sleeve::LipQuoting].log_e_value < 0.0);
        assert!(ledger.is_active(Sleeve::LipQuoting));

        // Even after a long winning history a later-starting test detects sustained losses.
        for _ in 0..200 {
            ledger.observe_episode(Sleeve::CryptoUpstream, 0.05, 0.15);
        }
        assert!(ledger.is_active(Sleeve::CryptoUpstream));
        for _ in 0..50 {
            ledger.observe_episode(Sleeve::CryptoUpstream, 0.05, -1.0);
        }
        assert!(!ledger.is_active(Sleeve::CryptoUpstream));
        assert!(ledger.is_active(Sleeve::LipQuoting));
        assert!(ledger.sleeves[&Sleeve::CryptoUpstream].halted);
    }

    #[test]
    fn observe_step_scores_real_fills_unwinds_and_settlements_and_halts_bleeding_sleeve() {
        let mut ledger = SleeveLedger::new();
        let mut folded = view::Folded::default();
        let usd = Asset::of(Name::of(b"iso4217", b"USD"));

        // Winning BuyLong -> SellLong episodes are attributed through order state and fills.
        for i in 0..20u64 {
            let listing = Agreement::of(Name::of(b"pmus", format!("WIN-{i}").as_bytes()));
            let cid = format!("cid-win-{i}");
            let oid = format!("oid-win-{i}");
            ledger.register_order(SleeveOrderRecord {
                client_order_id: cid.clone(),
                sleeve: Sleeve::LipQuoting,
                origin: "polymarket-us".to_owned(),
                account: "acct".into(),
                listing: scoped_key(listing.id()),
                is_short_leg: false,
                is_buy: true,
                complement_scale: Some(1.0),
                remaining_qty: 10.0,
                limit: 0.40,
                predicted_return: 0.05,
            });
            let buy_events = vec![
                Event::OrderState {
                    origin: "polymarket-us".to_owned(),
                    account: "acct".to_owned(),
                    asset: usd.clone(),
                    listing: listing.clone(),
                    order_id: oid.clone(),
                    client_order_id: cid,
                    side: Side::Buy,
                    intent: OrderIntent::BuyLong,
                    limit: Q::from_u64_ratio(Sign::Pos, 40, PosMag::from_u64(100).unwrap()),
                    qty: Q::from_u64(10),
                    filled: Some(Q::from_u64(10)),
                    terminal: true,
                    status: "filled".to_owned(),
                },
                Event::Fill {
                    origin: "polymarket-us".to_owned(),
                    account: "acct".to_owned(),
                    asset: usd.clone(),
                    listing: listing.clone(),
                    order_id: oid.clone(),
                    trade_id: format!("t-buy-{i}"),
                    side: Side::Buy,
                    intent: OrderIntent::BuyLong,
                    price: Q::from_u64_ratio(Sign::Pos, 40, PosMag::from_u64(100).unwrap()),
                    qty: Q::from_u64(10),
                    fee: Q::zero(),
                },
            ];
            ledger.observe_step(&folded.view, &make_step(i * 2 + 1, buy_events));
            // Unwind profitably at $0.46 (+15% return on $4.00 risked).
            let sell_events = vec![Event::Fill {
                origin: "polymarket-us".to_owned(),
                account: "acct".to_owned(),
                asset: usd.clone(),
                listing,
                order_id: format!("oid-sell-{i}"),
                trade_id: format!("t-sell-{i}"),
                side: Side::Sell,
                intent: OrderIntent::SellLong,
                price: Q::from_u64_ratio(Sign::Pos, 46, PosMag::from_u64(100).unwrap()),
                qty: Q::from_u64(10),
                fee: Q::zero(),
            }];
            ledger.observe_step(&folded.view, &make_step(i * 2 + 2, sell_events));
        }
        assert_eq!(ledger.sleeves[&Sleeve::LipQuoting].trials, 20);
        assert!(ledger.is_active(Sleeve::LipQuoting));

        // 2. Adversarial control: 38 losing 50c fills on CryptoUpstream that settle at 0
        //    (-0.50 unit-notional return each) halt only CryptoUpstream
        //    while leaving LipQuoting healthy!
        for i in 0..38u64 {
            // The forecast is on cost, so the notional shortfall is 0.525.
            // The mixture reaches 669.93 after 37, 825.12 after 38.
            assert!(ledger.is_active(Sleeve::CryptoUpstream));
            let listing = Agreement::of(Name::of(b"kalshi", format!("LOSE-{i}").as_bytes()));
            let cid = format!("cid-lose-{i}");
            let oid = format!("oid-lose-{i}");
            ledger.register_order(SleeveOrderRecord {
                client_order_id: cid.clone(),
                sleeve: Sleeve::CryptoUpstream,
                origin: "kalshi".to_owned(),
                account: "acct".into(),
                listing: scoped_key(listing.id()),
                is_short_leg: false,
                is_buy: true,
                complement_scale: Some(1.0),
                remaining_qty: 5.0,
                limit: 0.50,
                predicted_return: 0.05,
            });
            let buy_ev = vec![
                Event::OrderState {
                    origin: "kalshi".to_owned(),
                    account: "acct".to_owned(),
                    asset: usd.clone(),
                    listing: listing.clone(),
                    order_id: oid.clone(),
                    client_order_id: cid,
                    side: Side::Buy,
                    intent: OrderIntent::BuyLong,
                    limit: Q::from_u64_ratio(Sign::Pos, 50, PosMag::from_u64(100).unwrap()),
                    qty: Q::from_u64(5),
                    filled: Some(Q::from_u64(5)),
                    terminal: true,
                    status: "filled".to_owned(),
                },
                Event::Fill {
                    origin: "kalshi".to_owned(),
                    account: "acct".to_owned(),
                    asset: usd.clone(),
                    listing: listing.clone(),
                    order_id: oid,
                    trade_id: format!("t-lose-{i}"),
                    side: Side::Buy,
                    intent: OrderIntent::BuyLong,
                    price: Q::from_u64_ratio(Sign::Pos, 50, PosMag::from_u64(100).unwrap()),
                    qty: Q::from_u64(5),
                    fee: Q::zero(),
                },
            ];
            ledger.observe_step(&folded.view, &make_step(100 + i * 2, buy_ev));
            let det = Event::Determination {
                listing: listing.clone(),
                value: Q::zero(),
                unit: UnitSpec::of(Dimension::Ratio, Denominator::One, PosQ::one()),
                basis: None,
                label: "no".to_owned(),
                preliminary: false,
                stated_underlying: None,
            };
            let stamp = Stamp {
                wall_ns: 1_700_000_000_000_000_000 + (101 + i * 2) * 1_000_000_000,
                monotonic_ns: (101 + i * 2) * 1_000_000_000,
            };
            folded.apply(101 + i * 2, stamp, &det);
            ledger.observe_step(&folded.view, &make_step(101 + i * 2, vec![det]));
        }
        assert!(!ledger.is_active(Sleeve::CryptoUpstream));
        assert!(ledger.is_active(Sleeve::LipQuoting));
        assert!(ledger.open_lots.is_empty());
    }

    fn quote(is_short_leg: bool) -> SleeveOrderRecord {
        let listing = Agreement::of(Name::of(b"claim", b"combo"));
        SleeveOrderRecord {
            client_order_id: "quote".into(),
            origin: "test".into(),
            account: "account".into(),
            listing: scoped_key(listing.id()),
            sleeve: Sleeve::MveRfq,
            is_short_leg,
            is_buy: true,
            remaining_qty: 2.0,
            limit: 1.0,
            predicted_return: if is_short_leg { 0.5 } else { 0.25 },
            complement_scale: Some(2.0),
        }
    }

    fn stage(orders: &[AttributedOrder], clients: &[&str]) -> Receipt {
        let clients = clients.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        let owner = intake::execution::PolicyOwner { tape: [1; 32], epoch: 0, run: 1 };
        let mut acts = Vec::new();
        let mut grants = Vec::new();
        for (column, client) in clients.iter().enumerate() {
            let sides = orders.iter().filter(|o| &o.leg.client_order_id == client).collect::<Vec<_>>();
            let kind = if sides.len() == 2 { "RfqQuote" } else { "Take" };
            let pin = sides.first().map(|o| (&o.leg.origin, &o.leg.listing));
            acts.push(serde_json::json!({"kind":kind, "column":column}));
            grants.push(serde_json::json!({"client_order_id":client,"alternative":column,"pin":pin}));
        }
        let payload = serde_json::to_vec(&serde_json::json!({
            "orders": clients, "order_attribution": orders, "acts": acts, "authorizations": grants,
            "issuance": intake::execution::Issuance {
                cursor: intake::execution::PolicyCursor::new(owner), content: [1;32],
            }
        })).unwrap();
        Receipt::of(&tape::record::Record::EconomicDecision {
            cut: tape::record::Seq(1), schema: tape::record::ECONOMIC_INLINE_SCHEMA, payload,
        })
    }

    fn activate(ledger: &mut SleeveLedger, ready: &[&str], failed: &[&str]) -> Result<(), String> {
        use intake::execution::GrantReady;
        let staged = ledger.staged_scopes.values().next_back().unwrap();
        let through = staged.seq + 1;
        let grant = GrantReady {
            seq: staged.seq,
            through,
            binding: staged.binding.clone(),
            orders: u64::try_from(ready.len() + failed.len()).unwrap(),
            ready: ready.iter().map(|s| s.to_string()).collect(),
            failed: failed.iter().map(|s| (s.to_string(), "withdrawn".to_owned())).collect(),
        };
        ledger.observe_receipt(&Receipt::of(&grant.activation()?), through, Some((0, 1)))
    }

    fn publish(ledger: &mut SleeveLedger, orders: &[SleeveOrderRecord]) -> Result<(), String> {
        let sides = orders.iter().map(|order| AttributedOrder {
            leg: order.clone(), forecast: None,
        }).collect::<Vec<_>>();
        ledger.observe_receipt(&stage(&sides, &["quote"]), 1, Some((0, 1)))?;
        activate(ledger, &["quote"], &[])
    }

    #[test]
    fn retention_tracks_activated_sides_and_spending_while_another_policy_is_staged() {
        let mut ledger = SleeveLedger::new();
        ledger.sleeves.entry(Sleeve::LipQuoting).or_default().halted = true;
        let old = AttributedOrder { leg: quote(false), forecast: None };
        let mut failed = old.clone();
        failed.leg.client_order_id = "failed".into();
        failed.leg.sleeve = Sleeve::LipQuoting;
        ledger.observe_receipt(&stage(&[old.clone(), failed.clone()], &["quote", "failed"]), 1, Some((0, 1))).unwrap();
        assert!(ledger.retained_policy().is_none());
        activate(&mut ledger, &["quote"], &["failed"]).unwrap();
        assert_eq!(ledger.retained_policy(), Some((1, vec!["quote"])));
        let mut next = failed;
        next.leg.client_order_id = "next".into();
        let mut unsafe_stage = ledger.clone();
        unsafe_stage.observe_receipt(&stage(&[next.clone()], &["next"]), 3, Some((0, 1))).unwrap();
        assert!(unsafe_stage.retained_policy().is_none());
        activate(&mut unsafe_stage, &["next"], &[]).unwrap();
        assert!(unsafe_stage.retained_policy().is_none());
        next.leg.sleeve = Sleeve::CryptoUpstream;
        ledger.observe_receipt(&stage(&[next], &["next"]), 3, Some((0, 1))).unwrap();
        ledger.observe_receipt(&Receipt::RetainedDecision, 4, Some((0, 1))).unwrap();
        assert!(activate(&mut ledger, &["wrong"], &[]).is_err());
        assert_eq!(ledger.retained_policy(), Some((1, vec!["quote"])));
        let mut restored: SleeveLedger = serde_json::from_slice(&serde_json::to_vec(&ledger).unwrap()).unwrap();
        assert_eq!(restored.digest(), ledger.digest());
        restored.observe_step(&View::default(), &submit("account", Some(OrderIntent::BuyLong)));
        assert_eq!(restored.pending_orders["quote"].sleeve, Sleeve::MveRfq);
        assert!(restored.retained_policy().is_none());
        activate(&mut restored, &["next"], &[]).unwrap();
        assert_eq!(restored.retained_policy(), Some((3, vec!["next"])));
        restored.sleeves.entry(Sleeve::CryptoUpstream).or_default().halted = true;
        assert!(restored.retained_policy().is_none());
        assert_eq!(restored.pending_orders["quote"].sleeve, Sleeve::MveRfq);
        ledger.observe_receipt(&stage(&[], &["unclassified"]), 5, Some((0, 1))).unwrap();
        activate(&mut ledger, &["unclassified"], &[]).unwrap();
        assert!(ledger.retained_policy().is_none());
        ledger.observe_receipt(&stage(&[old], &["quote"]), 7, Some((0, 1))).unwrap();
        ledger.observe_receipt(&Receipt::EconomicDecision, 8, Some((0, 1))).unwrap();
        assert!(ledger.staged_scopes.is_empty() && ledger.staged.is_none() && ledger.serving.is_none());
    }

    #[test]
    fn serving_membership_survives_partial_spend_restart_and_rejects_foreign_activation() {
        use intake::execution::GrantReady;
        use tape::record::{Direction, Record};
        use view::encoding::{decode_all, Encoded};
        let mut ledger = SleeveLedger::new();
        ledger.sleeves.entry(Sleeve::LipQuoting).or_default().halted = true;
        let old = AttributedOrder { leg: quote(false), forecast: None };
        let mut other = old.clone();
        other.leg.client_order_id = "other".into();
        let stage = stage(&[old, other], &["quote", "other"]);
        let through_ring = |receipt: &Receipt| {
            let mut bytes = Vec::new();
            receipt.encode(&mut bytes);
            let decoded = decode_all::<Receipt>(&bytes).unwrap();
            assert_eq!(&decoded, receipt);
            decoded
        };
        let run = Some((0, 1));
        ledger.observe_receipt(&through_ring(&stage), 1, run).unwrap();
        let grant = GrantReady {
            binding: ledger.staged_scopes.values().next_back().unwrap().binding.clone(), seq: 1, through: 2, orders: 2,
            ready: vec!["quote".into(), "other".into()], failed: BTreeMap::new(),
        };
        let snapshot = ledger.clone();
        for i in 0..6 {
            let mut altered = grant.activation().unwrap();
            let Record::Frame { origin, channel, stream_id, account, direction, kind, .. } = &mut altered else { unreachable!() };
            match i {
                0 => origin.push('x'),
                1 => channel.push('x'),
                2 => *stream_id += 1,
                3 => account.push('x'),
                4 => *direction = Direction::Out,
                5 => *kind += 1,
                _ => unreachable!(),
            }
            assert!(!matches!(Receipt::of(&altered), Receipt::GrantActivation { .. }));
        }
        let receipt = through_ring(&Receipt::of(&grant.activation().unwrap()));
        assert!(ledger.observe_receipt(&receipt, 2, Some((0, 2))).is_err());
        assert!(ledger.observe_receipt(&receipt, 1, run).is_err());
        let mut altered = grant.clone();
        altered.binding.policy.digest[0] ^= 1;
        assert!(ledger.observe_receipt(&Receipt::of(&altered.activation().unwrap()), 2, run).is_err());
        assert_eq!(ledger, snapshot);
        ledger.observe_receipt(&receipt, 2, run).unwrap();
        assert!(ledger.observe_receipt(&receipt, 3, run).is_err());
        assert_eq!(ledger.retained_policy(), Some((1, vec!["other", "quote"])));
        ledger.observe_step(&View::default(), &submit("account", Some(OrderIntent::BuyLong)));
        ledger.observe_receipt(&Receipt::RetainedDecision, 4, run).unwrap();
        let mut restored: SleeveLedger = serde_json::from_slice(&serde_json::to_vec(&ledger).unwrap()).unwrap();
        assert_eq!(restored.digest(), ledger.digest());
        assert_eq!(restored.retained_policy(), Some((1, vec!["other"])));
        assert_eq!(restored.pending_orders["quote"].sleeve, Sleeve::MveRfq);
        let malformed = Receipt::of(&Record::EconomicDecision {
            cut: tape::record::Seq(4), schema: tape::record::ECONOMIC_INLINE_SCHEMA,
            payload: br#"{"orders":["broken"]}"#.to_vec(),
        });
        assert!(restored.observe_receipt(&malformed, 5, run).is_err());
        assert_eq!(ledger, restored);
        let archived = tape::record::EconomicBlobRef { sha256: [3; 32], bytes: 100 };
        let archived = Receipt::of(&Record::EconomicDecision {
            cut: tape::record::Seq(4), schema: tape::record::ECONOMIC_BLOB_SCHEMA, payload: archived.encode(),
        });
        restored.observe_receipt(&archived, 6, run).unwrap();
        assert!(restored.retained_policy().is_none());
        assert_eq!(restored.pending_orders["quote"].sleeve, Sleeve::MveRfq);
    }

    #[test]
    fn retention_checks_the_other_rfq_exercise_and_incomplete_successors() {
        let mut ledger = SleeveLedger::new();
        ledger.sleeves.entry(Sleeve::LipQuoting).or_default().halted = true;
        let mut second = quote(true);
        second.sleeve = Sleeve::LipQuoting;
        publish(&mut ledger, &[quote(false), second]).unwrap();
        assert!(ledger.retained_policy().is_none());
        publish(&mut ledger, &[quote(false), quote(true)]).unwrap();
        assert_eq!(ledger.retained_policy(), Some((1, vec!["quote"])));
        let incomplete = stage(&[], &["missing"]);
        ledger.observe_receipt(&incomplete, 3, Some((0, 1))).unwrap();
        assert!(ledger.retained_policy().is_none());
    }

    fn submit(account: &str, intent: Option<OrderIntent>) -> intake::FoldOutcome {
        make_step(1, vec![Event::OrderSubmitted {
            origin: "test".into(),
            account: account.into(),
            asset: Asset::of(Name::of(b"iso4217", b"USD")),
            client_order_id: "quote".into(),
            worst_debit: Q::from_u64(2),
            worst_loss: Q::from_u64(2),
            order_intent: intent,
            listing: Some(Agreement::of(Name::of(b"claim", b"combo"))),
            body_sha256: None,
            body_bytes: 0,
            governing_term_sources: Vec::new(),
        }])
    }

    #[test]
    fn recovery_waits_for_keeper_coverage_and_retracts_after_restart() {
        use exact::name::Source;
        use view::{AccountFact, PositionFact, RetainedSourceDocument};

        let mut folded = view::Folded::default();
        let mut ledger = SleeveLedger::new();
        let apply = |ledger: &mut SleeveLedger, folded: &mut view::Folded, step: intake::FoldOutcome| {
            for event in &step.events {
                folded.apply(step.cut, step.stamp, event);
            }
            ledger.observe_step(&folded.view, &step);
        };
        let source = RetainedSourceDocument::from_bytes(
            Source::of(Name::of(b"test", b"statement")), b"cash and positions".to_vec(),
        );
        let version = source.version().clone();
        let asset = Asset::of(Name::of(b"iso4217", b"USD"));
        let statement = || vec![
            Event::AccountEvidence {
                origin: "test".into(), account: "account".into(), asset: asset.clone(),
                fact: AccountFact::AttestationSource { source: version.clone() },
            },
            Event::PositionEvidence {
                origin: "test".into(), account: "account".into(),
                fact: PositionFact::Inventory { attestations: vec![] },
            },
            Event::BalanceAttested {
                origin: "test".into(), account: "account".into(), asset: asset.clone(),
                total_cash: Some(Q::from_u64(5)), available: Some(Q::from_u64(5)),
                hold: Some(Q::zero()), net_liquidation: None, as_of: None,
                includes: None, params: vec![],
            },
        ];
        let mut opening = vec![Event::WordStated { acting: vec!["test".into()] }, source.into_event()];
        opening.extend(statement());
        apply(&mut ledger, &mut folded, make_step(0, opening));
        let attribution = ForecastAttribution {
            cut: 0, digest: "recorded-control".into(), revision: "v".into(), comparison_id: "v/0".into(),
            issued_monotonic_ns: 1, valid_until_ns: Some(2_000_000_000),
            branch: Some(0), same_law_log_growth_lower: Some("1/100".into()),
            modeled_discounted_net_lower_usd: None,
        };
        let order = AttributedOrder { leg: quote(false), forecast: Some(attribution.clone()) };
        ledger.observe_receipt(&stage(std::slice::from_ref(&order), &["quote"]), 1, Some((0, 1))).unwrap();
        activate(&mut ledger, &["quote"], &[]).unwrap();
        let conflict = AttributedOrder { leg: quote(true), forecast: None };
        assert!(ledger.observe_receipt(&stage(&[order, conflict], &["quote"]), 3, Some((0, 1))).is_err());
        ledger = serde_json::from_slice(&serde_json::to_vec(&ledger).unwrap()).unwrap();
        let mut order = submit("account", Some(OrderIntent::BuyLong));
        if let Event::OrderSubmitted { body_sha256, .. } = &mut order.events[0] {
            *body_sha256 = Some(view::source::sha256_digest(b"order"));
        }
        apply(&mut ledger, &mut folded, order);
        let key = ("test".into(), "account".into(), "quote".into());
        folded.view.record_order_limit(key, 1, Q::from_u64(2), Q::one()).unwrap();
        let terminal = |filled| Event::OrderState {
            origin: "test".into(), account: "account".into(), asset: asset.clone(),
            listing: Agreement::of(Name::of(b"claim", b"combo")),
            client_order_id: "quote".into(), order_id: "native".into(),
            side: Side::Buy, intent: OrderIntent::BuyLong, limit: Q::one(),
            qty: Q::from_u64(2), filled: Some(filled), terminal: true, status: "canceled".into(),
        };
        apply(&mut ledger, &mut folded, make_step(2, vec![terminal(Q::zero())]));
        assert!(ledger.realized_cash(&folded.view).is_empty());
        ledger = serde_json::from_slice(&serde_json::to_vec(&ledger).unwrap()).unwrap();
        apply(&mut ledger, &mut folded, make_step(4, statement()));
        let rows = ledger.realized_cash(&folded.view);
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0]["clients"][0]["tau_wall_ns"], 3_000_000_000_u64);
        assert_eq!(rows[0]["clients"][0]["sleeves"][0], "mve_rfq");
        assert_eq!(rows[0]["forecast_comparisons"]["v/0"], serde_json::json!(attribution));
        assert_eq!(rows[0]["net_native"], intake::order_wire::format_ratio(&Q::zero()));
        folded.view.record_decision_receipt(5, 5);
        assert!(ledger.realized_cash(&folded.view).is_empty());
        apply(&mut ledger, &mut folded, make_step(5, vec![terminal(Q::one())]));
        let corrected = ledger.realized_cash(&folded.view);
        assert_eq!(corrected[0]["retracted_at"], 5);
        assert!(corrected[0]["net_native"].is_null());
        assert!(corrected[0]["clients"][0]["tau_wall_ns"].is_null());
        assert_eq!(corrected[0]["forecast_comparisons"]["v/0"], serde_json::json!(attribution));
    }

    #[test]
    fn either_quote_side_survives_restart_until_first_fill() {
        let listing = Agreement::of(Name::of(b"claim", b"combo"));
        let mut ledger = SleeveLedger::new();
        let legs = [quote(false), quote(true)];
        let mut invalid = quote(true);
        invalid.complement_scale = None;
        assert!(publish(&mut ledger, &[invalid]).is_err());
        let view = View::default();
        let intent = submit("account", None);
        publish(&mut ledger, &legs).unwrap();
        assert_eq!(ledger.pending_sides().count(), 0);
        let mut unchanged = ledger.clone();
        unchanged.observe_receipt(&Receipt::Word, 3, Some((0, 1))).unwrap();
        assert!(std::sync::Arc::ptr_eq(&ledger.0, &unchanged.0));
        let committed = ledger.digest();
        assert_eq!(unchanged.0.digest.get(), Some(&committed));
        assert_eq!(serde_json::to_vec(&ledger).unwrap(), serde_json::to_vec(&*ledger).unwrap());
        let mut superseded = ledger.clone();
        superseded.observe_receipt(&Receipt::EconomicDecision, 4, Some((0, 1))).unwrap();
        assert!(superseded.0.digest.get().is_none());
        assert_ne!(superseded.digest(), committed);
        assert_eq!(ledger.digest(), committed);
        superseded.observe_step(&view, &intent);
        assert_eq!(superseded, SleeveLedger::new());
        ledger.observe_step(&view, &submit("other", None));
        assert!(ledger.pending_orders.is_empty());
        ledger = serde_json::from_slice(&serde_json::to_vec(&ledger).unwrap()).unwrap();
        ledger.observe_step(&view, &intent);
        ledger.observe_receipt(&Receipt::EconomicDecision, 4, Some((0, 1))).unwrap();
        assert_eq!(ledger.pending_sides().count(), 2);

        let encoded = serde_json::to_vec(&ledger).unwrap();
        for intent in [OrderIntent::BuyLong, OrderIntent::BuyShort] {
            let mut restored: SleeveLedger = serde_json::from_slice(&encoded).unwrap();
            assert_eq!(restored.digest(), ledger.digest());
            restored.observe_fill("test", "account", &listing, "quote", "fill",
                intent, &Q::one(), &Q::one(), &Q::zero());
            let pending = &restored.pending_orders["quote"];
            assert_eq!(restored.pending_sides().count(), 1);
            assert_eq!(pending.is_short_leg, intent.is_short_leg());
            assert_eq!(pending.remaining_qty, 1.0);
            let lot = &restored.open_lots.values().next().unwrap()[0];
            assert_eq!(lot.sleeve, Sleeve::MveRfq);
            assert_eq!(lot.predicted_return, pending.predicted_return);
        }
    }

    #[test]
    fn refused_or_unconfirmed_quotes_never_inflate_lip_reward_exposure() {
        let view = View::default();
        let mut lip = quote(false);
        lip.sleeve = Sleeve::LipQuoting;
        let mut submitted = SleeveLedger::new();
        publish(&mut submitted, &[lip]).unwrap();
        let dispatch = |account: &str, outcome| make_step(2, vec![Event::OrderDispatched {
            origin: "test".into(),
            account: account.into(),
            client_order_id: "quote".into(),
            outcome,
        }]);
        use view::DispatchOutcome::{Accepted, PreSendRefused, VenueRejected, WireUncertain};
        submitted.observe_step(&view, &submit("account", Some(OrderIntent::BuyShort)));
        assert!(submitted.pending_orders.is_empty());
        submitted.observe_step(&view, &submit("account", Some(OrderIntent::BuyLong)));
        submitted.observe_step(&view, &dispatch("other", PreSendRefused));
        submitted.observe_step(&view, &dispatch("account", WireUncertain));
        assert_eq!(submitted.pending_orders.len(), 1);
        assert!(submitted.lip_risk_by_origin.is_empty());
        for outcome in [PreSendRefused, VenueRejected] {
            let mut refused = submitted.clone();
            refused.observe_step(&view, &dispatch("account", outcome));
            assert_eq!(refused, SleeveLedger::new());
        }
        submitted.observe_step(&view, &dispatch("account", Accepted));
        submitted = serde_json::from_slice(&serde_json::to_vec(&submitted).unwrap()).unwrap();
        submitted.observe_step(&view, &dispatch("account", Accepted));
        assert_eq!(submitted.lip_risk_by_origin[&("test".into(), "account".into())], (2.0, 0.25));
    }

    #[test]
    fn non_unit_short_unwind_and_restart_use_the_declared_complement() {
        let mut ledger = SleeveLedger::new();
        let key = (b"claim".to_vec(), b"graded".to_vec());
        let sale = |buy: bool| SleeveOrderRecord {
            client_order_id: if buy { "open".into() } else { "close".into() },
            origin: "test".into(),
            account: "account".into(),
            listing: key.clone(),
            sleeve: Sleeve::SpreadMm,
            is_short_leg: true,
            is_buy: buy,
            remaining_qty: 1.0,
            limit: 1.0,
            predicted_return: 0.0,
            complement_scale: Some(2.0),
        };
        ledger.register_order(sale(true));
        ledger.register_order(sale(false));
        let agreement = Agreement::of(Name::of(&key.0, &key.1));
        let half = Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(2).unwrap());
        let rebate = Q::from_u64_ratio(Sign::Neg, 1, PosMag::from_u64(8).unwrap());
        ledger.observe_fill(
            "test",
            "account",
            &agreement,
            "open",
            "entry",
            OrderIntent::BuyShort,
            &Q::one(),
            &Q::one(),
            &Q::zero(),
        );
        let encoded = serde_json::to_vec(&ledger).unwrap();
        let mut restored: SleeveLedger = serde_json::from_slice(&encoded).unwrap();
        assert_eq!(ledger.digest(), restored.digest());
        let lot = &restored.open_lots.values().next().unwrap()[0];
        assert_eq!(lot.complement_scale, Some(2.0));
        assert_eq!(lot.cost_usd, 1.0);
        for _ in 0..2 {
            restored.observe_fill(
                "test",
                "account",
                &agreement,
                "close",
                "sale",
                OrderIntent::SellShort,
                &half,
                &Q::one(),
                &rebate,
            );
        }
        assert!(restored.open_lots.is_empty());
        let stats = &restored.sleeves[&Sleeve::SpreadMm];
        assert_eq!(stats.trials, 1);
        // (1.50 sale + 0.125 rebate - 1.00 cost) / 2.00 face.
        assert_eq!(stats.sum_realized_return, 0.3125);
    }

    #[test]
    fn tail_binary_calibrated_sleeve_does_not_falsely_halt() {
        // Profitable calibrated $0.02 tail binary: true win prob = 2.5% (+0.005 unit-notional EV),
        // wins 1 out of every 40 trades (+0.98 unit return) and loses 39 out of 40 (-0.02 unit return).
        // Must NEVER falsely halt over 1,000 episodes!
        let mut ledger = SleeveLedger::new();
        for i in 0..1_000u64 {
            let realized_unit = if i % 40 == 39 { 0.98 } else { -0.02 };
            ledger.observe_episode(Sleeve::LipQuoting, 0.005, realized_unit);
        }
        assert!(
            ledger.is_active(Sleeve::LipQuoting),
            "calibrated profitable 2c tail binary must NEVER falsely halt!"
        );
        assert_eq!(ledger.sleeves[&Sleeve::LipQuoting].trials, 1_000);
    }

    #[test]
    fn concurrent_scoped_decisions_roundtrip_without_form_change_and_activate_independently() {
        use intake::execution::{GrantReady, Issuance, PolicyCursor, PolicyOwner};
        use view::encoding::{decode_all, Encoded};

        let owner = PolicyOwner { tape: [1; 32], epoch: 0, run: 1 };
        let mk_receipt = |scope: &str, client: &str, mut order: SleeveOrderRecord| {
            order.client_order_id = client.into();
            order.origin = scope.into();
            let attributed = AttributedOrder { leg: order, forecast: None };
            let payload = serde_json::to_vec(&serde_json::json!({
                "orders": [client],
                "acts": [{"column": 0, "kind": "passive_quote"}],
                "authorizations": [{"client_order_id": client, "alternative": 0, "pin": null}],
                "order_attribution": [attributed],
                "issuance": Issuance {
                    cursor: PolicyCursor::for_scope(owner.clone(), scope),
                    content: [1; 32],
                },
            }))
            .unwrap();
            let r = Receipt::of(&tape::record::Record::EconomicDecision {
                cut: tape::record::Seq(1),
                schema: tape::record::ECONOMIC_INLINE_SCHEMA,
                payload,
            });
            let mut bytes = Vec::new();
            r.encode(&mut bytes);
            let decoded = decode_all::<Receipt>(&bytes).unwrap();
            assert_eq!(decoded, r, "scoped receipt must roundtrip identically via 3-field PolicyCursor form");
            decoded
        };

        let mut ledger = SleeveLedger::new();
        let r_k = mk_receipt("kalshi", "k-1", quote(false));
        let r_p = mk_receipt("polymarket-us", "p-1", quote(false));
        ledger.observe_receipt(&r_k, 1, Some((0, 1))).unwrap();
        ledger.observe_receipt(&r_p, 2, Some((0, 1))).unwrap();
        assert_eq!(ledger.staged_scopes.len(), 2, "both disjoint scopes stay concurrently staged");

        // Activate PMUS (seq 2) BEFORE Kalshi (seq 1) — both succeed and stay in `policy`.
        let p_binding = ledger.staged_scopes[&2].binding.clone();
        let k_binding = ledger.staged_scopes[&1].binding.clone();
        assert_ne!(p_binding.policy.scope, k_binding.policy.scope);
        let p_ack = GrantReady {
            binding: p_binding, seq: 2, through: 3, orders: 1,
            ready: vec!["p-1".into()], failed: BTreeMap::new(),
        };
        ledger.observe_receipt(&Receipt::of(&p_ack.activation().unwrap()), 3, Some((0, 1))).unwrap();
        let k_ack = GrantReady {
            binding: k_binding, seq: 1, through: 4, orders: 1,
            ready: vec!["k-1".into()], failed: BTreeMap::new(),
        };
        ledger.observe_receipt(&Receipt::of(&k_ack.activation().unwrap()), 4, Some((0, 1))).unwrap();
        assert!(ledger.policy.contains_key("p-1") && ledger.policy.contains_key("k-1"));
        assert!(ledger.staged_scopes.is_empty());
    }
}
