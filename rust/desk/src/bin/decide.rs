//! `decide`: the desk's decision process.
//!
//! `decide live --ring RING --tape TAPE --report FILE`
//! `decide shadow --tape TAPE --report FILE [--from RECORD] [--until RECORD] [--cuts CUT,...]`
//! `decide replay --tape TAPE`
//!
//! Live valuation reads the catalog publication paired with its receipt
//! prefix, the current independent market read and the funded ledger. Only
//! replay and tape-order shadow rebuild System One. Replay checks each issued
//! decision in receipt and WAL order, including multiple reads at one cut.
//!
//! Keep the observed equity series out of valuation. Only binding resource
//! constraints with checked prices can enter the opportunity cost of capital.

use desk::markout::{latency::{RoundTrips, Routes}, Fold as Markout};
use desk::outcome::menu::{BookIndex, MENU_VERSION, PricingSnapshot, Projector};
use desk::outcome::{
    credal::{source_risk, CredalSet},
    fills::{FillEvidence, Fills},
    joint::{orders, Column, Decision, Joint, Priced, Source, Tier},
    menu::{ActKind, Scoped},
    observation::{q_f64, Fixings, Forecast, Head as ObservationHead},
    reward::Rewards,
    sleeve::{Sleeve, SleeveLedger, SleeveOrderRecord},
    world::BankrollState,
};
use exact::{
    logarithm::log_interval,
    name::{Agreement, Scoped as Name},
    num::{PosMag, PosQ, Sign, Q},
    opt::Opt,
    schema::Side,
};
use intake::{
    bus::{join::{Follower, Heads, Replica}, Followed},
    forecast::number as parse_ratio,
    order_wire::format_ratio,
    Fold as Intake,
};
use reading::outcome::Compiler;
use reading::semantic::{
    egraph::LoweredJointRelation,
    live::TermClock,
    publication::{Delta, Totals},
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    fs::File,
    io::{BufWriter, Write},
    path::{Path, PathBuf},
    process::ExitCode,
    sync::{Arc, Condvar, Mutex},
    time::{Duration, Instant},
};
use tape::{
    record::{Record, ECONOMIC_INLINE_SCHEMA},
    store::TapeReader,
    submission::Submitter,
};
use view::{
    encoding::Encoded, scoped_key, Act, DecisionRef, Folded, GuardSource, Key, OrderRequest,
    QuoteGuard, View,
};

use desk::outcome::forecast::{reader as zstar, Disputes, Finals};
#[path = "decide/amounts.rs"]
mod amounts;
#[path = "decide/attachment.rs"]
mod attachment;
#[path = "decide/empirical.rs"]
mod empirical;
#[path = "decide/conditional.rs"]
mod conditional;
#[path = "decide/handoff.rs"]
mod handoff;
#[path = "decide/inputs.rs"]
mod inputs;
#[path = "decide/jump.rs"]
mod jump;
#[path = "decide/market.rs"]
mod market;
#[path = "decide/prediction.rs"]
pub mod prediction;
#[path = "decide/pulse.rs"]
mod pulse;
#[path = "decide/reaction.rs"]
mod reaction;
#[path = "decide/semantics.rs"]
mod semantics;
use semantics::{Change, Changes, Meaning};

/// Match `capture`'s multi-threaded allocator so `decide live`'s 3 threads (Ring-Tip, Decider,
/// Tally) free across threads without glibc arena retention (~40% lower RSS on live tapes).
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

const USAGE: &str = "decide wait --ring RING\ndecide live --ring RING --tape TAPE --report FILE [--standby SOCKET] [--state FILE] [--zstar-reads FILE [--zstar-design FILE]]\n\
                     decide shadow --tape TAPE --report FILE [--from RECORD] [--until RECORD] [--cuts CUT,...] [--state FILE] [--zstar-reads FILE [--zstar-design FILE]]\n\
                     decide learn --tape TAPE --state-out FILE [--state FILE] [--until RECORD]\n\
                     decide replay --tape TAPE [--state FILE]";

/// The numeraire the bankroll is counted in.
fn numeraire() -> Key {
    // classified(owner_directive): the desk's bankroll is counted in US dollars
    scoped_key(exact::name::Asset::of(Name::of(b"asset", b"USD")).id())
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn current_rss_mib() -> u64 {
    let Ok(status) = std::fs::read_to_string("/proc/self/status") else {
        return 0;
    };
    for line in status.lines() {
        if let Some(("VmRSS", rest)) = line.split_once(':') {
            if let Some(token) = rest.split_whitespace().next() {
                if let Ok(kb) = token.parse::<u64>() {
                    // classified(wire_fact): KiB in one MiB
                    return kb / 1024;
                }
            }
        }
    }
    0
}

/// Observed balances at cost. These can move when external capital
/// arrives or leaves. The keeper's reconciled postings score trading.
type AccountEquity = BTreeMap<(String, String), Q>;

#[derive(Clone, Default)]
struct Ledger {
    opening: AccountEquity,
    first_ns: Option<Q>,
}

fn keeper_evidence(view: &View, ledger: &view::AccountLedger) -> Value {
    use exact::certificate::Verdict;
    use view::PoolCause;

    let status = |check| match check {
        Verdict::Established { .. } => json!("established"),
        Verdict::Rejected { reason } => json!({"rejected": view::names::reject_reason(reason)}),
        Verdict::Refuted { kind, violation, .. } => json!({
            "refuted": view::names::witness_kind(kind),
            "violation": ratio(&violation),
        }),
    };
    let (origin, account, asset) = (&ledger.origin, &ledger.account, &ledger.asset);
    let coverage = view.keeper_coverage(origin, account, asset);
    let opening = view.opening(ledger);
    let cause = match view.pool_cause(origin, account, asset) {
        None => Value::Null,
        Some(PoolCause::NoStatement) => json!("missing statement"),
        Some(PoolCause::PhysicalDelivery(reason)) => json!({"delivery": reason}),
        Some(PoolCause::Conflict) => json!("conflicting ledger records"),
        Some(PoolCause::NoCustody) => json!("no custody word"),
        Some(PoolCause::NoOpening { statements, unplaced }) => {
            json!({"no_opening": {"statements": statements, "unplaced": unplaced.len()}})
        }
        Some(PoolCause::OpeningSourceMissing { opening }) => json!({"missing_source_at": opening}),
        Some(PoolCause::Unexplained(gap)) => json!({"cash": {
            "cut": gap.cut, "expected": ratio(&gap.expected),
            "stated": ratio(&gap.stated), "difference": ratio(&gap.difference),
        }}),
        Some(PoolCause::DuplicateApplication) => json!("duplicate posting"),
        Some(PoolCause::Posting { id, amount }) => json!({
            "posting_sha256": hex(&Sha256::digest(id.as_bytes())),
            "amount": ratio(&amount),
        }),
        Some(PoolCause::SettlementUnapplied) => json!("unapplied settlement"),
        Some(PoolCause::Positions) => json!("positions"),
    };
    json!({
        "coverage": {
            "total": coverage.total, "available": coverage.available,
            "hold": coverage.hold, "inventory": coverage.inventory,
            "net_liquidation": coverage.net_liquidation,
        },
        "opening_cut": opening,
        "opening_amount": opening.and_then(|cut| ledger.cash_attestations.get(&cut))
            .map(|statement| ratio(&statement.total_cash)),
        "opening_cash": status(view.check_opening_cash(ledger)),
        "conservation": status(view.check_pool_conservation(origin, account, asset)),
        "cause": cause,
    })
}

/// Account-level keeper evidence stays out of the predictive inputs.
/// Preserve native units and identify the exact cut of each attestation.
fn ledger_report(view: &View, bankroll: &BankrollState) -> Result<Vec<Value>, String> {
    let pools: BTreeMap<_, _> = bankroll.pools.iter().enumerate()
        .map(|(index, pool)| (pool.key(), (index, pool))).collect();
    let mut entries = Vec::with_capacity(view.accounts().len());
    for (key, ledger) in view.accounts() {
        let mut entry = json!({
            "origin": ledger.origin,
            "account_sha256": hex(&Sha256::digest(ledger.account.as_bytes())),
            "asset": String::from_utf8_lossy(&key.2.1),
            "asset_key_hex": [hex(&key.2.0), hex(&key.2.1)],
            "attested_cash": ledger.attested_total_cash.as_ref().map(ratio),
            "cash_cut": ledger.attested_cut,
            "attested_available": ledger.attested_available.as_ref().map(ratio),
            "available_cut": ledger.available_cut,
            "attested_hold": ledger.attested_hold.as_ref().map(ratio),
            "hold_cut": ledger.hold_cut,
            "keeper": keeper_evidence(view, ledger),
        });
        match (pools.get(key), bankroll.excluded.get(key)) {
            (Some((i, pool)), None) => {
                entry["pool"] = json!(i);
                entry["buying_power"] = json!(ratio(&pool.available_cash));
                entry["owned_liquid"] = json!(ratio(&bankroll.owned_cash(pool, &Q::zero())));
                entry["numeraire_rate"] = json!(ratio(&pool.numeraire_rate));
            }
            (None, Some(reason)) => entry["exclusion"] = json!(reason),
            _ => return Err("keeper coordinate has no unique funding verdict".into()),
        }
        entries.push(entry);
    }
    Ok(entries)
}

fn account_equity(view: &View, bankroll: &BankrollState) -> AccountEquity {
    let mut eq: BTreeMap<(String, String), Q> = BTreeMap::new();
    for pool in &bankroll.pools {
        let restored = view.reserved_debit(&pool.key());
        let cash = bankroll.owned_cash(pool, &restored).mul(&pool.numeraire_rate);
        let entry = eq
            .entry((pool.origin.clone(), pool.account.clone()))
            .or_insert_with(Q::zero);
        *entry = entry.add(&cash);
    }
    for held in &bankroll.holdings {
        if held.principal_basis.is_positive() {
            let entry = eq
                .entry((held.origin.clone(), held.account.clone()))
                .or_insert_with(Q::zero);
            *entry = entry.add(&held.principal_basis);
        }
    }
    eq
}

impl Ledger {
    /// Note a decision's established per-account total numeraire equity and time (UTC ns).
    fn note(&mut self, equity: &AccountEquity, at_ns: &Q) {
        let mut added = false;
        for (key, value) in equity {
            if let std::collections::btree_map::Entry::Vacant(e) =
                self.opening.entry(key.clone())
            {
                e.insert(value.clone());
                added = true;
            }
        }
        if added && self.first_ns.is_none() {
            self.first_ns = Some(at_ns.clone());
        }
    }

    /// Losing accounts and accounts reaching zero stay in the denominator.
    /// An absent account is different from an attested zero balance.
    fn rate(&self, equity: &AccountEquity, at_ns: &Q) -> Result<Option<Q>, String> {
        if self.opening.keys().any(|account| !equity.contains_key(account)) {
            return Ok(None);
        }
        let Some(first_ns) = &self.first_ns else {
            return Ok(None);
        };
        let elapsed = at_ns.sub(first_ns);
        if !elapsed.is_positive() {
            return Ok(None);
        }
        let mut total_now = Q::zero();
        let mut baseline = Q::zero();
        for (key, eq_now) in equity {
            total_now = total_now.add(eq_now);
            let open = match self.opening.get(key) {
                Some(v) => v,
                None => eq_now,
            };
            baseline = baseline.add(open);
        }
        if !total_now.is_positive() || !baseline.is_positive() {
            return Ok(None);
        }
        let ratio = total_now.over(Sign::Pos, &positive(&baseline)?);
        if ratio == Q::one() {
            return Ok(Some(Q::zero()));
        }
        // classified(wire_fact): enclosure terms of the realized growth's logarithm
        let Opt::Some { value } = log_interval(&ratio, 32) else {
            return Err("the bankroll's growth has no logarithm".into());
        };
        // classified(wire_fact): nanoseconds in a second
        let ns_per_sec = PosMag::from_u64(1_000_000_000).ok_or("ns")?;
        let seconds = elapsed.over(Sign::Pos, &PosQ::whole(ns_per_sec));
        Ok(Some(value.lower.over(Sign::Pos, &positive(&seconds)?)))
    }
}

fn positive(q: &Q) -> Result<PosQ, String> {
    match q {
        Q::Of {
            sign: Sign::Pos,
            size,
        } => Ok(size.clone()),
        Q::Zero | Q::Of { .. } => Err("a positive quantity was expected".into()),
    }
}

/// The digest of a cut's joint menu: every scope's menu, in order, at its chain and cut.
fn menu_digest(scoped: &Scoped) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"semarb:joint-menu:v2");
    h.update(scoped.cut.to_le_bytes());
    h.update(scoped.chain);
    h.update(scoped.menus.len().to_le_bytes());
    for menu in &scoped.menus {
        h.update(menu.id);
    }
    h.finalize().into()
}

/// One decision at a cut and what it sends.
struct Made {
    clocks: Arc<view::market::MarketClocks>,
    plan: Option<reaction::Plan>,
    record: Value,
    requests: Vec<OrderRequest>,
    equity: AccountEquity,
    at_ns: Q,
    /// Seconds each stage took: no fact of the tape, so never in the record.
    timing: Value,
}

fn ratio(q: &Q) -> String {
    format_ratio(q)
}

/// Persisted empirical `fills` + `rewards` state carried across restarts and releases so a
/// fresh tape starts warm with real observed arrival-fill and retention counts while keeping
/// exact SHA-256 provenance (`evidence.seed`) for deterministic `decide replay`.
type SeedFillCount = desk::outcome::fills::Count;

/// The publisher chain is over a single recording. The parent digest
/// commits to all observations contributed by strictly earlier recordings.
#[derive(Clone, Serialize, Deserialize)]
struct SeedSource {
    first_ns: u64,
    through_ns: u64,
    cut: u64,
    chain: [u8; 32],
    market: Option<(u64, u64)>,
    parent: Option<[u8; 32]>,
}

#[derive(Clone, Serialize, Deserialize)]
struct SeedEvidence {
    schema: u32,
    source: SeedSource,
    fills: Vec<(desk::outcome::fills::Kind, SeedFillCount)>,
    rewards: Vec<(desk::outcome::reward::Kind, desk::outcome::reward::Count)>,
    sleeves: SleeveLedger,
    digest: String,
}

fn seed_digest(
    source: &SeedSource,
    fills: &[(desk::outcome::fills::Kind, SeedFillCount)],
    rewards: &[(desk::outcome::reward::Kind, desk::outcome::reward::Count)],
    sleeves: &SleeveLedger,
) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"semarb:seed-evidence:v4");
    h.update(source.first_ns.to_le_bytes());
    h.update(source.through_ns.to_le_bytes());
    h.update(source.cut.to_le_bytes());
    h.update(source.chain);
    h.update([u8::from(source.market.is_some())]);
    if let Some((run, end)) = source.market {
        h.update(run.to_le_bytes());
        h.update(end.to_le_bytes());
    }
    h.update([u8::from(source.parent.is_some())]);
    if let Some(parent) = source.parent {
        h.update(parent);
    }
    for (k, c) in fills {
        h.update(format!("{k:?}").as_bytes());
        h.update(c.first.to_le_bytes());
        h.update(c.labels.to_le_bytes());
        h.update(c.whole.to_le_bytes());
        h.update(c.paid_labels.to_le_bytes());
        h.update(c.paid_whole.to_le_bytes());
        h.update(c.unpaid_labels.to_le_bytes());
        h.update(c.unpaid_whole.to_le_bytes());
    }
    for (k, c) in rewards {
        h.update(format!("{k:?}").as_bytes());
        h.update(c.first.to_le_bytes());
        h.update(c.windows.to_le_bytes());
        h.update(c.filled.to_le_bytes());
        h.update(c.retained.to_le_bytes());
    }
    h.update(sleeves.digest());
    h.finalize().into()
}

// Pin the measured state at the exact cited cut. Only the checkpoint
// writer needs ordered vectors and the v4 hash, after publication.
struct FrozenSeed {
    source: SeedSource,
    fills: Arc<BTreeMap<desk::outcome::fills::Kind, SeedFillCount>>,
    rewards: Arc<BTreeMap<desk::outcome::reward::Kind, desk::outcome::reward::Count>>,
    sleeves: SleeveLedger,
}

impl FrozenSeed {
    fn capture(tally: &Tally, chain: [u8; 32]) -> Self {
        Self::capture_with(
            tally,
            chain,
            tally.prediction.market_cursor(),
            tally.prediction.fills.kinds().clone(),
            tally.prediction.rewards.kinds().clone(),
        )
    }

    fn capture_with(
        tally: &Tally,
        chain: [u8; 32],
        market: Option<(u64, u64)>,
        fills: Arc<BTreeMap<desk::outcome::fills::Kind, SeedFillCount>>,
        rewards: Arc<BTreeMap<desk::outcome::reward::Kind, desk::outcome::reward::Count>>,
    ) -> Self {
        Self {
            source: SeedSource {
                first_ns: tally.first_ns,
                through_ns: tally.through_ns,
                cut: tally.cut,
                chain,
                market,
                parent: tally.seed_digest,
            },
            fills,
            rewards,
            sleeves: tally.sleeves.clone(),
        }
    }

    fn finish(&self) -> SeedEvidence {
        let source = self.source.clone();
        let fills: Vec<_> = self.fills.iter().map(|(k, c)| (k.clone(), c.clone())).collect();
        let rewards: Vec<_> = self.rewards.iter().map(|(k, c)| (k.clone(), c.clone())).collect();
        let sleeves = self.sleeves.clone();
        let digest = hex(&seed_digest(&source, &fills, &rewards, &sleeves));
        SeedEvidence { schema: 4, source, fills, rewards, sleeves, digest }
    }
}

fn snapshot_seed_evidence(tally: &Tally, chain: [u8; 32]) -> SeedEvidence {
    FrozenSeed::capture(tally, chain).finish()
}

fn load_seed_evidence(path: &Path) -> Result<SeedEvidence, String> {
    let bytes = std::fs::read(path).map_err(|e| format!("read seed {}: {e}", path.display()))?;
    let seed: SeedEvidence = serde_json::from_slice(&bytes)
        .map_err(|e| format!("parse seed {}: {e}", path.display()))?;
    if seed.schema != 4 {
        return Err(format!("unsupported seed schema {}", seed.schema));
    }
    let expected = hex(&seed_digest(
        &seed.source,
        &seed.fills,
        &seed.rewards,
        &seed.sleeves,
    ));
    if seed.digest != expected {
        return Err(format!(
            "seed {} digest mismatch: stated {}, computed {expected}",
            path.display(),
            seed.digest
        ));
    }
    Ok(seed)
}

fn apply_seed_evidence(tally: &mut Tally, seed: &SeedEvidence) -> Result<[u8; 32], String> {
    let computed = install_measurements(tally, seed)?;
    tally.seed_digest = Some(computed);
    tally.parent_through_ns = Some(seed.source.through_ns);
    Ok(computed)
}

fn install_measurements(tally: &mut Tally, seed: &SeedEvidence) -> Result<[u8; 32], String> {
    let computed = seed_digest(&seed.source, &seed.fills, &seed.rewards, &seed.sleeves);
    if hex(&computed) != seed.digest {
        return Err("seed evidence digest mismatch".into());
    }
    let mut measured = BTreeMap::new();
    let mut ranks = std::collections::BTreeSet::new();
    for (kind, count) in &seed.fills {
        let size = parse_ratio(&kind.quantity)?;
        if !size.is_positive()
            || format_ratio(&size) != kind.quantity
            || count.whole > count.labels
            || count.paid_whole > count.paid_labels
            || count.unpaid_whole > count.unpaid_labels
            || count
                .paid_labels
                .checked_add(count.unpaid_labels)
                .is_none_or(|n| n > count.labels)
            || !ranks.insert(count.first)
            || count.first >= u64::try_from(seed.fills.len()).map_err(|_| "fill count overflow")?
            || measured.insert(kind.clone(), count.clone()).is_some()
        {
            return Err("inconsistent measured fill counts".into());
        }
    }
    if seed.sleeves.attributed_sides().any(SleeveOrderRecord::missing_complement)
        || seed.sleeves.open_lots.iter().any(|(key, lots)| {
            key.3
                && lots.iter().any(|lot| {
                    lot.complement_scale
                        .is_none_or(|full| !full.is_finite() || full <= 0.0)
                })
        })
    {
        return Err("short exposure without declared complementary payoff".into());
    }
    let mut rewards = BTreeMap::new();
    ranks.clear();
    for (kind, count) in &seed.rewards {
        if count.filled > count.windows
            || !ranks.insert(count.first)
            || count.first >= u64::try_from(seed.rewards.len()).map_err(|_| "reward count overflow")?
            || rewards.insert(kind.clone(), count.clone()).is_some()
        {
            return Err("inconsistent measured reward counts".into());
        }
    }
    tally.prediction.fills.replace_counts(Arc::new(measured))?;
    tally.prediction.rewards.replace_counts(Arc::new(rewards))?;
    tally.sleeves = seed.sleeves.clone();
    Ok(computed)
}

/// The seed prior where no decision root carries decide's state. A seed of an earlier recording
/// becomes this one's parent. A seed of this recording installs its counts and attribution as
/// they stood at its cut, over its own parent. Nothing is replayed to its cut to check it there:
/// the digest it states over its contents is checked. Returns the receipt from which custody's
/// steps reach the installed attribution.
fn seed_prior(tape: &Path, tally: &mut Tally) -> Result<u64, String> {
    let mut reader = TapeReader::open(tape).map_err(|e| format!("open tape: {e}"))?;
    let first = reader
        .read_next()
        .map_err(|e| format!("the recording's first receipt: {e}"))?
        .ok_or("the recording holds no receipt yet")?;
    if first.seq.0 != 0 {
        return Err(format!("the recording's first receipt is gone: it begins at {}", first.seq.0));
    }
    tally.first_ns = first.stamp.wall_ns;
    let Some(Checkpoint { path, seed, .. }) = tally.checkpoint.take() else {
        return Ok(0);
    };
    if seed.source.first_ns == tally.first_ns {
        if let Some(parent) = seed.source.parent {
            apply_seed_evidence(tally, &load_cited_seed(&path, &hex(&parent))?)?;
        }
        install_measurements(tally, &seed)?;
        return Ok(seed.source.cut);
    }
    if seed.source.through_ns >= tally.first_ns {
        return Err("checkpoint overlaps a different recording".into());
    }
    apply_seed_evidence(tally, &seed)?;
    let archive = seed_archive(&path, &seed.digest);
    if archive.exists() {
        load_cited_seed(&path, &seed.digest)?;
    } else {
        std::fs::hard_link(&path, &archive)
            .map_err(|e| format!("retain empirical seed {}: {e}", archive.display()))?;
    }
    Ok(0)
}

// Keep the exact parent named by the WAL even as the live checkpoint
// advances. One immutable file per recording, never one per decision.
fn seed_archive(path: &Path, digest: &str) -> PathBuf {
    path.with_file_name(format!("seed-{digest}.json"))
}

fn load_cited_seed(path: &Path, digest: &str) -> Result<SeedEvidence, String> {
    if digest.len() != 64 || !digest.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err("invalid seed citation".into());
    }
    let archive = seed_archive(path, digest);
    let seed = load_seed_evidence(if archive.exists() { &archive } else { path })?;
    if seed.digest != digest {
        return Err("empirical seed differs from the cited digest".into());
    }
    Ok(seed)
}

fn save_seed_evidence(path: &Path, seed: &SeedEvidence) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            std::fs::create_dir_all(parent)
                .map_err(|e| format!("create seed dir {}: {e}", parent.display()))?;
        }
    }
    let tmp = path.with_extension("state.tmp");
    let bytes = serde_json::to_vec(seed).map_err(|e| format!("encode seed: {e}"))?;
    use std::os::unix::fs::OpenOptionsExt;
    let mut out = File::options().write(true).create(true).truncate(true).mode(0o600)
        .open(&tmp).map_err(|e| e.to_string())?;
    out.write_all(&bytes).and_then(|()| out.sync_all())
        .map_err(|e| format!("write seed tmp {}: {e}", tmp.display()))?;
    std::fs::rename(&tmp, path)
        .and_then(|()| tape::segment::sync_parent_dir(path))
        .map_err(|e| format!("rename seed {} -> {}: {e}", tmp.display(), path.display()))
}

use intake::execution::{Issuance, PolicyCursor};

#[derive(Clone, Copy)]
enum FillRead<'a> {
    Live(&'a Fills),
    Owned(&'a FillEvidence),
}

impl FillRead<'_> {
    fn kinds(&self) -> &Arc<BTreeMap<desk::outcome::fills::Kind, desk::outcome::fills::Count>> {
        match self {
            Self::Live(live) => live.kinds(),
            Self::Owned(owned) => owned.kinds(),
        }
    }

    fn unmeasured(&self) -> u64 {
        match self {
            Self::Live(live) => live.unmeasured,
            Self::Owned(owned) => owned.unmeasured,
        }
    }
}

enum FillOwned {
    Live(Box<Fills>),
    Owned(Arc<FillEvidence>),
}

/// How `decide_at` encodes `evidence.market` into the decision record:
/// - `Store`: live mode writes the bulky schedule/cells snapshot once into the tape's
///   content-addressed `BlobStore` and embeds only `{run, monotonic_ns, wall_ns, blob}` (~148 B),
///   defusing the 64 MiB envelope limit and eliminating multi-second WAL/IPC copies.
/// - `HashOnly`: replay of blob-backed decisions verifies bit-identical SHA-256 + length.
/// - `Inline`: replay of legacy inline tapes or unit tests without a tape blob store.
#[derive(Clone)]
enum MarketEvidenceMode {
    Inline,
    Store(tape::blob::BlobStore),
    HashOnly,
}

/// Borrowed view of `Evidence` so `live()` and `shadow()` decide with zero deep-clones of
/// `LoweredJointRelation` (40k+ factors), `Fills`, and `Rewards`.
struct EvidenceRef<'a> {
    heads: Option<Heads>,
    cursor: Option<PolicyCursor>,
    selection_limit: Option<usize>,
    replay_refined: bool,
    interrupted_branches: Vec<usize>,
    repriced_branches: BTreeMap<usize, usize>,
    market: Option<market::Read>,
    market_blobs: MarketEvidenceMode,
    cut: u64,
    gaps: &'a [(u64, u64)],
    semantic_next: u64,
    /// Exclusive receipt cut from which the semantic fold booted (`0` for cut-0 folds).
    semantic_origin: u64,
    /// Whether the semantic fold retracted ended/closed/settled clauses after absorbing their
    /// sufficient statistics.
    semantic_evict_ended: bool,
    /// The receipt the publication priced from is next to take, or `None` when priced from the
    /// blank publication while waiting for a catalog reply covering the floor.
    semantic_publication: Option<u64>,
    seed_digest: Option<[u8; 32]>,
    lowered: &'a Arc<LoweredJointRelation>,
    semantic_delta: &'a Delta,
    census: Value,
    totals: Totals,
    obs: &'a ObservationHead,
    fills: FillRead<'a>,
    routes: RoundTrips,
    rewards: &'a Rewards,
    sleeves: &'a SleeveLedger,
    disputes: &'a Disputes,
    zstar_reads: Option<&'a zstar::Snapshot>,
    digest: [u8; 32],
}

impl Evidence {
    fn as_ref(&self) -> EvidenceRef<'_> {
        EvidenceRef {
            cursor: None,
            selection_limit: None,
            replay_refined: false,
            interrupted_branches: Vec::new(),
            repriced_branches: BTreeMap::new(),
            market: None,
            market_blobs: MarketEvidenceMode::Inline,
            cut: self.cut,
            gaps: &self.gaps,
            heads: self.heads,
            semantic_next: self.semantic_next,
            semantic_origin: self.semantic_origin,
            semantic_evict_ended: self.semantic_evict_ended,
            semantic_publication: self.semantic_publication,
            seed_digest: self.seed_digest,
            lowered: &self.lowered,
            semantic_delta: &self.semantic_delta,
            census: self.census.clone(),
            totals: self.totals.clone(),
            obs: &self.obs,
            fills: match &self.fills {
                FillOwned::Live(fills) => FillRead::Live(fills),
                FillOwned::Owned(fills) => FillRead::Owned(fills),
            },
            routes: self.routes.clone(),
            rewards: &self.rewards,
            sleeves: &self.sleeves,
            disputes: &self.disputes,
            zstar_reads: None,
            digest: self.digest,
        }
    }
}

/// The decision at the view's cut: a pure function of the view, the chain and the ledger. `None`
/// where no pool is funded: there is nothing to decide with.
#[allow(clippy::too_many_arguments)]
fn decide_at(
    view: &Folded,
    compiler: &mut Compiler,
    evidence: EvidenceRef<'_>,
    kinds: &mut BTreeMap<String, u64>,
    chain: [u8; 32],
    ledger: &Ledger,
    deadline_monotonic_ns: u64,
    change: Option<Arc<conditional::Change>>,
    replay_after: Option<usize>,
) -> Result<Option<Made>, String> {
    let custody = view.last_stamp().ok_or("decision without a receipt stamp")?;
    let issued = match evidence.market.as_ref() {
        Some(read) => read.at(custody)?,
        None => custody,
    };
    let Some(fold) = Folding::cold(view).freeze(view, compiler, issued, evidence.sleeves)? else {
        return Ok(None);
    };
    let made = prepare_at(
        &fold,
        compiler,
        evidence,
        kinds,
        chain,
        ledger,
        deadline_monotonic_ns,
        change,
        replay_after,
        &mut EconomicState::default(),
        None,
    )?
    .map(|work| work())
    .transpose()?;
    Ok(made)
}

/// Freeze the economic inputs at their linked cut. The search owns this
/// snapshot and cannot refresh an expiring order by reading a later book.
type Valuation = Box<dyn FnOnce() -> Result<Made, String> + Send>;

/// Lock-free issuance finalizer returned by a search worker and executed on the
/// owning scope's dedicated `PolicyCursor` lane (`"submit-<scope>"`).
type FinalizeDecision = Box<dyn FnOnce(Option<PolicyCursor>) -> Result<Made, String> + Send>;

/// One independent island search closure running lock-free inside `SearchPool`.
type IslandSearch = Box<dyn FnOnce() -> Result<FinalizeDecision, String> + Send>;

/// One dirty independent `(funding-pool U payoff-coupling)` island ready for async search.
struct IslandWork {
    scope_key: String,
    search: IslandSearch,
    snapshot: reaction::Snapshot,
    change: Option<Arc<conditional::Change>>,
}

#[derive(PartialEq, Eq)]
struct OriginBankrollSnapshot {
    pools: Vec<desk::outcome::world::PoolAccount>,
    holdings: Vec<(String, desk::outcome::Holding, Q)>,
    working: Vec<desk::outcome::world::WorkingOrder>,
}

type IslandSolverCache = (
    Arc<desk::outcome::joint::FundingState>,
    Arc<conditional::Selections>,
);

/// Per-island dirty tracker and warm solver cache owned by the `"prepare"` thread: maps bankroll
/// changes, Z* read changes, semantic updates, series dependencies, and retired islands strictly
/// to the exact affected origins, and keeps a dedicated `(FundingState, Selections)` per
/// `scope_key` so concurrent islands never evict each other's warm geometry/frontier caches.
#[derive(Default)]
struct IslandTracker {
    seen_islands: BTreeMap<String, BTreeSet<String>>,
    bankroll_by_origin: BTreeMap<String, OriginBankrollSnapshot>,
    zstar_by_origin: BTreeMap<String, Vec<Arc<desk::outcome::forecast::reader::Bound>>>,
    caches: BTreeMap<String, IslandSolverCache>,
}

impl IslandTracker {
    fn cache_count(&self) -> usize {
        self.caches.len()
    }

    fn cache_for(&mut self, scope_key: &str) -> IslandSolverCache {
        let entry = self
            .caches
            .entry(scope_key.to_owned())
            .or_insert_with(|| (Arc::default(), Arc::default()));
        (Arc::clone(&entry.0), Arc::clone(&entry.1))
    }

    fn reset(&mut self) {
        self.caches.clear();
        self.seen_islands.clear();
        self.bankroll_by_origin.clear();
        self.zstar_by_origin.clear();
    }
    fn diff_bankroll(&mut self, bankroll: &BankrollState, dirty: &mut BTreeSet<String>) {
        let mut next: BTreeMap<String, OriginBankrollSnapshot> = BTreeMap::new();
        for pool in &bankroll.pools {
            next.entry(pool.origin.clone())
                .or_insert_with(|| OriginBankrollSnapshot {
                    pools: Vec::new(),
                    holdings: Vec::new(),
                    working: Vec::new(),
                })
                .pools
                .push(pool.clone());
        }
        for held in &bankroll.holdings {
            next.entry(held.origin.clone())
                .or_insert_with(|| OriginBankrollSnapshot {
                    pools: Vec::new(),
                    holdings: Vec::new(),
                    working: Vec::new(),
                })
                .holdings
                .push((
                    held.account.clone(),
                    held.holding.clone(),
                    held.principal_basis.clone(),
                ));
        }
        for order in &bankroll.working_orders {
            next.entry(order.origin.clone())
                .or_insert_with(|| OriginBankrollSnapshot {
                    pools: Vec::new(),
                    holdings: Vec::new(),
                    working: Vec::new(),
                })
                .working
                .push(order.clone());
        }
        for (origin, snap) in &next {
            if self.bankroll_by_origin.get(origin) != Some(snap) {
                dirty.insert(origin.clone());
            }
        }
        for origin in self.bankroll_by_origin.keys() {
            if !next.contains_key(origin) {
                dirty.insert(origin.clone());
            }
        }
        self.bankroll_by_origin = next;
    }

    fn diff_zstar(
        &mut self,
        zstar: &[Arc<desk::outcome::forecast::reader::Bound>],
        dirty: &mut BTreeSet<String>,
    ) {
        let mut next: BTreeMap<String, Vec<Arc<desk::outcome::forecast::reader::Bound>>> =
            BTreeMap::new();
        for bound in zstar {
            next.entry(bound.order.origin.clone())
                .or_default()
                .push(Arc::clone(bound));
        }
        for (origin, bounds) in &next {
            let same = self.zstar_by_origin.get(origin).is_some_and(|prior| {
                prior.len() == bounds.len()
                    && prior.iter().zip(bounds).all(|(a, b)| Arc::ptr_eq(a, b))
            });
            if !same {
                dirty.insert(origin.clone());
            }
        }
        for origin in self.zstar_by_origin.keys() {
            if !next.contains_key(origin) {
                dirty.insert(origin.clone());
            }
        }
        self.zstar_by_origin = next;
    }
}

/// Exact connected-component island of the `(funding-pool U payoff-coupling)` graph.
struct Island {
    scope_key: String,
    origins: BTreeSet<String>,
    scoped: Scoped,
    bankroll: BankrollState,
}

fn find_root(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    x
}

fn union_roots(parent: &mut [usize], a: usize, b: usize) {
    let ra = find_root(parent, a);
    let rb = find_root(parent, b);
    if ra != rb {
        if ra < rb {
            parent[rb] = ra;
        } else {
            parent[ra] = rb;
        }
    }
}

/// Partition `scoped` and `bankroll` into exact maximal independent islands over the
/// connected components of `(funding-pool U payoff-coupling)`:
/// - menus sharing an origin, a claim, a shared collateral line, or any multi-origin law in `laws`
///   belong to the same island (preserving exact multi-pool allocation per ACCEPTANCE.md C2);
/// - disjoint venues become completely independent islands with separate `PolicyCursor`s and
///   non-blocking async search/submit lanes.
fn partition_islands(
    scoped: &Scoped,
    bankroll: &BankrollState,
    laws: &desk::outcome::joint::LawBook<'_>,
) -> Vec<Island> {
    let mut origin_index: BTreeMap<String, usize> = BTreeMap::new();
    let mut origin_names: Vec<String> = Vec::new();
    let mut intern = |origin: &str| -> usize {
        if let Some(&idx) = origin_index.get(origin) {
            return idx;
        }
        let idx = origin_names.len();
        origin_names.push(origin.to_owned());
        origin_index.insert(origin.to_owned(), idx);
        idx
    };
    let mut claim_origins: BTreeMap<Key, Vec<String>> = BTreeMap::new();
    let mut menu_origins: Vec<Vec<usize>> = Vec::with_capacity(scoped.menus.len());
    for pool in &bankroll.pools {
        intern(&pool.origin);
    }
    for menu in &scoped.menus {
        let mut ids = Vec::new();
        for claim in &menu.domain.claims {
            let idx = intern(&claim.origin);
            ids.push(idx);
            let list = claim_origins.entry(claim.listing.clone()).or_default();
            if !list.iter().any(|o| o == &claim.origin) {
                list.push(claim.origin.clone());
            }
        }
        for alt in menu.alternatives.iter() {
            for leg in &alt.legs {
                ids.push(intern(&leg.origin));
            }
        }
        for &h in &menu.holdings {
            if let Some(held) = bankroll.holdings.get(h) {
                ids.push(intern(&held.origin));
            }
        }
        for w in &menu.working {
            if let Some(order) = bankroll.working_orders.get(w.order) {
                ids.push(intern(&order.origin));
            }
        }
        ids.sort_unstable();
        ids.dedup();
        menu_origins.push(ids);
    }
    let mut parent: Vec<usize> = (0..origin_names.len()).collect();
    for ids in &menu_origins {
        if let Some(&first) = ids.first() {
            for &other in &ids[1..] {
                union_roots(&mut parent, first, other);
            }
        }
    }
    for group in bankroll.shared_origin_groups() {
        let ids: Vec<usize> = group
            .iter()
            .filter_map(|o| origin_index.get(o).copied())
            .collect();
        if let Some(&first) = ids.first() {
            for &other in &ids[1..] {
                union_roots(&mut parent, first, other);
            }
        }
    }
    for group in laws.cross_origin_couplings(&claim_origins) {
        let ids: Vec<usize> = group
            .iter()
            .filter_map(|o| origin_index.get(o).copied())
            .collect();
        if let Some(&first) = ids.first() {
            for &other in &ids[1..] {
                union_roots(&mut parent, first, other);
            }
        }
    }
    let mut grouped_origins: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
    for (idx, name) in origin_names.iter().enumerate() {
        let root = find_root(&mut parent, idx);
        grouped_origins.entry(root).or_default().insert(name.clone());
    }
    let mut grouped_menus: BTreeMap<usize, Vec<desk::outcome::menu::Menu>> = BTreeMap::new();
    for (menu, ids) in scoped.menus.iter().zip(&menu_origins) {
        if let Some(&first) = ids.first() {
            let root = find_root(&mut parent, first);
            grouped_menus.entry(root).or_default().push(menu.clone());
        }
    }
    let mut islands = Vec::new();
    let mut attached_refusals = false;
    for (root, origins) in grouped_origins {
        let mut menus = match grouped_menus.remove(&root) {
            Some(m) if !m.is_empty() => m,
            Some(_) | None => continue,
        };
        let (island_bankroll, holding_map, working_map) = bankroll.project_origins(&origins);
        if island_bankroll.pools.is_empty() {
            continue;
        }
        for menu in &mut menus {
            menu.holdings = menu
                .holdings
                .iter()
                .filter_map(|old| holding_map.get(old).copied())
                .collect();
            let mut remapped_working = Vec::with_capacity(menu.working.len());
            for mut w in std::mem::take(&mut menu.working) {
                if let Some(&new_idx) = working_map.get(&w.order) {
                    w.order = new_idx;
                    remapped_working.push(w);
                }
            }
            menu.working = remapped_working;
        }
        let refusals = if !attached_refusals {
            attached_refusals = true;
            scoped.refusals.clone()
        } else {
            BTreeMap::new()
        };
        let scope_key = intake::execution::scope_key_from_origins(origins.iter().map(String::as_str));
        islands.push(Island {
            scope_key,
            origins,
            scoped: Scoped {
                cut: scoped.cut,
                chain: scoped.chain,
                menus,
                refusals,
                timing: scoped.timing.clone(),
            },
            bankroll: island_bankroll,
        });
    }
    islands
}

enum DispatchMode<'a> {
    Single,
    Islands {
        tracker: &'a mut IslandTracker,
        reaction_base: &'a reaction::Snapshot,
    },
}

enum PreparedWork {
    Single(IslandSearch),
    Islands(Vec<IslandWork>),
}

// classified(measured_machine): 256 CoW shards keep SemanticLedgerSnap incremental O(|dirty|) even while async SearchPool workers hold SemanticGuards
const SEMANTIC_SNAP_SHARDS: usize = 256;

#[derive(Clone, PartialEq, Eq, Debug)]
struct ShardedMap<K: Eq + std::hash::Hash, V>([Arc<std::collections::HashMap<K, V>>; SEMANTIC_SNAP_SHARDS]);

impl<K: Eq + std::hash::Hash, V> Default for ShardedMap<K, V> {
    fn default() -> Self {
        Self(std::array::from_fn(|_| Arc::default()))
    }
}

impl<K: Eq + std::hash::Hash + Clone, V: Clone> ShardedMap<K, V> {
    fn shard_idx<Q: std::hash::Hash + ?Sized>(key: &Q) -> usize {
        use std::hash::Hasher as _;
        let mut h = std::collections::hash_map::DefaultHasher::new();
        key.hash(&mut h);
        let mask = u64::try_from(SEMANTIC_SNAP_SHARDS - 1).expect("semantic shard mask fits u64");
        usize::try_from(h.finish() & mask).expect("semantic shard index fits usize")
    }

    fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: std::borrow::Borrow<Q>,
        Q: std::hash::Hash + Eq + ?Sized,
    {
        self.0[Self::shard_idx(key)].get(key)
    }

    fn contains_key<Q>(&self, key: &Q) -> bool
    where
        K: std::borrow::Borrow<Q>,
        Q: std::hash::Hash + Eq + ?Sized,
    {
        self.0[Self::shard_idx(key)].contains_key(key)
    }

    fn insert(&mut self, key: K, value: V) {
        let idx = Self::shard_idx(&key);
        Arc::make_mut(&mut self.0[idx]).insert(key, value);
    }

    fn len(&self) -> usize {
        self.0.iter().map(|shard| shard.len()).sum()
    }

    fn remove<Q>(&mut self, key: &Q) -> Option<V>
    where
        K: std::borrow::Borrow<Q>,
        Q: std::hash::Hash + Eq + ?Sized,
    {
        let idx = Self::shard_idx(key);
        if self.0[idx].contains_key(key) {
            Arc::make_mut(&mut self.0[idx]).remove(key)
        } else {
            None
        }
    }
}

/// The pricing worker's caches: everything prepare_at keeps between valuations. None of it
/// reads the view; the fold thread's [`Folding`] does.
/// Read-only ledger snapshot of semantic digests and future structural term boundaries carried
/// from the fold thread (`Folding::freeze`) to the pricing worker (`prepare_at`) via `Arc`.
#[derive(Clone, Default)]
struct SemanticLedgerSnap {
    /// Active listing (`b'L'`) and ancestor (`b'A'`) declaration digests (`View::last_declared`).
    declared: ShardedMap<Vec<u8>, [u8; 32]>,
    /// Active ancestor keys (`b'A'` declaration keys) per `(origin, listing_key)`.
    ancestors: ShardedMap<(String, Key), Vec<Vec<u8>>>,
    /// Declared scheduled trading close (`wall_ns`) per `(origin, listing_key)`.
    scheduled_close: ShardedMap<(String, Key), u64>,
    /// Future `ContractSpec`/`TradingClose` effective boundaries (`wall_ns`) matching `(origin, listing_key)`.
    term_boundaries: ShardedMap<(String, Key), Vec<u64>>,
    /// Active governing-document content SHA-256 digests (`View::source_content_digest`).
    sources: BTreeMap<Key, [u8; 32]>,
    /// `ContractSpec` / `TradingClose` terms carrying an effective boundary strictly `> wall_ns`.
    future_structural: Vec<view::VenueTermRecord>,
}

type ClaimSemanticMeta = (Vec<Vec<u8>>, Vec<Key>, Option<(u64, u64)>);

/// Lazy O(1) handle for building wire-speed [`view::SemanticGuard`] strictly for the legs of
/// orders actually emitted by `requests_with_sleeves`, avoiding a 200k-market eager map build on
/// every decision cut.
#[derive(Clone)]
pub(crate) struct SemanticGuards {
    active: bool,
    ledger: Arc<SemanticLedgerSnap>,
    claim_meta: Arc<std::collections::HashMap<Key, ClaimSemanticMeta>>,
    wall_ns: u64,
}

impl SemanticGuards {
    #[cfg(test)]
    pub(crate) fn empty() -> Self {
        Self {
            active: false,
            ledger: Arc::default(),
            claim_meta: Arc::default(),
            wall_ns: 0,
        }
    }

    fn for_leg(&self, origin: &str, listing_key: &Key) -> Option<view::SemanticGuard> {
        if !self.active {
            return None;
        }
        let map_key = (origin.to_owned(), listing_key.clone());
        let ag = Agreement::of(Name::of(&listing_key.0, &listing_key.1));
        let decl_key = view::declaration_key(b'L', ag.id());
        let mut declarations = Vec::new();
        if let Some(&d) = self.ledger.declared.get(&decl_key) {
            declarations.push((decl_key, d));
        }
        if let Some(anc_keys) = self.ledger.ancestors.get(&map_key) {
            for ak in anc_keys {
                if let Some(&ad) = self.ledger.declared.get(ak) {
                    declarations.push((ak.clone(), ad));
                }
            }
        }
        let mut sources = Vec::new();
        let mut sem_gens = Vec::new();
        if let Some((ancs, bound, semgen)) = self.claim_meta.get(listing_key) {
            for ak in ancs {
                if let Some(&ad) = self.ledger.declared.get(ak) {
                    declarations.push((ak.clone(), ad));
                }
            }
            for skey in bound {
                if let Some(&sha) = self.ledger.sources.get(skey) {
                    sources.push((skey.clone(), sha));
                }
            }
            if let Some(pair) = semgen {
                sem_gens.push(*pair);
            }
        }
        declarations.sort();
        declarations.dedup();
        sources.sort();
        sources.dedup();
        let mut valid_until_ns = self.ledger.scheduled_close.get(&map_key).copied();
        if let Some(bounds) = self.ledger.term_boundaries.get(&map_key) {
            for &boundary in bounds {
                if boundary > self.wall_ns {
                    valid_until_ns = Some(match valid_until_ns {
                        Some(prior) => prior.min(boundary),
                        None => boundary,
                    });
                }
            }
        }
        Some(view::SemanticGuard {
            declarations,
            open_listings: vec![listing_key.clone()],
            sources,
            valid_until_ns,
            sem_gens,
        })
    }
}

#[derive(Default)]
struct SemanticSupportCache {
    /// Cached `(claim_key -> (ancestors, bound governing source keys, semgen))` indexed by `semantic_delta.revision`.
    revision: u64,
    claim_meta: Arc<std::collections::HashMap<Key, ClaimSemanticMeta>>,
}

fn instant_u64_ns(instant: &exact::instant::UtcInstant) -> Option<u64> {
    match instant.ticks_ns() {
        exact::num::Int::Zero => Some(0),
        exact::num::Int::Of { sign: Sign::Pos, mag } => {
            let m = mag.as_mag();
            (m.limb_len() <= 1).then(|| m.limb_at(0))
        }
        exact::num::Int::Of { sign: Sign::Neg, .. } => None,
    }
}

type SemanticByListing = std::collections::HashMap<Key, BTreeSet<String>>;
type SemanticByAncestor = std::collections::HashMap<Vec<u8>, BTreeSet<(String, Key)>>;

fn refresh_semantic_listing(
    view: &Folded,
    resolver: &mut view::ListingResolver<'_>,
    snap: &mut SemanticLedgerSnap,
    by_listing: &mut SemanticByListing,
    by_ancestor: &mut SemanticByAncestor,
    origin: String,
    listing_key: Key,
) {
    let ag = Agreement::of(Name::of(&listing_key.0, &listing_key.1));
    let decl_key = view::declaration_key(b'L', ag.id());
    if let Some(d) = view.view.semantic_declared(&decl_key) {
        snap.declared.insert(decl_key, d);
    } else {
        snap.declared.remove(&decl_key);
    }
    by_listing
        .entry(listing_key.clone())
        .or_default()
        .insert(origin.clone());
    let map_key = (origin, listing_key);
    if let Some(old_ancs) = snap.ancestors.remove(&map_key) {
        for ak in old_ancs {
            if let Some(children) = by_ancestor.get_mut(&ak) {
                children.remove(&map_key);
                if children.is_empty() {
                    by_ancestor.remove(&ak);
                }
            }
        }
    }
    if let Some((resolved, lineage)) = resolver.listing_with_lineage(&ag) {
        let close_ns = match resolved.scheduled_trading_close() {
            view::ScheduledTradingClose::Declared(close) => instant_u64_ns(&close),
            view::ScheduledTradingClose::Conflicting(_) | view::ScheduledTradingClose::Absent => {
                None
            }
        };
        match close_ns {
            Some(ns) => snap.scheduled_close.insert(map_key.clone(), ns),
            None => {
                snap.scheduled_close.remove(&map_key);
            }
        }
        let bounds = term_boundaries_for(&snap.future_structural, &map_key.0, &resolved);
        if bounds.is_empty() {
            snap.term_boundaries.remove(&map_key);
        } else {
            snap.term_boundaries.insert(map_key.clone(), bounds);
        }
        let mut anc_keys = Vec::new();
        for anc in lineage.into_iter().skip(1) {
            let anc_ag = Agreement::of(Name::of(&anc.0, &anc.1));
            let ak = view::declaration_key(b'A', anc_ag.id());
            if let Some(ad) = view.view.semantic_declared(&ak) {
                snap.declared.insert(ak.clone(), ad);
                by_ancestor
                    .entry(ak.clone())
                    .or_default()
                    .insert(map_key.clone());
                anc_keys.push(ak);
            }
        }
        if !anc_keys.is_empty() {
            snap.ancestors.insert(map_key, anc_keys);
        }
    } else {
        snap.scheduled_close.remove(&map_key);
        snap.term_boundaries.remove(&map_key);
    }
}

fn collect_future_structural(view: &Folded, wall_ns: u64) -> Vec<view::VenueTermRecord> {
    let mut out = Vec::new();
    for term in view.view.all_structural_venue_terms() {
        if matches!(
            term.rule,
            view::VenueTermRule::ContractSpec(_) | view::VenueTermRule::TradingClose { .. }
        ) && term
            .effective_from
            .iter()
            .chain(&term.effective_until)
            .filter_map(instant_u64_ns)
            .any(|b| b > wall_ns)
        {
            out.push(term.clone());
        }
    }
    out
}

fn build_semantic_ledger_snap_indexed(
    view: &Folded,
    snapshot: &PricingSnapshot,
    wall_ns: u64,
) -> (Arc<SemanticLedgerSnap>, SemanticByListing, SemanticByAncestor) {
    let mut snap = SemanticLedgerSnap {
        future_structural: collect_future_structural(view, wall_ns),
        ..SemanticLedgerSnap::default()
    };
    let mut by_listing = SemanticByListing::new();
    let mut by_ancestor = SemanticByAncestor::new();
    let mut active: BTreeSet<(String, Key)> = BTreeSet::new();
    for cell in view.market.cells() {
        let has_depth = cell
            .book
            .as_ref()
            .is_some_and(|b| !b.bids.is_empty() || !b.asks.is_empty());
        if !has_depth {
            continue;
        }
        let listing_key = view::scoped_key(cell.listing.id());
        let name = (cell.origin.clone(), listing_key.clone());
        if snapshot.listing(&name).is_some() {
            active.insert(name);
        }
    }
    for holding in &snapshot.bankroll.holdings {
        active.insert((holding.origin.clone(), holding.holding.listing.clone()));
    }
    for working in &snapshot.bankroll.working_orders {
        active.insert((working.origin.clone(), view::scoped_key(working.listing.id())));
    }
    for ((origin, _), rfq) in view.view.open_rfqs() {
        active.insert((origin.clone(), view::scoped_key(rfq.listing.id())));
    }
    let mut resolver = view.view.listing_resolver();
    for (origin, listing_key) in active {
        refresh_semantic_listing(
            view,
            &mut resolver,
            &mut snap,
            &mut by_listing,
            &mut by_ancestor,
            origin,
            listing_key,
        );
    }
    for (skey, lineage) in view.view.source_lineages() {
        if let view::SourceResolution::Active { version, .. } = lineage.resolution() {
            let bytes = version.digest.bytes();
            let mut sha = [0u8; 32];
            if bytes.len() == sha.len() {
                sha.copy_from_slice(bytes);
                snap.sources.insert(skey.clone(), sha);
            }
        }
    }
    (Arc::new(snap), by_listing, by_ancestor)
}

#[cfg(test)]
fn build_semantic_ledger_snap(
    view: &Folded,
    snapshot: &PricingSnapshot,
    wall_ns: u64,
) -> Arc<SemanticLedgerSnap> {
    build_semantic_ledger_snap_indexed(view, snapshot, wall_ns).0
}

fn term_boundaries_for(
    terms: &[view::VenueTermRecord],
    origin: &str,
    listing: &view::Listing,
) -> Vec<u64> {
    if terms.is_empty() {
        return Vec::new();
    }
    let Ok(code) = std::str::from_utf8(listing.agreement.id().code()) else {
        return Vec::new();
    };
    let mut ctx: Option<BTreeMap<String, String>> = None;
    let mut out = Vec::new();
    for term in terms {
        if term.origin != origin || term.scope.role.is_some() {
            continue;
        }
        let matches_scope = if term.scope.when.is_empty() {
            true
        } else {
            let map = ctx.get_or_insert_with(|| {
                view::terms::build_term_context(code, Some(listing), &[])
            });
            view::terms::scope_specificity(&term.scope, None, map).is_some()
        };
        if !matches_scope {
            continue;
        }
        for instant in term.effective_from.iter().chain(&term.effective_until) {
            if let Some(boundary) = instant_u64_ns(instant) {
                out.push(boundary);
            }
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

impl SemanticSupportCache {
    fn build(
        &mut self,
        ledger_snap: &Arc<SemanticLedgerSnap>,
        lowered: &LoweredJointRelation,
        revision: u64,
        wall_ns: u64,
    ) -> SemanticGuards {
        if self.revision != revision || (self.claim_meta.is_empty() && !lowered.claims.is_empty()) {
            let mut next_meta: std::collections::HashMap<Key, ClaimSemanticMeta> =
                std::collections::HashMap::new();
            let semgens = reading::semantic::depends::semgen_for_claims(lowered, None);
            for row in &lowered.claims {
                let claim_key = (
                    row.claim.registry.as_bytes().to_vec(),
                    row.claim.code.as_bytes().to_vec(),
                );
                let semgen = semgens.get(&row.claim).copied();
                if row.depends.sources.is_empty() && row.depends.ancestors.is_empty() && semgen.is_none() {
                    continue;
                }
                let entry = next_meta.entry(claim_key).or_default();
                for anc in &row.depends.ancestors {
                    let anc_ag = Agreement::of(Name::of(&anc.0, &anc.1));
                    entry.0.push(view::declaration_key(b'A', anc_ag.id()));
                }
                for (reg, code) in &row.depends.sources {
                    entry.1.push((reg.as_bytes().to_vec(), code.as_bytes().to_vec()));
                }
                if semgen.is_some() {
                    entry.2 = semgen;
                }
            }
            for (ancs, srcs, _) in next_meta.values_mut() {
                ancs.sort();
                ancs.dedup();
                srcs.sort();
                srcs.dedup();
            }
            self.claim_meta = Arc::new(next_meta);
            self.revision = revision;
        }
        SemanticGuards {
            active: true,
            ledger: Arc::clone(ledger_snap),
            claim_meta: Arc::clone(&self.claim_meta),
            wall_ns,
        }
    }
}

fn merge_column_semantic_guard(
    legs: &[desk::outcome::Leg],
    semantic_guards: &SemanticGuards,
) -> Option<view::SemanticGuard> {
    let mut merged = view::SemanticGuard::default();
    for leg in legs {
        let Some(part) = semantic_guards.for_leg(&leg.origin, &leg.listing) else {
            continue;
        };
        merged.declarations.extend(part.declarations);
        merged.open_listings.extend(part.open_listings);
        merged.sources.extend(part.sources);
        merged.sem_gens.extend(part.sem_gens);
        if let Some(until) = part.valid_until_ns {
            merged.valid_until_ns = Some(match merged.valid_until_ns {
                Some(prior) => prior.min(until),
                None => until,
            });
        }
    }
    merged.declarations.sort();
    merged.declarations.dedup();
    merged.open_listings.sort();
    merged.open_listings.dedup();
    merged.sources.sort();
    merged.sources.dedup();
    merged.sem_gens.sort();
    merged.sem_gens.dedup();
    (!merged.is_empty()).then_some(merged)
}

#[derive(Default)]
struct EconomicState {
    amounts: Arc<amounts::State>,
    forecast_deadline: (Option<u64>, Option<u64>),
    inputs: inputs::Index,
    system_laws: desk::outcome::credal::SystemLaws,
    funding: Arc<desk::outcome::joint::FundingState>,
    admissions: Arc<conditional::Selections>,
    menus: desk::outcome::menu::MenuState,
    fills: desk::outcome::fills::FillIndex,
    rewards: desk::outcome::reward::RewardIndex,
    semantic_support: SemanticSupportCache,
}

/// The fold thread's half of the economy: the market clocks, the bankroll and the tradable
/// projection, taken from every drain. It prices nothing.
#[derive(Default)]
struct Folding {
    clocks: view::market::MarketClockIndex,
    bankroll: desk::outcome::world::BankrollIndex,
    projector: Projector,
    current: Arc<view::market::MarketClocks>,
    semantic_cut: u64,
    semantic_dirty_slots: BTreeSet<usize>,
    semantic_snap: Arc<SemanticLedgerSnap>,
    semantic_by_listing: SemanticByListing,
    semantic_by_ancestor: SemanticByAncestor,
    /// The market was reset since the last snapshot: the worker starts its caches afresh.
    reset: bool,
}

/// What the pricing worker reads of the ledger at one cut, owned: the tradable projection's
/// snapshot and the custody figures the decision records.
struct Fold {
    snapshot: PricingSnapshot,
    semantic: Arc<SemanticLedgerSnap>,
    custody: view::Stamp,
    ledgers: Vec<Value>,
    equity: AccountEquity,
    realized_cash: Vec<Value>,
    reset: bool,
}

impl Folding {
    /// A fold over the whole of `view`'s market at once: what a cold valuation reads.
    fn cold(view: &Folded) -> Self {
        let mut folding = Self::default();
        let slots = (0..view.market.cells().len()).collect();
        folding.current = Arc::new(view::market::MarketClocks::at(&view.market, view.cut_u64()));
        folding.bankroll.observe(&slots);
        folding.projector.observe(&slots, &folding.current);
        folding
    }

    /// Take the market's publications since the last drain into the clocks, the bankroll and
    /// the projection. A reset (`reset_view`) starts all three afresh (after a jump or restart);
    /// a market-ring reread (`reread_market`) refreshes clocks, bankroll, and changed cells while
    /// preserving `Projector`'s cached resolutions and the worker's `EconomicState`.
    fn observe(
        &mut self,
        market: &mut view::Market,
        cut: u64,
        reset_view: bool,
        reread_market: bool,
    ) -> (Arc<view::market::MarketClocks>, BTreeSet<usize>) {
        let pending = market.take_changed_slots();
        let changed = if reset_view {
            *self = Self { reset: true, ..Self::default() };
            (0..market.cells().len()).collect()
        } else if reread_market {
            self.clocks = view::market::MarketClockIndex::default();
            self.bankroll = desk::outcome::world::BankrollIndex::default();
            (0..market.cells().len()).collect()
        } else {
            pending
        };
        self.bankroll.observe(&changed);
        self.current = self.clocks.freeze(market, cut, &changed);
        if reread_market && !reset_view {
            self.projector.observe_reread(&changed, &self.current);
        } else {
            self.projector.observe(&changed, &self.current);
        }
        self.semantic_dirty_slots.extend(changed.iter().copied());
        (Arc::clone(&self.current), changed)
    }

    /// The worker has dropped the last snapshot.
    fn ready(&self) -> bool {
        self.projector.ready()
    }

    /// Maintain [`Self::semantic_snap`] incrementally across ledger cuts in `O(|Δ|)` via
    /// `view.menu_changes_since(self.semantic_cut)` + `snapshot.changed` instead of scanning all
    /// market cells and resolving 200k+ lineages from scratch on every cut increment.
    fn update_semantic_snap(
        &mut self,
        view: &Folded,
        snapshot: &PricingSnapshot,
        cut: u64,
        wall_ns: u64,
    ) {
        let changes = if self.semantic_cut == 0 {
            None
        } else if self.semantic_cut == cut {
            Some(None)
        } else {
            view.view.menu_changes_since(self.semantic_cut).map(Some)
        };
        let Some(changes) = changes else {
            let (snap, by_listing, by_ancestor) =
                build_semantic_ledger_snap_indexed(view, snapshot, wall_ns);
            self.semantic_snap = snap;
            self.semantic_by_listing = by_listing;
            self.semantic_by_ancestor = by_ancestor;
            self.semantic_cut = cut;
            self.semantic_dirty_slots.clear();
            return;
        };

        let mut to_refresh: BTreeSet<(String, Key)> = BTreeSet::new();
        let is_indexed = |by_listing: &SemanticByListing, origin: &str, key: &Key| -> bool {
            by_listing
                .get(key)
                .is_some_and(|origins| origins.contains(origin))
        };
        let dirty = std::mem::take(&mut self.semantic_dirty_slots);
        let cells = view.market.cells();
        for slot in dirty {
            let Some(cell) = cells.get(slot) else { continue };
            let has_depth = cell
                .book
                .as_ref()
                .is_some_and(|b| !b.bids.is_empty() || !b.asks.is_empty());
            if !has_depth {
                continue;
            }
            let listing_key = view::scoped_key(cell.listing.id());
            if !is_indexed(&self.semantic_by_listing, &cell.origin, &listing_key) {
                let name = (cell.origin.clone(), listing_key);
                if snapshot.listing(&name).is_some() {
                    to_refresh.insert(name);
                }
            }
        }
        for name in snapshot.changed_keys() {
            if !is_indexed(&self.semantic_by_listing, &name.0, &name.1)
                && snapshot.listing(name).is_some()
            {
                to_refresh.insert(name.clone());
            }
        }
        for holding in &snapshot.bankroll.holdings {
            if !is_indexed(&self.semantic_by_listing, &holding.origin, &holding.holding.listing) {
                to_refresh.insert((holding.origin.clone(), holding.holding.listing.clone()));
            }
        }
        for working in &snapshot.bankroll.working_orders {
            let listing_key = view::scoped_key(working.listing.id());
            if !is_indexed(&self.semantic_by_listing, &working.origin, &listing_key) {
                to_refresh.insert((working.origin.clone(), listing_key));
            }
        }
        for ((origin, _), rfq) in view.view.open_rfqs() {
            let listing_key = view::scoped_key(rfq.listing.id());
            if !is_indexed(&self.semantic_by_listing, origin, &listing_key) {
                to_refresh.insert((origin.clone(), listing_key));
            }
        }

        let mut agreement_digests: Vec<Vec<u8>> = Vec::new();
        let mut changed_sources: Vec<Key> = Vec::new();
        if let Some(changes) = changes {
            for key in &changes.listings {
                if let Some(origins) = self.semantic_by_listing.get(key) {
                    for origin in origins {
                        to_refresh.insert((origin.clone(), key.clone()));
                    }
                }
                for name in snapshot.index.names_for_listing(key) {
                    if snapshot.listing(name).is_some() {
                        to_refresh.insert(name.clone());
                    }
                }
            }
            for anc_key in &changes.agreements {
                let anc_ag = Agreement::of(Name::of(&anc_key.0, &anc_key.1));
                let ak = view::declaration_key(b'A', anc_ag.id());
                if self.semantic_snap.declared.contains_key(&ak) {
                    agreement_digests.push(ak.clone());
                }
                if let Some(children) = self.semantic_by_ancestor.get(&ak) {
                    to_refresh.extend(children.iter().cloned());
                }
            }
            changed_sources.extend(changes.sources.iter().cloned());
        }

        let next_future = if self.semantic_cut != cut
            || self.semantic_snap.future_structural.iter().any(|t| {
                t.effective_from
                    .iter()
                    .chain(&t.effective_until)
                    .filter_map(instant_u64_ns)
                    .any(|b| b <= wall_ns)
            }) {
            let candidate = collect_future_structural(view, wall_ns);
            (candidate != self.semantic_snap.future_structural).then_some(candidate)
        } else {
            None
        };

        if next_future.is_some() {
            // Future structural term boundaries changed: rebuild cleanly so per-listing
            // `term_boundaries` stay exact across every active market.
            let (snap, by_listing, by_ancestor) =
                build_semantic_ledger_snap_indexed(view, snapshot, wall_ns);
            self.semantic_snap = snap;
            self.semantic_by_listing = by_listing;
            self.semantic_by_ancestor = by_ancestor;
            self.semantic_cut = cut;
            return;
        }

        if !to_refresh.is_empty()
            || !agreement_digests.is_empty()
            || !changed_sources.is_empty()
        {
            let snap = Arc::make_mut(&mut self.semantic_snap);
            if !to_refresh.is_empty() {
                let mut resolver = view.view.listing_resolver();
                for (origin, listing_key) in to_refresh {
                    refresh_semantic_listing(
                        view,
                        &mut resolver,
                        snap,
                        &mut self.semantic_by_listing,
                        &mut self.semantic_by_ancestor,
                        origin,
                        listing_key,
                    );
                }
            }
            for ak in agreement_digests {
                if let Some(ad) = view.view.semantic_declared(&ak) {
                    snap.declared.insert(ak, ad);
                } else {
                    snap.declared.remove(&ak);
                }
            }
            for skey in changed_sources {
                let digest = view
                    .view
                    .source_lineages()
                    .get(&skey)
                    .and_then(|lineage| match lineage.resolution() {
                        view::SourceResolution::Active { version, .. } => {
                            let bytes = version.digest.bytes();
                            let mut sha = [0u8; 32];
                            if bytes.len() == sha.len() {
                                sha.copy_from_slice(bytes);
                                Some(sha)
                            } else {
                                None
                            }
                        }
                        view::SourceResolution::Unacquired
                        | view::SourceResolution::NormativeConflict { .. }
                        | view::SourceResolution::Unavailable { .. } => None,
                    });
                match digest {
                    Some(sha) => {
                        snap.sources.insert(skey, sha);
                    }
                    None => {
                        snap.sources.remove(&skey);
                    }
                }
            }
        }
        self.semantic_cut = cut;
    }

    /// Everything the pricing worker reads at the view's cut, for a market read at `issued`.
    /// `None` where no pool is funded: there is nothing to decide with.
    fn freeze(&mut self, view: &Folded, compiler: &mut Compiler, issued: view::Stamp, sleeves: &SleeveLedger) -> Result<Option<Fold>, String> {
        let cut = view.cut_u64();
        let custody = view.last_stamp().ok_or("decision without a receipt stamp")?;
        let bankroll = self.bankroll.freeze(view, compiler, numeraire(), issued, &self.current)?;
        let ledgers = ledger_report(&view.view, &bankroll)?;
        if bankroll.pools.is_empty() {
            if !ledgers.is_empty() {
                eprintln!("decide cut {cut} has no funded pool: {}", Value::Array(ledgers));
            }
            return Ok(None);
        }
        let equity = account_equity(&view.view, &bankroll);
        let realized_cash = sleeves.realized_cash(&view.view);
        let profile = std::env::var_os("SEMARB_DESK_PROFILE").is_some();
        let snapshot = self.projector.advance(view, Arc::new(bankroll), Arc::clone(&self.current), issued)?;
        if profile {
            let (proj_books, proj_ticks, proj_claims, proj_roster) = self.projector.audit_counts();
            log_mem_audit("after_projector", cut, json!({
                "proj_books": proj_books,
                "proj_ticks": proj_ticks,
                "proj_claims": proj_claims,
                "proj_roster": proj_roster,
            }));
        }
        self.update_semantic_snap(view, &snapshot, cut, issued.wall_ns);
        if profile {
            log_mem_audit("after_semantic_snap", cut, json!({
                "sem_declared": self.semantic_snap.declared.len(),
                "sem_ancestors": self.semantic_snap.ancestors.len(),
            }));
        }
        let semantic = Arc::clone(&self.semantic_snap);
        Ok(Some(Fold { snapshot, semantic, custody, ledgers, equity, realized_cash, reset: std::mem::take(&mut self.reset) }))
    }
}

/// A refused order input names its venue, what carries its clock (the book's
/// capture connection, the book's own stamp, or a quote) and how long that
/// clock had been quiet at the read, in whole-second powers of two. The
/// funnel then tells a quiet book on a live connection from a dead one.
fn input_refusal(why: String, origin: &str, carrier: &str, quiet_ns: Option<u64>) -> String {
    let quiet = match quiet_ns {
        Some(ns) => {
            let secs = Duration::from_nanos(ns).as_secs();
            match 1u64.checked_shl(u64::BITS - secs.leading_zeros()) {
                Some(bound) => format!("quiet under {bound} s"),
                None => format!("quiet {secs} s"),
            }
        }
        None => "no clock".to_owned(),
    };
    format!("{why} at {origin}, {carrier}, {quiet}")
}

#[allow(clippy::too_many_arguments)]
fn prepare_at(
    fold: &Fold,
    compiler: &mut Compiler,
    evidence: EvidenceRef<'_>,
    kinds: &mut BTreeMap<String, u64>,
    chain: [u8; 32],
    ledger: &Ledger,
    deadline_monotonic_ns: u64,
    change: Option<Arc<conditional::Change>>,
    replay_after: Option<usize>,
    state: &mut EconomicState,
    reaction: Option<(&mut reaction::Snapshot, Duration)>,
) -> Result<Option<Valuation>, String> {
    let cursor = evidence.cursor.clone();
    match prepare_at_mode(
        fold,
        compiler,
        evidence,
        kinds,
        chain,
        ledger,
        deadline_monotonic_ns,
        change,
        replay_after,
        state,
        reaction,
        DispatchMode::Single,
    )? {
        Some(PreparedWork::Single(search)) => Ok(Some(Box::new(move || {
            let finalize = search()?;
            finalize(cursor)
        }))),
        Some(PreparedWork::Islands(_)) => Err("unexpected island work in single mode".into()),
        None => Ok(None),
    }
}

#[allow(clippy::too_many_arguments)]
fn prepare_islands_at(
    fold: &Fold,
    compiler: &mut Compiler,
    evidence: EvidenceRef<'_>,
    kinds: &mut BTreeMap<String, u64>,
    chain: [u8; 32],
    ledger: &Ledger,
    deadline_monotonic_ns: u64,
    change: Option<Arc<conditional::Change>>,
    replay_after: Option<usize>,
    state: &mut EconomicState,
    reaction: (&mut reaction::Snapshot, Duration),
    tracker: &mut IslandTracker,
) -> Result<Vec<IslandWork>, String> {
    let reaction_base = reaction.0.publication();
    match prepare_at_mode(
        fold,
        compiler,
        evidence,
        kinds,
        chain,
        ledger,
        deadline_monotonic_ns,
        change,
        replay_after,
        state,
        Some(reaction),
        DispatchMode::Islands {
            tracker,
            reaction_base: &reaction_base,
        },
    )? {
        Some(PreparedWork::Islands(works)) => Ok(works),
        Some(PreparedWork::Single(_)) => Err("unexpected single work in island mode".into()),
        None => Ok(Vec::new()),
    }
}

fn log_mem_audit(stage: &str, cut: u64, counts: Value) {
    // classified(wire_fact): Linux procfs `/proc/self/status` reports memory fields in KiB (1024 KiB = 1 MiB)
    const KIB_PER_MIB: u64 = 1024;
    let mut rss_anon_mib: Option<u64> = None;
    let mut rss_shmem_mib: Option<u64> = None;
    let mut vm_size_mib: Option<u64> = None;
    if let Ok(text) = std::fs::read_to_string("/proc/self/status") {
        for line in text.lines() {
            let Some((label, rest)) = line.split_once(':') else {
                continue;
            };
            let Some(tok) = rest.split_whitespace().next() else {
                continue;
            };
            let Ok(kib) = tok.parse::<u64>() else {
                continue;
            };
            let mib = kib / KIB_PER_MIB;
            match label.trim() {
                "RssAnon" => rss_anon_mib = Some(mib),
                "RssShmem" => rss_shmem_mib = Some(mib),
                "VmSize" => vm_size_mib = Some(mib),
                _ => {}
            }
        }
    }
    eprintln!(
        "mem_audit {}",
        json!({
            "stage": stage,
            "cut": cut,
            "rss_anon_mib": rss_anon_mib,
            "rss_shmem_mib": rss_shmem_mib,
            "vm_size_mib": vm_size_mib,
            "counts": counts,
        })
    );
}

#[allow(clippy::too_many_arguments)]
fn prepare_at_mode(
    fold: &Fold,
    compiler: &mut Compiler,
    evidence: EvidenceRef<'_>,
    kinds: &mut BTreeMap<String, u64>,
    chain: [u8; 32],
    ledger: &Ledger,
    deadline_monotonic_ns: u64,
    change: Option<Arc<conditional::Change>>,
    replay_after: Option<usize>,
    state: &mut EconomicState,
    reaction: Option<(&mut reaction::Snapshot, Duration)>,
    mode: DispatchMode<'_>,
) -> Result<Option<PreparedWork>, String> {
    let snapshot = &fold.snapshot;
    let cut = snapshot.cut;
    if evidence.cut > cut {
        return Err("evidence read past the decision's cut".into());
    }
    if fold.reset {
        *state = EconomicState::default();
    }
    let (lowered, fills, rewards) = (evidence.lowered, evidence.fills, evidence.rewards);
    let books = Arc::clone(&snapshot.index);
    let custody = fold.custody;
    let issued = match evidence.market.as_ref() {
        Some(read) => read.at(custody)?,
        None => custody,
    };
    // Live authority runs on the capture clock. Timed shadow starts its
    // simulated clock before freezing the books. Replay has no wall budget.
    let read_at = match &change {
        Some(_) if evidence.market.is_some() => {
            let now = Instant::now();
            let elapsed = tape::clock::now().monotonic_ns.checked_sub(issued.monotonic_ns)
                .ok_or("valuation clock precedes market read")?;
            Some(now.checked_sub(Duration::from_nanos(elapsed)).ok_or("valuation clock underflow")?)
        }
        Some(signal) => signal.shadow_read,
        None => None,
    };
    let now = view::terms::utc_from_wall_ns(issued.wall_ns);
    let at_ns = now.ticks_ns().to_q();
    let bankroll = Arc::clone(&snapshot.bankroll);
    let ledgers = fold.ledgers.clone();
    let cash = bankroll.total_liquid_numeraire()?.to_q();
    let equity = fold.equity.clone();
    let rate = ledger.rate(&equity, &at_ns)?;
    // A realized change in account equity is a performance observation.
    // Opportunity costs come from marginal constraints on today's actions.
    let rates = BTreeMap::new();
    let t0 = Instant::now();
    let t_anchors = Instant::now();
    let anchors = rewards.anchors(snapshot, &now, issued.monotonic_ns, &mut state.rewards);
    let t_menu = Instant::now();
    let mut scoped = Scoped::from_snapshot(snapshot, compiler, lowered, chain, &bankroll, &anchors, issued, &mut state.menus)?;
    let t1 = Instant::now();
    let profile_mem = std::env::var_os("SEMARB_DESK_PROFILE").is_some();
    if profile_mem {
        let (warm_scopes, world_grids, prior_domains, slot_names) = state.menus.audit_counts();
        log_mem_audit("after_menus", cut, json!({
            "scoped_menus": scoped.menus.len(),
            "warm_scopes": warm_scopes,
            "world_grids": world_grids,
            "prior_domains": prior_domains,
            "slot_names": slot_names,
        }));
    }
    // `K`: the observation head over published fixing series (CF Benchmarks, etc.), the second
    // source of the desk's risk (`source_risk(1)`).
    let Forecast {
        delta: forecast_delta,
        refusals: obs_refused,
        regions: fixings,
        dependencies,
        conditional,
        by_engine,
    } = evidence.obs.laws_incremental(
        lowered, &scoped, issued, kinds, snapshot, (cut, Some(custody)), state.menus.delta(), evidence.semantic_delta,
    )?;
    let t_observed = Instant::now();
    if profile_mem {
        log_mem_audit("after_forecast", cut, json!({
            "forecast_segs": forecast_delta.segments().len(),
            "forecast_replaced": forecast_delta.replacements.len(),
            "conditional": conditional.len(),
            "fixings": fixings.len(),
        }));
    }
    state.forecast_deadline = forecast_delta.next_deadline();
    for (reason, n) in obs_refused {
        *scoped.refusals.entry(reason).or_default() += n;
    }
    let issued_at = issued.monotonic_ns;
    let observation_digest = evidence.obs.digest();
    let mut times = InputTimes::from_clocks(Arc::clone(&books.clocks));
    let refresh = match &reaction {
        Some((_, elapsed)) => *elapsed,
        None => Duration::ZERO,
    };
    // `K`: System One's credal factors at their counts, the third source (`source_risk(2)`).
    let t_system_start = Instant::now();
    let system = state.system_laws.at(lowered, kinds)?;
    let credal = system.credal.clone();
    for (reason, n) in &system.refusals {
        *scoped.refusals.entry(reason.clone()).or_default() += *n;
    }
    let system_elapsed = t_system_start.elapsed();
    let (replacements, mut conditional_keys) =
        collect_replacements(&conditional, &times, issued.monotonic_ns);
    if !conditional.is_empty() {
        for law in &credal.laws {
            if let desk::outcome::credal::Law::Combination { output, .. } = law {
                conditional_keys.insert(output);
            }
        }
    }
    // Every price/size on a native ladder uses the same evidence clocks.
    // Limit-dependent guard values are built from the actual selected leg.
    // RFQs carry their own evidence even on the same agreement.
    let mut listings = conditional::Listings::new();
    let mut obs_keys = std::collections::HashSet::<(&str, &Key)>::with_capacity(
        dependencies.len() + fixings.len() + replacements.len(),
    );
    let mut obs_origins = std::collections::HashSet::<&str>::new();
    for (o, k) in dependencies.keys().chain(fixings.keys()) {
        obs_keys.insert((o.as_str(), k));
        obs_origins.insert(o.as_str());
    }
    for &(o, k) in replacements.keys() {
        obs_keys.insert((o, k));
        obs_origins.insert(o);
    }
    let context = InputContext {
        books: &books, fixings: &fixings, dependencies: &dependencies, issued,
        replacements: &replacements, obs_keys,
    };
    times.makers = state
        .inputs
        .begin(|slot| state.menus.name(slot), state.menus.delta(), issued.monotonic_ns);
    state.menus.require_inputs(
        &mut scoped,
        |leg, joint| {
            let mut eval = |observed: Option<u64>, known_obs: Option<bool>, maker_sides: Option<(bool, bool)>, slot: usize| {
                let learned_sides = times
                    .require_current_inner(&context, &leg.origin, &leg.listing, observed, leg, joint, known_obs, maker_sides)
                    .map_err(|why| {
                        let key = (leg.origin.clone(), leg.listing.clone());
                        let carrier = match (&leg.quote, books.clocks.shared_clock(&key)) {
                            (Some(_), _) => "quote",
                            (None, Some(_)) => "connection",
                            (None, None) => "own stamp",
                        };
                        let quiet = match observed {
                            Some(ns) => issued.monotonic_ns.checked_sub(ns),
                            None => None,
                        };
                        input_refusal(why, &leg.origin, carrier, quiet)
                    })?;
                Ok((slot, learned_sides))
            };
            if leg.quote.is_some() {
                let slot = state.inputs.alloc_slot();
                return eval(None, None, None, slot).map(|(slot, _)| slot);
            }
            state.inputs.check_with(
                (&leg.origin, &leg.listing),
                &books,
                leg.mode.immediate(),
                leg.side == Side::Buy,
                joint,
                || {
                    obs_origins.contains(leg.origin.as_str())
                        && context.obs_keys.contains(&(leg.origin.as_str(), &leg.listing))
                },
                |observed, is_obs, maker_sides, slot| eval(observed, Some(is_obs), maker_sides, slot),
            )
        },
        |leg| {
            if !conditional_keys.is_empty() && conditional_keys.contains(&leg.listing) {
                listings.entry(leg.listing.clone()).or_default().insert(leg.origin.clone());
            }
        },
    );
    state.inputs.finish(&times.makers);
    times.dispatch = state.menus.dispatch_order_counts(&scoped, fills.kinds());
    let menu = menu_digest(&scoped);
    let obs_law_count = forecast_delta.law_count();
    if let Some((snapshot, _)) = reaction {
        snapshot.freeze(&scoped, menu, Arc::clone(&books.clocks))?;
    }
    let t_inputs = Instant::now();
    // Pricing and arrival share the same contingent settlement coordinates.
    let mut active_only = CredalSet::vacuous();
    let t_fills = Instant::now();
    let (fill_laws, refused) = match fills {
        FillRead::Live(live) => {
            live.laws_indexed(snapshot, &scoped, &forecast_delta, &books, &mut state.fills, &evidence.routes)?
        }
        FillRead::Owned(owned) => {
            owned.laws_indexed(&scoped, &forecast_delta, &mut state.fills, issued.monotonic_ns)?
        }
    };
    for (reason, n) in refused {
        *scoped.refusals.entry(reason).or_default() += n;
    }
    let fill_law_count = fill_laws.law_count();
    if profile_mem {
        let (fill_segs, fill_bands) = state.fills.audit_counts();
        log_mem_audit("after_fills", cut, json!({
            "fill_laws": fill_law_count,
            "fill_segs": fill_segs,
            "fill_bands": fill_bands,
        }));
    }

    // Latent reads and incentives are contemporaneous. Only the settlement
    // and fill prefix can be conditioned on a future observation.
    let branch_laws = credal.laws.len() + obs_law_count + fill_law_count;
    // Read only the public questions matching this valuation. A vacuous
    // law has no authority and confers no sleeve attribution.
    let zstar_history = evidence.zstar_reads.and_then(|r| r.citation);
    let (zstar, crossing) = match evidence.zstar_reads {
        Some(source) if evidence.sleeves.is_active(Sleeve::ZStarLatent) =>
            source.applicable(snapshot, issued.monotonic_ns, evidence.disputes),
        Some(_) | None => (Vec::new(), None),
    };
    state.forecast_deadline.0 = state.forecast_deadline.0.into_iter().chain(crossing).min();
    let zstar_law_count: usize = zstar.iter().map(|b| b.constraints.laws.len()).sum();
    // Retained reward and adverse fills refer to the same exposure horizon.
    let t_rewards = Instant::now();
    let (reward_laws, refused) = match fills {
        FillRead::Live(live) => rewards.laws(
            snapshot, &scoped, live, &at_ns, state.menus.admission(), &mut state.rewards,
        )?,
        FillRead::Owned(owned) => rewards.laws_with_evidence(
            snapshot, &scoped, owned, &at_ns, state.menus.admission(), &mut state.rewards,
        )?,
    };
    for (reason, n) in refused {
        *scoped.refusals.entry(reason).or_default() += n;
    }
    for (reason, n) in rewards.refusal_counts() {
        *scoped.refusals.entry(reason).or_default() += n;
    }
    let reward_law_count = reward_laws.laws.len();
    let incentives: Vec<desk::outcome::credal::Accrual> = reward_laws.laws.iter().filter_map(|law| {
        if let desk::outcome::credal::Law::Accrual(credit) = law {
            Some((**credit).clone())
        } else {
            None
        }
    }).collect();
    active_only = active_only.with(reward_laws);

    let admissions = Arc::clone(&state.admissions);
    let selection_limit = evidence.selection_limit;
    let replay_refined = evidence.replay_refined;
    let interrupted_branches = evidence.interrupted_branches;
    let repriced_branches = evidence.repriced_branches;
    let market_blobs = evidence.market_blobs;
    let mut ev_obj = json!({
        "cut": evidence.cut,
        "gaps": evidence.gaps,
        "counts": hex(&evidence.digest),
        "semantic_next": evidence.semantic_next,
        "semantic_publication": evidence.semantic_publication,
        "seed": evidence.seed_digest.map(|d| hex(&d)),
    });
    if evidence.semantic_origin > 0 {
        ev_obj["semantic_origin"] = json!(evidence.semantic_origin);
    }
    if evidence.semantic_evict_ended {
        ev_obj["semantic_evict_ended"] = json!(true);
    }
    if let Some(heads) = evidence.heads {
        if heads.next() != cut || heads.chain() != chain {
            return Err("decision does not name its joined ledger prefix".into());
        }
        ev_obj["catalog"] = json!({"next": heads.catalog.next, "chain": hex(&heads.catalog.chain)});
        ev_obj["custody"] = json!({"next": heads.custody.next, "chain": hex(&heads.custody.chain)});
    }
    // Carry the immutable schedule through the search. Materialization
    // belongs to the single result selected for recording.
    let market_read = evidence.market;
    let semantic_revision = evidence.semantic_delta.revision;
    let semantic_revision_claims = evidence.semantic_delta.changed_claims.len();
    let semantic_lowered_claims = evidence.semantic_delta.lowered_claims;
    let semantic_guards = state.semantic_support.build(
        &fold.semantic,
        lowered,
        semantic_revision,
        issued.wall_ns,
    );
    let system_one = lowered_summary(&evidence.census, &evidence.totals, lowered, branch_laws + active_only.laws.len() + zstar_law_count);
    let sleeves = evidence.sleeves.clone();
    let realized_cash = fold.realized_cash.clone();
    let series = evidence.obs.paths.len();
    let fill_kinds = fills.kinds().len();
    let unmeasured = fills.unmeasured();
    let programs = rewards.programs();
    let reward_kinds = rewards.kinds().len();
    let t1b = Instant::now();
    if profile_mem {
        let (reward_scores, reward_anchors, reward_owners) = state.rewards.audit_counts();
        log_mem_audit("after_rewards", cut, json!({
            "reward_laws": reward_law_count,
            "reward_scores": reward_scores,
            "reward_anchors": reward_anchors,
            "reward_owners": reward_owners,
            "sem_declared": fold.semantic.declared.len(),
            "sem_ancestors": fold.semantic.ancestors.len(),
            "lowered_claims": semantic_lowered_claims,
        }));
    }
    if std::env::var_os("SEMARB_JOINT_PROFILE").is_some() {
        eprintln!(
            "decision {cut} menu {:?} pricing {:?} fills {fill_law_count} rewards {reward_law_count} observations {obs_law_count} latent {zstar_law_count}",
            t1 - t0, refresh + (t1b - t1)
        );
    }
    let amounts = state.amounts.clone();
    let funding = state.funding.clone();
    let cancel = scoped.menus.iter().any(|menu| !menu.working.is_empty());
    let expiry = times.search_expiry(read_at, issued.monotonic_ns, cancel, deadline_monotonic_ns)?;
    if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
        let edits = state.menus.admission();
        let window = |immediate| {
            let cap = deadline_monotonic_ns;
            let remaining = |end: u64| {
                let end = if cap == 0 { end } else { end.min(cap) };
                end.checked_sub(issued.monotonic_ns)
            };
            json!({
                "remaining_ns": times.horizons[usize::from(immediate)]
                    .map(|(low, high)| (remaining(low), remaining(high))),
            })
        };
        eprintln!("desk {}", json!({
            "cut":cut, "authority":expiry.zip(read_at).map(|(end, start)| end.duration_since(start).as_secs_f64()),
            "immediate":window(true), "resting":window(false),
            "elapsed":read_at.map(|start| start.elapsed().as_secs_f64()),
            "anchors":(t_menu - t_anchors).as_secs_f64(), "menu":scoped.timing,
            "forecast":(t_observed - t1).as_secs_f64(), "inputs":(t_inputs - t_observed - system_elapsed).as_secs_f64(),
            "system":system_elapsed.as_secs_f64(), "fills":(t_rewards - t_fills).as_secs_f64(),
            "rewards":(t1b - t_rewards).as_secs_f64(),
            "input_checks":{"visited":state.inputs.visited, "evaluated":state.inputs.checked,
                "clock_reads":state.inputs.reads, "invalidated_books":state.inputs.changed},
            "admitted_batches":{"visited":edits.len, "replaced":edits.changed.len(), "unchanged":edits.len-edits.changed.len()},
            "forecast_segments":{"current":forecast_delta.segments().len(), "replaced":forecast_delta.replacements.len(),
                "withdrawn":forecast_delta.removed.len()},
        }));
    }
    let meta = Arc::new(FinalizeMeta {
        sleeves,
        times,
        ev_obj,
        system_one,
        incentives,
        by_engine,
        amounts,
        market_read,
        market_blobs,
        cash,
        at_ns,
        rate,
        equity,
        ledgers,
        realized_cash,
        series,
        fill_kinds,
        unmeasured,
        programs,
        reward_kinds,
        obs_law_count,
        fill_law_count,
        reward_law_count,
        zstar_law_count,
        zstar_history,
        semantic_revision,
        semantic_revision_claims,
        semantic_lowered_claims,
        observation_digest,
        issued,
        issued_at,
        chain,
        cut,
        menus_secs: (t1 - t0).as_secs_f64(),
        credal_secs: (refresh + (t1b - t1)).as_secs_f64(),
        refresh_secs: refresh.as_secs_f64(),
        t1b,
    });
    let shared = Arc::new(SharedPricing {
        funding,
        credal,
        forecast_delta,
        fill_laws,
        zstar,
        active_only,
        anchors,
        conditional: conditional.to_vec(),
        listings,
        admissions,
        rates,
        fixings,
        dependencies,
        semantic_guards,
        deadline_monotonic_ns,
        selection_limit,
        replay_refined,
        interrupted_branches,
        repriced_branches,
        expiry,
        replay_after,
        meta,
    });
    match mode {
        DispatchMode::Single => {
            let funding = Arc::clone(&shared.funding);
            let admissions = Arc::clone(&shared.admissions);
            let search = build_island_search(
                shared,
                scoped,
                (*bankroll).clone(),
                None,
                menu,
                change,
                funding,
                admissions,
            );
            Ok(Some(PreparedWork::Single(search)))
        }
        DispatchMode::Islands { tracker, reaction_base } => {
            if fold.reset {
                tracker.reset();
            }
            let laws = desk::outcome::joint::LawBook::with_forecast(
                &shared.credal.laws,
                &shared.forecast_delta,
                &shared.fill_laws,
                shared
                    .zstar
                    .iter()
                    .flat_map(|b| &b.constraints.laws)
                    .chain(&shared.active_only.laws),
            );
            let islands = partition_islands(&scoped, &bankroll, &laws);
            drop(laws);
            let mut claim_origins: BTreeMap<Key, Vec<String>> = BTreeMap::new();
            for menu in &scoped.menus {
                for claim in &menu.domain.claims {
                    let list = claim_origins.entry(claim.listing.clone()).or_default();
                    if !list.iter().any(|o| o == &claim.origin) {
                        list.push(claim.origin.clone());
                    }
                }
            }
            let delta = state.menus.delta();
            let mut dirty_origins: BTreeSet<String> = BTreeSet::new();
            for (origin, _) in delta.changed_slot_names.values() {
                dirty_origins.insert(origin.clone());
            }
            for (origin, _) in &delta.changed_drivers {
                dirty_origins.insert(origin.clone());
            }
            for (origin, _) in &delta.changed_claims {
                dirty_origins.insert(origin.clone());
            }
            for key in &delta.changed_listings {
                if let Some(origins) = claim_origins.get(key) {
                    dirty_origins.extend(origins.iter().cloned());
                }
            }
            for key in &evidence.semantic_delta.changed_claims {
                let claim_key = (key.registry.as_bytes().to_vec(), key.code.as_bytes().to_vec());
                if let Some(origins) = claim_origins.get(&claim_key) {
                    dirty_origins.extend(origins.iter().cloned());
                }
            }
            if !delta.changed_series.is_empty() {
                for ((origin, _), guards) in shared.dependencies.iter() {
                    if guards.iter().any(|guard| match &guard.source {
                        view::GuardSource::Stream { party, quantity } => delta
                            .changed_series
                            .contains(&(view::scoped_key(party.id()), view::scoped_key(quantity.id()))),
                        view::GuardSource::Book { .. } => false,
                    }) {
                        dirty_origins.insert(origin.clone());
                    }
                }
            }
            tracker.diff_bankroll(&bankroll, &mut dirty_origins);
            tracker.diff_zstar(&shared.zstar, &mut dirty_origins);
            let mut next_seen: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
            let mut active_origins: BTreeSet<String> = BTreeSet::new();
            let mut works: Vec<IslandWork> = Vec::new();
            for island in islands {
                let is_new = !tracker.seen_islands.contains_key(&island.scope_key);
                let is_dirty = is_new
                    || island.origins.iter().any(|o| dirty_origins.contains(o));
                active_origins.extend(island.origins.iter().cloned());
                next_seen.insert(island.scope_key.clone(), island.origins.clone());
                if !is_dirty {
                    continue;
                }
                let island_menu = menu_digest(&island.scoped);
                let mut island_snap = reaction_base.publication();
                island_snap.freeze(&island.scoped, island_menu, Arc::clone(&books.clocks))?;
                // Each island gets its OWN independent `conditional::Change` and dedicated
                // `(FundingState, Selections)` warm solver cache so concurrent islands never
                // interrupt or evict each other's solver geometry/frontier caches.
                let island_change = Arc::new(conditional::Change::default());
                let (island_funding, island_admissions) = tracker.cache_for(&island.scope_key);
                let search = build_island_search(
                    Arc::clone(&shared),
                    island.scoped,
                    island.bankroll,
                    Some(island.origins),
                    island_menu,
                    Some(Arc::clone(&island_change)),
                    island_funding,
                    island_admissions,
                );
                works.push(IslandWork {
                    scope_key: island.scope_key,
                    search,
                    snapshot: island_snap,
                    change: Some(island_change),
                });
            }
            // Any previously active island whose origins disappeared completely emits a scoped
            // Hold on its own `scope_key` so its grants revoke without touching other venues.
            let retired_scopes: Vec<(String, BTreeSet<String>)> = tracker
                .seen_islands
                .iter()
                .filter(|(_, old_origins)| old_origins.iter().all(|o| !active_origins.contains(o)))
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect();
            for (old_scope, old_origins) in retired_scopes {
                let empty_scoped = Scoped {
                    cut: scoped.cut,
                    chain: scoped.chain,
                    menus: Vec::new(),
                    refusals: BTreeMap::new(),
                    timing: scoped.timing.clone(),
                };
                let empty_bankroll = bankroll.for_origins(&old_origins);
                let hold_menu = menu_digest(&empty_scoped);
                let mut hold_snap = reaction_base.publication();
                hold_snap.freeze(&empty_scoped, hold_menu, Arc::clone(&books.clocks))?;
                let (island_funding, island_admissions) = tracker.cache_for(&old_scope);
                let search = build_island_search(
                    Arc::clone(&shared),
                    empty_scoped,
                    empty_bankroll,
                    Some(old_origins),
                    hold_menu,
                    None,
                    island_funding,
                    island_admissions,
                );
                works.push(IslandWork {
                    scope_key: old_scope,
                    search,
                    snapshot: hold_snap,
                    change: None,
                });
            }
            tracker.caches.retain(|scope, _| next_seen.contains_key(scope));
            tracker.seen_islands = next_seen;
            if profile_mem {
                log_mem_audit("after_islands", cut, json!({
                    "works": works.len(),
                    "island_caches": tracker.cache_count(),
                }));
            }
            Ok(Some(PreparedWork::Islands(works)))
        }
    }
}

/// Lightweight decision-finalization metadata kept across `submit-<scope>` so heavy search
/// structures (`FillLaws`, `ForecastDelta`, `Anchors`, `ConditionalLaw`, `Listings`,
/// `SemanticGuards`, and `Scoped::menus`) drop immediately when `conditional::publish` returns.
struct FinalizeMeta {
    sleeves: SleeveLedger,
    times: InputTimes,
    ev_obj: Value,
    system_one: Value,
    incentives: Vec<desk::outcome::credal::Accrual>,
    by_engine: BTreeMap<String, u64>,
    amounts: Arc<amounts::State>,
    market_read: Option<market::Read>,
    market_blobs: MarketEvidenceMode,
    cash: Q,
    at_ns: Q,
    rate: Option<Q>,
    equity: AccountEquity,
    ledgers: Vec<Value>,
    realized_cash: Vec<Value>,
    series: usize,
    fill_kinds: usize,
    unmeasured: u64,
    programs: usize,
    reward_kinds: usize,
    obs_law_count: usize,
    fill_law_count: usize,
    reward_law_count: usize,
    zstar_law_count: usize,
    zstar_history: Option<desk::outcome::forecast::reader::Citation>,
    semantic_revision: u64,
    semantic_revision_claims: usize,
    semantic_lowered_claims: usize,
    observation_digest: [u8; 32],
    issued: view::Stamp,
    issued_at: u64,
    chain: [u8; 32],
    cut: u64,
    menus_secs: f64,
    credal_secs: f64,
    refresh_secs: f64,
    t1b: Instant,
}

struct SharedPricing {
    funding: Arc<desk::outcome::joint::FundingState>,
    credal: Arc<CredalSet>,
    forecast_delta: desk::outcome::observation::ForecastDelta,
    fill_laws: desk::outcome::fills::FillLaws,
    zstar: Vec<Arc<desk::outcome::forecast::reader::Bound>>,
    active_only: CredalSet,
    anchors: desk::outcome::reward::Anchors,
    conditional: Vec<desk::outcome::observation::ConditionalLaw>,
    listings: conditional::Listings,
    admissions: Arc<conditional::Selections>,
    rates: BTreeMap<(String, String, Key), Q>,
    fixings: Arc<Fixings>,
    dependencies: Arc<BTreeMap<(String, Key), Vec<QuoteGuard>>>,
    semantic_guards: SemanticGuards,
    deadline_monotonic_ns: u64,
    selection_limit: Option<usize>,
    replay_refined: bool,
    interrupted_branches: Vec<usize>,
    repriced_branches: BTreeMap<usize, usize>,
    expiry: Option<Instant>,
    replay_after: Option<usize>,
    meta: Arc<FinalizeMeta>,
}

#[allow(clippy::too_many_arguments)]
fn build_island_search(
    shared: Arc<SharedPricing>,
    scoped: Scoped,
    bankroll: BankrollState,
    scope_origins: Option<BTreeSet<String>>,
    menu: [u8; 32],
    change: Option<Arc<conditional::Change>>,
    funding: Arc<desk::outcome::joint::FundingState>,
    admissions: Arc<conditional::Selections>,
) -> IslandSearch {
    conditional::valuation(move |ready| {
        let valid = desk::outcome::credal::OrderRef::validity(
            shared.zstar.iter().map(|b| (&b.order, b.until)),
        );
        let forecast_until = |col: &Column| col.unit.iter().filter_map(&valid).min();
        let sleeve_of = |col: &Column| -> Sleeve {
            if forecast_until(col).is_some() {
                return Sleeve::ZStarLatent;
            }
            match col.kind {
                ActKind::RfqQuote => Sleeve::MveRfq,
                ActKind::ConversionCircuit | ActKind::CoupledBasket => Sleeve::CrossVenueIntl,
                ActKind::PassiveQuote => {
                    if let Some(leg) = col.unit.first() {
                        if shared.anchors.contains_quotes(&(
                            leg.origin.clone(),
                            leg.listing.clone(),
                            leg.side == Side::Buy,
                        )) {
                            return Sleeve::LipQuoting;
                        }
                    }
                    Sleeve::SpreadMm
                }
                ActKind::Take => Sleeve::CryptoUpstream,
                ActKind::UnwindPosition | ActKind::Hold | ActKind::CancelOrder => Sleeve::SpreadMm,
            }
        };
        let laws = desk::outcome::joint::LawBook::with_forecast(
            &shared.credal.laws,
            &shared.forecast_delta,
            &shared.fill_laws,
            shared
                .zstar
                .iter()
                .flat_map(|b| &b.constraints.laws)
                .chain(&shared.active_only.laws),
        );
        let laws = match &scope_origins {
            Some(origins) => laws.for_origins(origins.clone()),
            None => laws,
        };
        let scoped_conditional: Vec<desk::outcome::observation::ConditionalLaw>;
        let contingent_ref: &[desk::outcome::observation::ConditionalLaw] = match &scope_origins {
            Some(origins) => {
                scoped_conditional = shared
                    .conditional
                    .iter()
                    .filter(|branch| branch.claims.iter().all(|(o, _)| origins.contains(o)))
                    .cloned()
                    .collect();
                &scoped_conditional
            }
            None => &shared.conditional,
        };
        let scoped_listings: conditional::Listings;
        let listings_ref: &conditional::Listings = match &scope_origins {
            Some(origins) => {
                scoped_listings = shared
                    .listings
                    .iter()
                    .filter_map(|(k, os)| {
                        let kept: BTreeSet<String> = os
                            .iter()
                            .filter(|o| origins.contains(*o))
                            .cloned()
                            .collect();
                        (!kept.is_empty()).then_some((k.clone(), kept))
                    })
                    .collect();
                &scoped_listings
            }
            None => &shared.listings,
        };
        let meta_ref = Arc::clone(&shared.meta);
        conditional::publish(
            conditional::Pricing {
                funding: &funding,
                scoped: &scoped,
                bankroll: &bankroll,
                credal: &laws,
                contingent: contingent_ref,
                listings: listings_ref,
                admissions: &admissions,
                selection_limit: shared.selection_limit,
                replay_refined: shared.replay_refined,
                interrupted_branches: shared.interrupted_branches.clone(),
                repriced_branches: shared.repriced_branches.clone(),
                rates: &shared.rates,
                sleeves: &shared.meta.sleeves,
                sleeve_of: &sleeve_of,
                forecast_until: &forecast_until,
                change,
                expiry: shared.expiry,
                replay_after: shared.replay_after,
                times: &shared.meta.times,
                fixings: &shared.fixings,
                dependencies: &shared.dependencies,
                semantic_guards: &shared.semantic_guards,
                issued: shared.meta.issued,
                menu,
                chain: shared.meta.chain,
                cut: shared.meta.cut,
                deadline_monotonic_ns: shared.deadline_monotonic_ns,
            },
            |bundle| {
                let t2 = Instant::now();
                let meta_fin = Arc::clone(&meta_ref);
                let chosen_acts = decision_acts(
                    &bundle.priced.joint,
                    &bundle.priced.decision,
                    &scoped,
                );
                let scopes_len = scoped.menus.len();
                let menu_stages = scoped.timing.clone();
                let bankroll_fin = bankroll.clone();
                let scope_origins_fin = scope_origins.clone();
                let finalize: FinalizeDecision = Box::new(move |effective_cursor| {
                    let conditional::Bundle {
                        priced,
                        mut requests,
                        mut sleeve_orders,
                        mut branches,
                        acts,
                        active,
                        interrupted,
                        repriced,
                        selection_limit,
                        displaced,
                    } = bundle;
                    let Priced { refined, joint, decision, rates: priced, searches } = priced;
                    let t3 = t2;
                    let mut timing = json!({
                        "issued_monotonic_ns": meta_fin.issued_at,
                        "active_requests": active,
                        "menus": meta_fin.menus_secs,
                        "credal": meta_fin.credal_secs,
                        "execution_index_refresh": meta_fin.refresh_secs,
                        "searches": (t2 - meta_fin.t1b).as_secs_f64(),
                        "decide": (t3 - t2).as_secs_f64(),
                        "columns": joint.columns.len(),
                        "scopes_kept": joint.problem.domain.scopes.len(),
                        "menu_stages": menu_stages,
                        "semantic_revision": meta_fin.semantic_revision,
                        "semantic_revision_claims": meta_fin.semantic_revision_claims,
                        "semantic_lowered_claims": meta_fin.semantic_lowered_claims,
                    });
                    let issuance = effective_cursor
                        .map(|cursor| {
                            issue(
                                cursor,
                                menu,
                                meta_fin.issued,
                                &mut requests,
                                &mut sleeve_orders,
                                &mut branches,
                            )
                        })
                        .transpose()?;
                    let aged_book = InputTimes::aged_flags(&requests);
                    let authorizations = authorize_requests(&mut requests, |request| {
                        let use_book_age = aged_book
                            .get(&request.client_order_id)
                            .copied()
                            .is_some_and(|v| v);
                        meta_fin.times.observed_with_age(
                            request,
                            meta_fin.issued_at,
                            use_book_age,
                        )
                    })?;
                    let mut ev_obj = meta_fin.ev_obj.clone();
                    let mut record = record(
                        &joint,
                        &decision,
                        scopes_len,
                        chosen_acts,
                        menu,
                        meta_fin.chain,
                        meta_fin.cut,
                        &meta_fin.cash,
                        &meta_fin.at_ns,
                        &meta_fin.rate,
                        &requests,
                    );
                    record["economics"] = economics(
                        &joint,
                        &decision,
                        &bankroll_fin,
                        &requests[..active],
                        &meta_fin.incentives,
                        &meta_fin.by_engine,
                        &meta_fin.amounts,
                    )?;
                    if refined {
                        ev_obj["refined_active"] = json!(true);
                    }
                    if let Some(limit) = selection_limit {
                        ev_obj["selection_limit"] = json!(limit);
                    }
                    if let Some(displaced) = displaced {
                        record["displaced_active"] = displaced;
                    }
                    if !repriced.is_empty() {
                        ev_obj["repriced_branches"] = json!(repriced);
                    }
                    if !interrupted.is_empty() {
                        ev_obj["interrupted_branches"] = json!(interrupted);
                    }
                    if !branches.is_empty() {
                        record["branches"] = Value::Array(branches);
                        record["acts"]
                            .as_array_mut()
                            .ok_or("missing decision acts")?
                            .extend(acts);
                    }
                    if let Some(issuance) = issuance {
                        record["issuance"] = json!(issuance);
                    }
                    record["authorizations"] = Value::Array(authorizations);
                    if let Some(ref origins) = scope_origins_fin {
                        record["scope_origins"] = json!(origins);
                    } else if !requests.is_empty() {
                        let req_origins: BTreeSet<&str> =
                            requests.iter().map(|r| r.origin.as_str()).collect();
                        record["scope_origins"] = json!(req_origins);
                    }
                    if !sleeve_orders.is_empty() {
                        let attribution = forecast_orders(
                            sleeve_orders,
                            &requests,
                            active,
                            &record,
                            meta_fin.observation_digest,
                            meta_fin.issued,
                        )?;
                        record["order_attribution"] = json!(attribution);
                    }
                    record["system_one"] = meta_fin.system_one.clone();
                    if decision.timed_out {
                        ev_obj["search_budget_hit"] = json!(true);
                    }
                    if let Some(completed) = decision.interrupted_after {
                        ev_obj["repricing_interrupted_after"] = json!(completed);
                    }
                    let halted = Sleeve::ALL
                        .into_iter()
                        .filter(|&s| !meta_fin.sleeves.is_active(s))
                        .collect::<Vec<_>>();
                    let interrupted = decision.timed_out
                        && requests.is_empty()
                        && record["acts"] == json!([]);
                    let retained_policy = if interrupted && !halted.is_empty() {
                        meta_fin.sleeves.retained_policy()
                    } else {
                        None
                    };
                    if interrupted && (halted.is_empty() || retained_policy.is_some()) {
                        record["retain_grant"] = json!(true);
                    }
                    if let Some(read) = &meta_fin.market_read {
                        let encoding = Instant::now();
                        ev_obj["market"] = match &meta_fin.market_blobs {
                            MarketEvidenceMode::Inline => {
                                serde_json::to_value(read).map_err(|e| e.to_string())?
                            }
                            MarketEvidenceMode::Store(store) => {
                                let raw = serde_json::to_vec(read).map_err(|e| e.to_string())?;
                                let sha256 = store
                                    .put(&raw)
                                    .map_err(|e| format!("store market evidence blob: {e}"))?;
                                let len = u64::try_from(raw.len())
                                    .map_err(|_| "market evidence length overflow")?;
                                json!({
                                    "run": read.run(),
                                    "monotonic_ns": read.monotonic_ns(),
                                    "wall_ns": read.wall_ns(),
                                    "blob": { "sha256": hex(&sha256), "bytes": len },
                                })
                            }
                            MarketEvidenceMode::HashOnly => {
                                let raw = serde_json::to_vec(read).map_err(|e| e.to_string())?;
                                let sha256 = tape::blob::sha256_bytes(&raw);
                                let len = u64::try_from(raw.len())
                                    .map_err(|_| "market evidence length overflow")?;
                                json!({
                                    "run": read.run(),
                                    "monotonic_ns": read.monotonic_ns(),
                                    "wall_ns": read.wall_ns(),
                                    "blob": { "sha256": hex(&sha256), "bytes": len },
                                })
                            }
                        };
                        timing["market_evidence"] = json!(encoding.elapsed().as_secs_f64());
                    }
                    record["evidence"] = ev_obj;
                    let mut capital: BTreeMap<String, String> = BTreeMap::new();
                    for ((origin, account, asset), at) in &priced {
                        if !at.is_zero() {
                            capital.insert(
                                format!(
                                    "{origin} {account} {}:{}",
                                    String::from_utf8_lossy(&asset.0),
                                    String::from_utf8_lossy(&asset.1)
                                ),
                                ratio(at),
                            );
                        }
                    }
                    record["capital"] = json!({
                        "searches": searches,
                        "rates_per_second": capital,
                        "ledgers": meta_fin.ledgers,
                        "exposure_refusals": bankroll_fin.refusals,
                    });
                    record["observation"] = json!({
                        "series": meta_fin.series,
                        "laws": meta_fin.obs_law_count,
                        "by_engine": meta_fin.by_engine,
                    });
                    record["fill_laws"] = json!({
                        "kinds_counted": meta_fin.fill_kinds,
                        "unmeasured_orders": meta_fin.unmeasured,
                        "laws": meta_fin.fill_law_count,
                    });
                    record["rewards"] = json!({
                        "programs": meta_fin.programs,
                        "kinds_counted": meta_fin.reward_kinds,
                        "laws": meta_fin.reward_law_count,
                    });
                    record["sleeves"] = json!({
                        "realized_cash_changes": meta_fin.realized_cash,
                        "open_lots": meta_fin
                            .sleeves
                            .open_lots
                            .values()
                            .map(VecDeque::len)
                            .sum::<usize>(),
                        "pending_orders": meta_fin.sleeves.pending_orders.len(),
                        "halted": halted,
                    });
                    if let Some((seq, clients)) = retained_policy {
                        record["sleeves"]["retained_policy"] =
                            json!({"seq": seq, "clients": clients});
                    }
                    record["zstar"] = json!({"laws": meta_fin.zstar_law_count});
                    if let Some(cited) = &meta_fin.zstar_history {
                        record["zstar"]["history"] = json!(cited);
                    }
                    Ok(Made {
                        clocks: Arc::clone(&meta_fin.times.clocks),
                        plan: None,
                        record,
                        requests,
                        equity: meta_fin.equity.clone(),
                        at_ns: meta_fin.at_ns.clone(),
                        timing,
                    })
                });
                ready
                    .send(Ok(finalize))
                    .map_err(|_| "policy receiver stopped".to_string())?;
                Ok(())
            },
        )?;
        Ok(())
    })
}

/// Bind the very branch used at valuation. Side and terminal payoff
/// cannot identify which interval contains the observed reference.
fn order_guards(
    leg: &desk::outcome::Leg,
    times: &InputTimes,
    regions: Option<&[desk::outcome::observation::FixingRegion]>,
    issued: view::Stamp,
    mut deadline: u64,
) -> Result<(Vec<QuoteGuard>, u64), String> {
    let mut guards = Vec::new();
    if let Some(quote) = &leg.quote {
        guards.extend_from_slice(&quote.guards);
    } else if !leg.mode.immediate() {
        let listing = Agreement::of(Name::of(&leg.listing.0, &leg.listing.1));
        let touch = times
            .makers
            .get(leg.origin.as_str(), &leg.listing)
            .ok_or("maker lacks priced book")?;
        guards.push(touch.guard(&leg.origin, listing, leg.side, &leg.limit)?);
    }
    if let Some(regions) = regions {
        let mut active = regions.iter().filter(|r| r.contains(&r.reference));
        let branch = active.next().ok_or("reference outside certified fixing regions")?;
        if active.next().is_some() {
            return Err("overlapping fixing guards at reference".into());
        }
        let next_ms = u64::try_from(branch.next_sample_ms).map_err(|_| "invalid sample clock")?;
        let remaining = Duration::from_millis(next_ms)
            .checked_sub(Duration::from_nanos(issued.wall_ns))
            .ok_or("fixing guard expired at valuation")?;
        let remaining = u64::try_from(remaining.as_nanos())
            .map_err(|_| "sample clock overflow")?
            .checked_sub(1)
            .ok_or("sample at valuation instant")?;
        let last = issued.monotonic_ns.checked_add(remaining).ok_or("sample deadline overflow")?;
        if last == 0 {
            return Err("sample deadline collides with unset wire deadline".into());
        }
        deadline = if deadline == 0 { last } else { deadline.min(last) };
        guards.push(branch.guard.clone());
    }
    Ok((guards, deadline))
}

/// Compute the certified lower-bound return on newly deployed risk capital for this decision.
fn decision_predicted_return(joint: &Joint, decision: &Decision) -> f64 {
    let Some(gain) = &decision.same_law_lower else {
        return 0.0;
    };
    let gain_f = q_f64(gain);
    if !gain_f.is_finite() || gain_f <= 0.0 {
        return 0.0;
    }
    let bankroll_usd = q_f64(&joint.bankroll.to_q());
    let mut new_risk_usd = 0.0;
    for &c in &decision.changed {
        let delta = decision.units[c].sub(&joint.hold[c]);
        if !delta.is_positive() {
            continue;
        }
        let delta_f = q_f64(&delta);
        let unit_res: f64 = joint.columns[c].debits.iter().map(|(_, amount)| q_f64(amount)).sum();
        new_risk_usd += delta_f * unit_res;
    }
    if new_risk_usd <= 0.0 {
        return 0.0;
    }
    // classified(measured_machine): cap predicted return-on-risk at 1.0 to match e-CUSUM unit scale
    let max_pred = 1.0f64;
    (bankroll_usd * gain_f / new_risk_usd).clamp(0.0, max_pred)
}

#[allow(clippy::too_many_arguments)]
fn requests_with_sleeves(
    joint: &Joint,
    decision: &Decision,
    bankroll: &BankrollState,
    times: &InputTimes,
    fixings: &Fixings,
    dependencies: &BTreeMap<(String, Key), Vec<QuoteGuard>>,
    semantic_guards: &SemanticGuards,
    issued: view::Stamp,
    menu: [u8; 32],
    chain: [u8; 32],
    cut: u64,
    deadline_monotonic_ns: u64,
    sleeve_of: &dyn Fn(&Column) -> Sleeve,
    forecast_until: &dyn Fn(&Column) -> Option<u64>,
    branch: Option<&desk::outcome::observation::ConditionalLaw>,
) -> Result<(Vec<OrderRequest>, Vec<SleeveOrderRecord>), String> {
    let (mut send, cancel) = orders(joint, decision)?;
    times.dispatch.prioritize(&mut send, joint, decision, bankroll, branch.is_some());
    let pred_return = decision_predicted_return(joint, decision);
    let id = |column: usize, leg: usize| {
        let mut h = Sha256::new();
        h.update(menu);
        h.update(column.to_le_bytes());
        h.update(leg.to_le_bytes());
        let digest: [u8; 32] = h.finalize().into();
        hex(&digest[..16])
    };
    let mut out = Vec::new();
    let mut sleeve_orders = Vec::new();
    for (column, leg_index, leg) in send {
        let client_order_id = id(column, if leg.quote.is_some() { 0 } else { leg_index });
        let intent = leg.order_intent()?;
        let pool = bankroll.pool_index(&leg.origin, leg.account.as_deref(), &leg.funding_asset()?)?;
        let funding_account = bankroll.pools[pool].account.clone();
        let is_short_leg = intent.is_short_leg();
        let is_buy = intent.is_buy();
        sleeve_orders.push(SleeveOrderRecord {
            client_order_id: client_order_id.clone(),
            sleeve: if decision.tier == Some(Tier::CertifiedSurplus) {
                Sleeve::CertifiedSurplus
            } else {
                sleeve_of(&joint.columns[column])
            },
            account: funding_account.clone(),
            origin: leg.origin.clone(),
            listing: leg.listing.clone(),
            is_short_leg,
            is_buy,
            complement_scale: leg.complement_scale()?.as_ref().map(q_f64),
            remaining_qty: q_f64(&leg.quantity),
            limit: q_f64(&leg.limit),
            predicted_return: pred_return,
        });
        // Keep attribution for either exercise under the single native client ID.
        if leg.quote.is_some() && leg_index != 0 {
            continue;
        }
        let claim = (leg.origin.clone(), leg.listing.clone());
        let replaced = branch.is_some_and(|b| b.claims.contains(&claim));
        let (mut guards, mut deadline_monotonic_ns) = order_guards(
            &leg, times, if replaced { None } else { fixings.get(&claim).map(Vec::as_slice) },
            issued, deadline_monotonic_ns,
        )?;
        // The act is atomic. Expire all its legs with its earliest
        // supporting forecast, independently of other acts and branches.
        if decision.tier != Some(Tier::CertifiedSurplus) {
            if let Some(until) = forecast_until(&joint.columns[column]) {
                deadline_monotonic_ns = match deadline_monotonic_ns {
                    0 => until,
                    prior => prior.min(until),
                };
            }
        }
        if let Some(inputs) = dependencies.get(&claim).filter(|_| !replaced) {
            guards.extend_from_slice(inputs);
        }
        if let Some(branch) = branch {
            guards.extend_from_slice(&branch.guards);
        }
        let listing = Agreement::of(Name::of(&leg.listing.0, &leg.listing.1));
        let act = match &leg.quote {
            Some(quote) => quote.action(listing),
            None => Act::Enter {
                listing,
                intent,
                quantity: leg.quantity.clone(),
                limit: leg.limit.clone(),
                immediate: leg.mode.immediate(),
                post_only: leg.mode.post_only,
            },
        };
        let contingent = if joint.columns[column].sequential && leg_index > 0 {
            let parent_leg = &joint.columns[column].unit[0];
            let parent_pool = bankroll.pool_index(
                &parent_leg.origin,
                parent_leg.account.as_deref(),
                &parent_leg.funding_asset()?,
            )?;
            let parent_account = bankroll.pools[parent_pool].account.clone();
            let child_lot = leg
                .venue()
                .ok_or("contingent child order lacks venue terms")?
                .terms()
                .least_fill
                .clone();
            Some(view::ContingentParent {
                client_order_id: id(column, 0),
                origin: parent_leg.origin.clone(),
                account: Some(parent_account),
                parent_quantity: parent_leg.quantity.mul(&decision.units[column]),
                child_lot,
            })
        } else {
            None
        };
        let semantic = merge_column_semantic_guard(&joint.columns[column].unit, semantic_guards);
        out.push(OrderRequest {
            client_order_id,
            origin: leg.origin.clone(),
            account: Some(funding_account),
            act,
            deadline_monotonic_ns,
            decision: Some(DecisionRef {
                menu,
                alternative: u64::try_from(column).map_err(|_| "column index")?,
                chain,
                cut,
            }),
            guards,
            contingent,
            semantic,
        });
    }
    for (column, order) in cancel {
        let working = &bankroll.working_orders[order];
        out.push(OrderRequest {
            client_order_id: id(column, usize::MAX),
            origin: working.origin.clone(),
            account: Some(working.account.clone()),
            act: Act::Cancel {
                client_order_id: working.client_order_id.clone(),
            },
            deadline_monotonic_ns,
            decision: Some(DecisionRef {
                menu,
                alternative: u64::try_from(column).map_err(|_| "column index")?,
                chain,
                cut,
            }),
            guards: Vec::new(),
            contingent: None,
            semantic: None,
        });
    }
    Ok((out, sleeve_orders))
}

/// The selected branch record already contains the certified comparison
/// after resizing. Only the active prefix uses the active portfolio result.
fn forecast_orders(
    legs: Vec<SleeveOrderRecord>,
    requests: &[OrderRequest],
    active: usize,
    record: &Value,
    digest: [u8; 32],
    issued: view::Stamp,
) -> Result<Vec<desk::outcome::sleeve::AttributedOrder>, String> {
    use desk::outcome::sleeve::{AttributedOrder, ForecastAttribution};
    // A cold replay may have skipped arbitrary earlier forecast calls.
    // Bind this revision to the published inputs instead of a local counter.
    let cut = record["cut"].as_u64().ok_or("missing decision cut")?;
    let revision = hex(&Sha256::new()
        .chain_update(digest)
        .chain_update(cut.to_le_bytes())
        .chain_update(record["chain"].as_str().ok_or("missing chain")?)
        .chain_update(record["menu"].as_str().ok_or("missing menu")?)
        .chain_update(issued.wall_ns.to_le_bytes())
        .chain_update(issued.monotonic_ns.to_le_bytes())
        .finalize());
    let mut by_client = BTreeMap::new();
    let mut comparisons = BTreeMap::new();
    let (current, mut pending) = requests
        .split_at_checked(active)
        .ok_or("active order count")?;
    let mut bind =
        |branch: Option<usize>, orders: &[OrderRequest], priced: &Value| -> Result<(), String> {
            let label = match branch {
                Some(index) => index.to_string(),
                None => "active".into(),
            };
            let forecast = ForecastAttribution {
                cut,
                digest: hex(&digest),
                revision: revision.clone(),
                comparison_id: format!("{revision}/{label}"),
                issued_monotonic_ns: issued.monotonic_ns,
                valid_until_ns: orders.iter().map(|order| order.deadline_monotonic_ns).min(),
                branch,
                same_law_log_growth_lower: priced["same_law_lower"].as_str().map(str::to_owned),
                modeled_discounted_net_lower_usd: priced["economics"]
                    ["modeled_discounted_net_lower_usd"]
                    .as_str()
                    .map(str::to_owned),
            };
            for order in orders {
                if by_client
                    .insert(order.client_order_id.clone(), branch)
                    .is_some()
                {
                    return Err("order belongs to multiple portfolio comparisons".into());
                }
            }
            comparisons.insert(branch, forecast);
            Ok(())
        };
    if active > 0 {
        bind(None, current, record)?;
    }
    for (index, branch) in record["branches"]
        .as_array()
        .into_iter()
        .flatten()
        .enumerate()
    {
        let Some(ids) = branch["orders"].as_array() else {
            continue;
        };
        let (orders, rest) = pending
            .split_at_checked(ids.len())
            .ok_or("branch order count")?;
        if !orders
            .iter()
            .zip(ids)
            .all(|(order, id)| id.as_str() == Some(&order.client_order_id))
        {
            return Err("orders differ from selected branch".into());
        }
        bind(Some(index), orders, branch)?;
        pending = rest;
    }
    if !pending.is_empty() {
        return Err("missing selected branch comparison".into());
    }
    legs.into_iter()
        .map(|leg| {
            let index = by_client
                .get(&leg.client_order_id)
                .ok_or("leg outside selected portfolio")?;
            Ok(AttributedOrder {
                leg,
                forecast: Some(comparisons[index].clone()),
            })
        })
        .collect()
}

/// Lower estimates under the same family used to certify this decision.
/// A horizon is the term of the quotation or the latest stated release
/// of a take. Reconciliation supplies actual recovery times separately.
fn economics(
    joint: &Joint,
    decision: &Decision,
    bankroll: &BankrollState,
    requests: &[OrderRequest],
    incentives: &[desk::outcome::credal::Accrual],
    upstream: &BTreeMap<String, u64>,
    amounts: &amounts::State,
) -> Result<Value, String> {
    let mut activity = BTreeMap::<&str,usize>::new();
    for request in requests {
        if matches!(request.act, Act::Enter { .. } | Act::RfqQuote { .. }) {
            *activity.entry(&request.origin).or_default() += 1;
        }
    }
    let mut duration = Some(Q::zero());
    let mut lock = Some(Q::zero());
    let mut cash_used = Q::zero();
    let mut selected = Vec::new();
    let combine = |a:&Option<Q>, b:&Option<Q>| match (a,b) {
        (Some(a),Some(b)) => Some(a.max(b)),
        _ => None,
    };
    for &j in &decision.changed {
        let column = &joint.columns[j];
        let units = &decision.units[j];
        let added = units.sub(&column.hold);
        if !added.is_positive() { continue; }
        let terms = column.unit.iter().find_map(|leg| {
            incentives.iter().find(|credit| credit.order.covers(leg))
        });
        let exposure = match terms {
            Some(credit) => Some(credit.seconds.clone()),
            None => joint.release[j].clone(),
        };
        let recover = combine(&exposure,&joint.release[j]);
        duration = combine(&duration,&exposure);
        lock = combine(&lock,&recover);
        for (pool, use_per_lot) in &joint.columns[j].debits {
            cash_used = cash_used.add(&use_per_lot.mul(&added).mul(&bankroll.pools[*pool].numeraire_rate));
        }
        selected.push(json!({
            "column":j, "exposure_seconds":exposure.as_ref().map(ratio),
            "legs": column.unit.iter().map(|leg| json!({
                "origin":leg.origin,
                "listing": String::from_utf8_lossy(&leg.listing.1),
                "quantity":ratio(&leg.quantity.mul(&added)),
                "limit":ratio(&leg.limit),
                "closing":leg.closing,
                "buys_listing":leg.side == Side::Buy,
            })).collect::<Vec<_>>(),
            "filled_release_seconds":joint.release[j].as_ref().map(ratio),
            "credit_due_seconds":terms.and_then(|c| c.release.as_ref()).map(ratio),
        }));
    }
    let [estimate, hourly, recovery_hourly] = if selected.is_empty() {
        [None, None, None]
    } else {
        amounts.report(joint, decision, duration, lock.clone())?
    };
    Ok(json!({
        "priced_by_engine":upstream,
        "priced_incentive_orders":incentives.len(),
        "selected":selected,
        "entries_by_venue":activity,
        "new_reserve_usd":ratio(&cash_used),
        "modeled_discounted_net_lower_usd":estimate,
        "modeled_discounted_net_lower_usd_per_exposure_hour":hourly,
        "modeled_discounted_net_lower_usd_per_recovery_hour":recovery_hourly,
        "latest_declared_reuse_seconds":lock.filter(Q::is_positive).as_ref().map(ratio),
    }))
}

#[allow(clippy::too_many_arguments)]
fn record(
    joint: &Joint,
    decision: &Decision,
    scopes_len: usize,
    columns: Vec<Value>,
    menu: [u8; 32],
    chain: [u8; 32],
    cut: u64,
    cash: &Q,
    at_ns: &Q,
    rate: &Option<Q>,
    requests: &[OrderRequest],
) -> Value {
    let tier = match decision.tier {
        None => Value::Null,
        Some(Tier::CertifiedSurplus) => json!("certified_surplus"),
        Some(Tier::CredalGrowth) => json!("credal_growth"),
    };
    let refusals: BTreeMap<&String, &u64> = decision.refusals.iter().collect();
    json!({
        "cut": cut,
        "chain": hex(&chain),
        "menu": hex(&menu),
        "menu_version": MENU_VERSION,
        "at_ns": ratio(at_ns),
        "cash": ratio(cash),
        "observed_equity_log_rate_per_second": rate.as_ref().map(ratio),
        "tier": tier,
        "chosen": decision.chosen.as_ref().map(|w| json!({"lower": ratio(&w.lower.lower), "upper": ratio(&w.upper)})),
        "holding": decision.holding.as_ref().map(|w| json!({"lower": ratio(&w.lower.lower), "upper": ratio(&w.upper)})),
        "precision": ratio(&joint.precision),
        "portfolio_upper": decision.portfolio_upper.as_ref().map(ratio),
        "same_law_lower": decision.same_law_lower.as_ref().map(ratio),
        "search_interrupted": decision.timed_out,
        "scopes": scopes_len,
        "columns_total": joint.columns.len() + joint.projected_columns(),
        "columns_projected": joint.projected_columns(),
        "credal_rows": joint.problem.domain.bounds.len(),
        "generated": decision.generated,
        "rounds": decision.rounds,
        "acts": columns,
        "orders": requests.iter().map(|r| r.client_order_id.clone()).collect::<Vec<_>>(),
        "refusals": refusals,
    })
}

fn decision_acts(joint: &Joint, decision: &Decision, scoped: &Scoped) -> Vec<Value> {
    let mut columns = Vec::new();
    for &c in &decision.changed {
        let column = &joint.columns[c];
        let units = &decision.units[c];
        let source = match &column.source {
            Source::Menu { scope, alternative } => {
                json!({"menu": hex(&scoped.menus[*scope].id), "alternative": alternative})
            }
            Source::Working { scope, order } => {
                json!({"menu": hex(&scoped.menus[*scope].id), "working": order})
            }
        };
        columns.push(json!({
            "column": c,
            "kind": format!("{:?}", column.kind),
            "source": source,
            "units": ratio(units),
            "hold": ratio(&column.hold),
        }));
    }
    columns
}

/// What System One stated at the cut, as the decision used it: its claims and readings, its
/// factors in `Γ` and `K`, the laws `K` took from them, its walls, and every observation it
/// lowered to no factor, by why.
fn lowered_summary(census: &Value, totals: &Totals, lowered: &LoweredJointRelation, law_count: usize) -> Value {
    json!({
        "claims": lowered.claims.len(),
        "competing_readings": totals.competing,
        "factors": lowered.factors.len(),
        "credal_factors": lowered.credal_factors.len(),
        "credal_laws": law_count,
        "walls": lowered.walls.len(),
        "credal_walls": lowered.credal_walls.len(),
        "unlowered": totals.unlowered,
        "factor_rows": totals.factor_rows,
        "credal_factor_rows": totals.credal_factor_rows,
        "census": census,
    })
}

/// What a decision takes from everything but the view at its cut: System One's lowered relation
/// and the counts of fills and rewards, as they stood at `cut` (the next record then), with the
/// stretches of the tape they do not cover. A decision is a pure function of the view at its
/// own cut and of this; this is a pure function of the tape through `cut` and the gaps.
struct Evidence {
    disputes: Arc<Disputes>,
    heads: Option<Heads>,
    cut: u64,
    /// Ring ranges recovered from durable history, without dropping their evidence.
    gaps: Vec<(u64, u64)>,
    semantic_next: u64,
    /// Exclusive receipt cut from which the semantic fold booted (`0` for cut-0 folds).
    semantic_origin: u64,
    /// Whether the semantic fold retracted ended/closed/settled clauses after absorbing their
    /// sufficient statistics.
    semantic_evict_ended: bool,
    /// The receipt the publication priced from is next to take, or `None` when priced from the
    /// blank publication while waiting for a catalog reply covering the floor.
    semantic_publication: Option<u64>,
    seed_digest: Option<[u8; 32]>,
    lowered: Arc<LoweredJointRelation>,
    semantic_delta: Arc<Delta>,
    census: Value,
    totals: Totals,
    obs: desk::outcome::observation::PricingSnapshot,
    fills: FillOwned,
    routes: RoundTrips,
    rewards: Rewards,
    sleeves: SleeveLedger,
    /// The digest of the counts, which a replay's own count must equal.
    digest: [u8; 32],
}

fn semantic_event(view: &view::View, cut: u64, event: &view::Event) -> bool {
    if let view::Event::ListingDeclared { .. } | view::Event::AgreementTerms { .. } = event {
        return view.declaration_changed_at(event, cut);
    }
    matches!(event,
        view::Event::Determination { .. }
        | view::Event::SettlementFinalized { .. }
        | view::Event::SourceServed { .. }
        | view::Event::SourceUnavailable { .. }
        | view::Event::VenueTermDeclared(_))
}

struct Checkpoint {
    path: PathBuf,
    seed: SeedEvidence,
    full_observations: bool,
}

/// The meaning fence, path-dependent observations and custody attribution
/// paired with the local ledger. A market-only read reuses the same fence.
struct Tally {
    finals: Finals,
    heads: Option<Heads>,
    /// A jump or restart replaced the folded view: discard the projector and economic state.
    reset_market: bool,
    /// The market change ring lapped and re-read cells from SHM while the folded view stayed
    /// continuous: refresh clocks and diff changed cells without discarding cached resolutions.
    reread_market: bool,
    policy_run: Option<(u64, u64)>,
    meaning: Meaning,
    semantic_next: u64,
    /// Each change of meaning taken after the publication priced from, by the cut after its
    /// receipt: what it can move is withheld from that publication ([`semantics::Held`]).
    changes: Changes,
    /// The cut before which this process took no change (it attached or landed there): a
    /// publication priced from covers it.
    floor: u64,
    prediction: prediction::State,
    /// When `true`, `live()` moved `prediction` into the dedicated background [`empirical::Handle`]
    /// worker so hot-loop ledger folds and jumps forward directly to `empirical` instead of
    /// mutating the placeholder `self.prediction`.
    prediction_offloaded: bool,
    sleeves: SleeveLedger,
    gaps: Vec<(u64, u64)>,
    term_clock: TermClock,
    seed_digest: Option<[u8; 32]>,
    first_ns: u64,
    through_ns: u64,
    parent_through_ns: Option<u64>,
    checkpoint: Option<Checkpoint>,
    /// The next record to take.
    cut: u64,
}

/// Whether `decide` has enough catalog alignment to price now, and whether a newly verified
/// catalog publication just updated `held` (requiring an immediate valuation wake).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SemanticReady {
    Waiting,
    Ready { updated: bool },
}

impl SemanticReady {
    fn is_ready(self) -> bool {
        matches!(self, Self::Ready { .. })
    }

    fn updated(self) -> bool {
        matches!(self, Self::Ready { updated: true })
    }
}

impl Tally {
    fn for_tape(tape: &Path, bodies: reading::corpus::Bodies) -> Result<Self, String> {
        let documents = desk::catalog::Documents::at(tape)?;
        Self::new(Meaning::reconstruct(&documents, bodies)?)
    }

    #[cfg(test)]
    fn reconstruct(bodies: reading::corpus::Bodies) -> Result<Self, String> {
        let reader = reading::semantic::native::open("decide", bodies, None)?;
        Self::new(Meaning::from_reader(reader)?)
    }

    fn new(meaning: Meaning) -> Result<Self, String> {
        Ok(Self {
            finals: Finals::default(),
            heads: None,
            reset_market: true,
            reread_market: false,
            policy_run: None,
            meaning,
            semantic_next: 0,
            changes: Changes::new(),
            floor: 0,
            prediction: prediction::State::new()?,
            prediction_offloaded: false,
            sleeves: SleeveLedger::new(),
            gaps: Vec::new(),
            term_clock: TermClock::default(),
            seed_digest: None,
            first_ns: 0,
            through_ns: 0,
            parent_through_ns: None,
            checkpoint: None,
            cut: 0,
        })
    }

    /// A previous recording seeds the new one. On restart verify the original
    /// parent, recording span and publisher chain before accepting measurements.
    fn step_published(&mut self, applied: &intake::bus::Applied, view: &Folded, heads: Heads) -> Result<(), String> {
        if heads.next() != applied.outcome.cut + 1 {
            return Err("joined receipt differs from the published cut".into());
        }
        self.observe_heads(heads);
        if self.cut == 0 {
            if let Some(checkpoint) = self.checkpoint.take() {
                let Checkpoint { path, seed, .. } = &checkpoint;
                let first = applied.outcome.stamp.wall_ns;
                if seed.source.first_ns == first {
                    if let Some(parent) = seed.source.parent {
                        let prior = load_cited_seed(path, &hex(&parent))?;
                        apply_seed_evidence(self, &prior)?;
                    }
                    self.checkpoint = Some(checkpoint);
                } else {
                    if seed.source.through_ns >= first {
                        return Err("checkpoint overlaps a different recording".into());
                    }
                    apply_seed_evidence(self, seed)?;
                    let archive = seed_archive(path, &seed.digest);
                    if archive.exists() {
                        load_cited_seed(path, &seed.digest)?;
                    } else {
                        std::fs::hard_link(path, &archive)
                            .map_err(|e| format!("retain empirical seed {}: {e}", archive.display()))?;
                    }
                }
            }
        }
        // The ring validated its predecessor chain (or recovery relinked
        // the stored steps). Only that proof can cover a market-only tail.
        if !self.prediction_offloaded {
            self.prediction.cover(self.cut, applied.outcome.cut)?;
        }
        self.step_ledger(&applied.receipt, view, &applied.outcome)?;
        if let Meaning::Catalog(subscription) = &mut self.meaning {
            if view.cut_u64() != self.cut {
                return Err(format!("ledger at {}, evidence at {}", view.cut_u64(), self.cut));
            }
            subscription.observe(self.cut, heads.catalog.chain);
            subscription.prune_changes(&mut self.changes);
        }
        if self.checkpoint.as_ref().is_some_and(|c| c.seed.source.cut <= self.cut) {
            let Checkpoint { seed, full_observations, .. } =
                self.checkpoint.take().ok_or("missing checkpoint")?;
            if self.cut != seed.source.cut || applied.chain != seed.source.chain {
                return Err("different publisher chain at empirical checkpoint".into());
            }
            if self.first_ns != seed.source.first_ns || self.through_ns != seed.source.through_ns
                || self.seed_digest != seed.source.parent
            {
                return Err("different recording span or parent at empirical checkpoint".into());
            }
            // Both publishers contain the policy, durable intents and keeper
            // events. No checkpoint can introduce extra order attribution.
            if self.sleeves != seed.sleeves {
                return Err("sleeve attribution differs from the custody prefix".into());
            }
            if !full_observations {
                // A saved independent read requires the full image or a
                // verified decision replay. Only an offline measurement
                // seed can be installed from counts alone.
                if seed.source.market.is_some() {
                    return Err("independent checkpoint requires its recorded reads".into());
                }
                install_measurements(self, &seed)?;
                self.prediction.fills.interrupt();
                self.prediction.rewards.interrupt();
            }
            if snapshot_seed_evidence(self, applied.chain).digest != seed.digest {
                return Err("replayed counts differ from empirical checkpoint".into());
            }
        }
        Ok(())
    }

    // Catalog and custody share a ledger cursor. Only catalog publications
    // enter System One. Custody can name additional listings from private
    // positions, which must not create public interpretations in replay.
    fn step_ledger(
        &mut self,
        receipt: &intake::bus::Receipt,
        view: &Folded,
        step: &intake::FoldOutcome,
    ) -> Result<(), String> {
        self.step_fast_only(receipt, view, step)?;
        let (crossed, term_scopes) = self.term_clock.receipt_scopes(step.stamp.wall_ns, &step.events);
        if crossed || step.events.iter().any(|event| semantic_event(view, step.cut, event)) {
            self.semantic_next = self.cut;
        }
        if self.cut > self.floor {
            let mut keys = Vec::new();
            if !term_scopes.is_empty() {
                reading::semantic::depends::scope_keys(view, &term_scopes, &mut keys);
            }
            for event in &step.events {
                if !matches!(event, view::Event::VenueTermDeclared(_)) {
                    reading::semantic::depends::keys_of(view, step.cut, event, &mut keys);
                }
            }
            if !keys.is_empty() {
                self.changes.push_back((self.cut, Change::Keys(keys)));
            }
            for tick in step.events.iter().filter_map(reading::semantic::observed::tick_key) {
                self.changes.push_back((self.cut, Change::Tick(tick)));
            }
        }
        Ok(())
    }

    fn step(
        &mut self,
        receipt: &intake::bus::Receipt,
        view: &Folded,
        step: &intake::FoldOutcome,
    ) -> Result<(), String> {
        self.step_ledger(receipt, view, step)?;
        // Independent cold authority, including empty-event clock crossings.
        self.meaning.apply_transition(view, &step.events, Some(true))?;
        Ok(())
    }

    fn observe_heads(&mut self, heads: Heads) {
        // A custody-only wall crossing can change the effective terms. A
        // sparse catalog tail authenticates no new wall. Bind that change
        // to the first actual catalog step after it, even if that step has
        // no events. An in-flight reply for the tail must not satisfy it.
        if !self.catalog_observed() && heads.catalog.next >= self.semantic_next {
            self.semantic_next = heads.catalog.next;
        }
        self.heads = Some(heads);
    }

    // The cells can lead the joined ledger, including across a restart.
    // A drain cited at or before the writer's Began receipt would replay
    // against the preceding writer. Wait for the exclusive cut after it.
    fn market_owner_ready(&self, owner: &intake::execution::PolicyOwner) -> Result<bool, String> {
        if self.cut <= owner.epoch {
            return Ok(false);
        }
        if self.policy_run != Some((owner.epoch, owner.run)) {
            return Err("market owner differs from folded ledger".into());
        }
        Ok(true)
    }

    fn catalog_observed(&self) -> bool {
        self.heads.is_none_or(|heads| heads.catalog.next >= self.semantic_next)
    }

    /// Whether a valuation can price now: from the publication held (or a blank publication while
    /// waiting for a catalog reply covering `self.floor`), with what every change taken after a
    /// held publication can move withheld. A verified reply replaces the held publication and flags
    /// `updated = true` so quiet scopes reprice immediately; a change after it that can move
    /// something asks for a newer one in the background. Neither waits.
    fn semantics_ready(&mut self, covered: u64) -> Result<SemanticReady, String> {
        if !self.catalog_observed() {
            return Ok(SemanticReady::Waiting);
        }
        let Meaning::Catalog(subscription) = &mut self.meaning else {
            return Ok(SemanticReady::Ready { updated: false });
        };
        let mut updated = false;
        if subscription.poll(covered, self.floor)? {
            subscription.accept_verified(&mut self.changes)?;
            updated = true;
        }
        if subscription.held.as_ref().is_some_and(|held| held.next() < self.floor) {
            updated |= subscription.clear_held()?;
        }
        subscription.prune_changes(&mut self.changes);
        if subscription.idle() {
            let after = subscription.held.as_ref().map(|held| held.next()).into_iter().fold(self.floor, u64::max);
            let mut wanted = match &subscription.held {
                Some(held) => self.changes.iter()
                    .find(|(cut, change)| *cut > after && change.moves(held.watch()))
                    .map(|(cut, _)| *cut),
                None => Some(after.max(1)),
            };
            if wanted.is_none() && subscription.held.is_some() {
                if let Some(shm_cut) = subscription.shm_published_cut() {
                    if shm_cut > after && shm_cut <= covered {
                        wanted = Some(shm_cut);
                    }
                }
            }
            if let Some(at_least) = wanted {
                subscription.request(at_least)?;
            }
        }
        Ok(SemanticReady::Ready { updated })
    }


    fn step_fast_only(
        &mut self,
        receipt: &intake::bus::Receipt,
        view: &Folded,
        step: &intake::FoldOutcome,
    ) -> Result<(), String> {
        if self.parent_through_ns.is_some_and(|last| step.stamp.wall_ns <= last) {
            return Err(format!("empirical seed overlaps receipt {}", step.cut));
        }
        if self.cut == 0 {
            self.first_ns = step.stamp.wall_ns;
        }
        self.through_ns = self.through_ns.max(step.stamp.wall_ns);
        if let intake::bus::Receipt::Began { run_id, .. } = receipt {
            self.policy_run = Some((step.cut, *run_id));
        } else if matches!(receipt, intake::bus::Receipt::Stopped { .. }) {
            self.policy_run = None;
        }
        self.sleeves.observe_receipt(receipt, step.cut, self.policy_run)?;
        if !self.prediction_offloaded {
            self.prediction.apply(receipt, view, step)?;
        }
        self.finals.advance(&view.view, &step.transition);
        self.sleeves.observe_step(&view.view, step);
        self.cut = if self.prediction_offloaded {
            step.cut.checked_add(1).ok_or("prediction cursor exhausted")?
        } else {
            self.prediction.next()
        };
        Ok(())
    }

    #[cfg(test)]
    fn evidence_digest(&self) -> [u8; 32] {
        self.digest_with_routes(&self.prediction.round_trips())
    }

    fn digest_with_routes(&self, routes: &RoundTrips) -> [u8; 32] {
        self.digest_from_parts(
            &self.prediction.obs.digest(),
            &self.prediction.fills.digest(),
            routes,
            &self.prediction.rewards.digest(),
        )
    }

    fn digest_from_parts(
        &self,
        obs_digest: &[u8; 32],
        fills_digest: &[u8; 32],
        routes: &RoundTrips,
        rewards_digest: &[u8; 32],
    ) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(obs_digest);
        h.update(fills_digest);
        h.update(routes.digest());
        h.update(rewards_digest);
        h.update(self.sleeves.digest());
        if let Some(pin) = self.meaning.document_pin() {
            h.update(b"semarb/system-one/documents/v1");
            h.update(pin);
        }
        h.finalize().into()
    }

    fn census(census: &reading::semantic::live::DecisionCensus, pin: Option<[u8; 32]>, withheld: usize) -> Value {
        json!({
            "document_manifest_sha256": pin.map(|id| hex(&id)),
            // Claims of the publication priced from that a later change of meaning can move,
            // each refused by name until a publication covering that change is held.
            "withheld": withheld,
            "listings": census.listings,
            "unread": census.unread,
            "determinations": census.determinations,
            "trials": census.trials,
            "untried": census.untried,
            "constructions": census.constructions,
            "explained_constructions": census.explained_constructions,
            "unexplained_constructions": census.unexplained_constructions,
            "readings": census.readings,
            "without_program": census.without_program,
            "unexplained": census.unexplained,
            "refuted_kinds": census.refuted_kinds,
        })
    }

    /// Borrow the current evidence with zero cloning of `LoweredJointRelation`, `Fills`, or
    /// `Rewards` (used by inline `live()` and `shadow()`).
    fn borrow_evidence<'a>(
        &'a mut self,
        zstar_reads: Option<&'a zstar::Snapshot>,
    ) -> Result<EvidenceRef<'a>, String> {
        if !self.catalog_observed() {
            return Err("catalog has not observed a change in governing evidence".into());
        }
        let routes = self.prediction.round_trips();
        let digest = self.digest_with_routes(&routes);
        let before = Instant::now();
        let pin = self.meaning.document_pin();
        let (publication, semantic_delta, census, published, withheld) =
            self.meaning.priced(self.cut, &self.changes)?;
        if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
            eprintln!("meaning {}", json!({
                "cut": self.cut, "seconds": before.elapsed().as_secs_f64(), "work": publication.profile(),
            }));
        }
        let semantic_origin = census.origin_cut;
        let semantic_evict_ended = census.evict_ended;
        let census = Self::census(census, pin, withheld);
        let lowered = publication.snapshot();
        Ok(EvidenceRef {
            cursor: None,
            selection_limit: None,
            replay_refined: false,
            interrupted_branches: Vec::new(),
            repriced_branches: BTreeMap::new(),
            market: None,
            market_blobs: MarketEvidenceMode::Inline,
            cut: self.cut,
            gaps: &self.gaps,
            heads: self.heads,
            semantic_next: self.semantic_next,
            semantic_origin,
            semantic_evict_ended,
            semantic_publication: published,
            seed_digest: self.seed_digest,
            lowered,
            semantic_delta: semantic_delta.as_ref(),
            census,
            totals: publication.totals().clone(),
            obs: &self.prediction.obs,
            fills: FillRead::Live(&self.prediction.fills),
            routes,
            rewards: &self.prediction.rewards,
            sleeves: &self.sleeves,
            disputes: &self.finals.disputes,
            zstar_reads,
            digest,
        })
    }

    /// Owned snapshot of evidence (used by `replay()` when a recorded decision cites an earlier cut).
    fn evidence(&mut self) -> Result<Evidence, String> {
        if !self.catalog_observed() {
            return Err("catalog has not observed a change in governing evidence".into());
        }
        let routes = self.prediction.round_trips();
        let digest = self.digest_with_routes(&routes);
        let pin = self.meaning.document_pin();
        let (publication, semantic_delta, census, published, withheld) =
            self.meaning.priced(self.cut, &self.changes)?;
        let semantic_origin = census.origin_cut;
        let semantic_evict_ended = census.evict_ended;
        let census = Self::census(census, pin, withheld);
        let lowered = Arc::clone(publication.snapshot());
        let fills = FillOwned::Live(Box::new(self.prediction.fills.counts()));
        Ok(Evidence {
            disputes: Arc::clone(&self.finals.disputes),
            cut: self.cut,
            gaps: self.gaps.clone(),
            heads: self.heads,
            semantic_next: self.semantic_next,
            semantic_origin,
            semantic_evict_ended,
            semantic_publication: published,
            seed_digest: self.seed_digest,
            lowered,
            semantic_delta: Arc::clone(semantic_delta),
            census,
            totals: publication.totals().clone(),
            obs: self.prediction.obs.pricing_snapshot(),
            fills,
            routes,
            rewards: self.prediction.rewards.counts(),
            sleeves: self.sleeves.clone(),
            digest,
        })
    }

    /// Owned live evidence assembled from the background [`empirical::Handle`]'s sealed snapshot.
    fn live_evidence_from_empirical(
        &mut self,
        sealed: empirical::SealedDecision,
    ) -> Result<Evidence, String> {
        if !self.catalog_observed() {
            return Err("catalog has not observed a change in governing evidence".into());
        }
        let digest = self.digest_from_parts(
            &sealed.obs_digest,
            &sealed.fills_digest,
            &sealed.routes,
            &sealed.rewards_digest,
        );
        let pin = self.meaning.document_pin();
        let (publication, semantic_delta, census, published, withheld) =
            self.meaning.priced(self.cut, &self.changes)?;
        let semantic_origin = census.origin_cut;
        let semantic_evict_ended = census.evict_ended;
        let census = Self::census(census, pin, withheld);
        let lowered = Arc::clone(publication.snapshot());
        Ok(Evidence {
            disputes: Arc::clone(&self.finals.disputes),
            cut: self.cut,
            gaps: self.gaps.clone(),
            heads: self.heads,
            semantic_next: self.semantic_next,
            semantic_origin,
            semantic_evict_ended,
            semantic_publication: published,
            seed_digest: self.seed_digest,
            lowered,
            semantic_delta: Arc::clone(semantic_delta),
            census,
            totals: publication.totals().clone(),
            obs: sealed.obs,
            fills: FillOwned::Owned(sealed.fills),
            routes: sealed.routes,
            rewards: sealed.rewards,
            sleeves: self.sleeves.clone(),
            digest,
        })
    }
}

/// Serialize the priced record by reference directly into the lane buffer.
/// Keep canonical map order for byte-identical decision receipts.
fn lane_request(cut: u64, decision: &Value) -> Result<(Vec<u8>, [u8; 32]), String> {
    let mut bytes = format!(r#"{{"cut":{cut},"decision":"#).into_bytes();
    let start = bytes.len();
    serde_json::to_writer(&mut bytes, decision).map_err(|e| format!("encode decision: {e}"))?;
    let payload = tape::blob::sha256_bytes(&bytes[start..]);
    write!(&mut bytes, r#","evidence_seqs":[],"kind":"economic_decision","schema":{ECONOMIC_INLINE_SCHEMA}}}"#)
        .map_err(|e| format!("encode decision header: {e}"))?;
    Ok((bytes, payload))
}

fn options(args: &[String]) -> Result<BTreeMap<String, String>, String> {
    let mut fields = BTreeMap::new();
    let mut it = args.iter();
    while let Some(flag) = it.next() {
        let value = it.next().ok_or_else(|| format!("missing {flag} value"))?;
        if fields.insert(flag.clone(), value.clone()).is_some() {
            return Err(format!("{flag} given twice"));
        }
    }
    Ok(fields)
}

fn forecasts(tape: &Path, fields: &mut BTreeMap<String, String>) -> Result<Option<zstar::Reader>, String> {
    let Some(path) = fields.remove("--zstar-reads") else {
        return Ok(None);
    };
    let plan = fields.remove("--zstar-design").map(PathBuf::from);
    zstar::Reader::open(tape, path.into(), plan.as_deref()).map(Some)
}

fn path(fields: &mut BTreeMap<String, String>, name: &str) -> Result<PathBuf, String> {
    fields
        .remove(name)
        .map(PathBuf::from)
        .ok_or_else(|| format!("missing {name}\n{USAGE}"))
}

#[cfg(test)]
#[path = "decide/history.rs"]
mod history;
#[cfg(test)]
use history::advance_replica_forward;

/// This seed stays with the valuation. A later overlay may already be
/// running when a scope's submit lane records the result.
#[derive(Clone)]
struct PricingCut {
    cut: u64,
    started: Instant,
    seed: Arc<FrozenSeed>,
}

impl PricingCut {
    fn timeout(&self) -> Duration {
        self.started.elapsed().max(Duration::from_secs(1))
    }
}

struct Search {
    cut: u64,
    change: Arc<conditional::Change>,
}

struct Portfolio {
    answers: std::sync::mpsc::Receiver<Answered>,
    searching: Option<Search>,
    last_decided_cut: u64,
    /// When the last priced menu's books and forecast next change, once the worker answered.
    deadlines: Option<Vec<(Option<u64>, Option<u64>)>>,
}

/// One valuation the fold thread hands the pricing worker: the snapshot of the tradable
/// projection at its cut, the evidence read beside it, and how the decision was issued.
struct PricingJob {
    fold: Fold,
    evidence: Evidence,
    zstar: Option<zstar::Snapshot>,
    market: market::Read,
    chain: [u8; 32],
    ledger: Ledger,
    change: Arc<conditional::Change>,
    issue: PricingCut,
    reaction: reaction::Snapshot,
    refresh: Duration,
    island_mode: bool,
}

/// The worker's answer: whether a decision went out, and when the priced menu's books and its
/// forecast next change.
struct Answered {
    decided: Result<bool, String>,
    deadlines: Vec<(Option<u64>, Option<u64>)>,
}

/// Lightweight per-scope submission payload handed off from a lock-free search worker straight
/// to that scope's independent async `"submit-<scope>"` lane.
struct ScopeSubmitJob {
    cut: u64,
    result: Result<FinalizeDecision, String>,
    snapshot: Option<reaction::Snapshot>,
    seed: Arc<FrozenSeed>,
    timeout: Duration,
}

struct SearchTask {
    scope_key: String,
    cut: u64,
    search: IslandSearch,
    snapshot: reaction::Snapshot,
    issue: PricingCut,
    change: Option<Arc<conditional::Change>>,
}

/// Per-scope coalescing queue for [`SearchPool`].
///
/// At most one active search runs per `scope_key` at a time (zero same-scope stacking across
/// workers), while distinct venues/islands run concurrently in parallel. Newer cuts for a busy
/// `scope_key` coalesce in `pending` (keeping only the freshest unstarted cut) and notify the
/// active search only to skip post-certification speculative branches — NEVER preempting an
/// active search before it finishes certifying and emitting live orders.
#[derive(Default)]
struct SearchQueue {
    running: BTreeMap<String, Option<Arc<conditional::Change>>>,
    pending: BTreeMap<String, SearchTask>,
    closed: bool,
}

struct SearchPool {
    queue: Arc<(Mutex<SearchQueue>, Condvar)>,
    latest_decided: Arc<std::sync::atomic::AtomicU64>,
}

impl Drop for SearchPool {
    fn drop(&mut self) {
        let (lock, cvar) = &*self.queue;
        if let Ok(mut q) = lock.lock() {
            q.closed = true;
            cvar.notify_all();
        }
    }
}

impl SearchPool {
    fn spawn(
        workers: usize,
        submit: Arc<SubmitterHub>,
    ) -> Result<Self, String> {
        let count = workers.max(1);
        let queue = Arc::new((Mutex::new(SearchQueue::default()), Condvar::new()));
        let latest_decided = Arc::new(std::sync::atomic::AtomicU64::new(0));
        for idx in 0..count {
            let queue = Arc::clone(&queue);
            let submit = Arc::clone(&submit);
            let latest_decided = Arc::clone(&latest_decided);
            std::thread::Builder::new()
                .name(format!("search-{idx}"))
                .spawn(move || {
                    loop {
                        let task = {
                            let (lock, cvar) = &*queue;
                            let Ok(mut q) = lock.lock() else { break };
                            loop {
                                let ready = q
                                    .pending
                                    .keys()
                                    .find(|scope| !q.running.contains_key(scope.as_str()))
                                    .cloned();
                                if let Some(scope) = ready {
                                    let task = q.pending.remove(&scope).expect("ready key present");
                                    q.running.insert(scope, task.change.clone());
                                    break Some(task);
                                }
                                if q.closed && q.pending.is_empty() {
                                    break None;
                                }
                                let Ok(next) = cvar.wait(q) else { return };
                                q = next;
                            }
                        };
                        let Some(task) = task else { break };
                        let scope_key = task.scope_key.clone();
                        let result = (task.search)();
                        let ok = result.is_ok();
                        let job = ScopeSubmitJob {
                            cut: task.cut,
                            result,
                            snapshot: Some(task.snapshot),
                            seed: Arc::clone(&task.issue.seed),
                            timeout: task.issue.timeout(),
                        };
                        match submit.dispatch(&scope_key, job) {
                            Ok(()) => {
                                if ok {
                                    latest_decided
                                        .fetch_max(task.cut, std::sync::atomic::Ordering::AcqRel);
                                }
                            }
                            Err(reason) => {
                                submit.fail(reason);
                            }
                        }
                        let (lock, cvar) = &*queue;
                        if let Ok(mut q) = lock.lock() {
                            q.running.remove(&scope_key);
                            cvar.notify_all();
                        }
                    }
                })
                .map_err(|e| format!("search worker {idx}: {e}"))?;
        }
        Ok(Self {
            queue,
            latest_decided,
        })
    }

    fn enqueue(&self, task: SearchTask) -> Result<(), String> {
        let (lock, cvar) = &*self.queue;
        let mut q = lock.lock().map_err(|_| "search pool lock poisoned")?;
        if q.closed {
            return Err("search worker pool stopped".into());
        }
        if let Some(Some(active_change)) = q.running.get(&task.scope_key) {
            // Signal post-certification speculative branches to yield once active certification
            // finishes, without ever killing the in-flight active search itself.
            active_change.notify();
        }
        let replace = match q.pending.get(&task.scope_key) {
            Some(existing) => task.cut >= existing.cut,
            None => true,
        };
        if replace {
            q.pending.insert(task.scope_key.clone(), task);
            cvar.notify_one();
        }
        Ok(())
    }

    fn counts(&self) -> Option<(usize, usize)> {
        match self.queue.0.lock() {
            Ok(q) => Some((q.running.len(), q.pending.len())),
            Err(_) => None,
        }
    }

    fn idle(&self) -> bool {
        match self.queue.0.lock() {
            Ok(q) => q.running.is_empty() && q.pending.is_empty(),
            Err(_) => false,
        }
    }

    fn wait_idle(&self) -> Result<(), String> {
        let (lock, cvar) = &*self.queue;
        let mut q = lock.lock().map_err(|_| "search pool lock poisoned")?;
        while !q.running.is_empty() || !q.pending.is_empty() {
            q = cvar.wait(q).map_err(|_| "search pool lock poisoned")?;
        }
        Ok(())
    }

    fn last_decided_cut(&self) -> u64 {
        self.latest_decided.load(std::sync::atomic::Ordering::Acquire)
    }
}

impl PricingJob {
    /// Price the snapshot on the `"prepare"` worker, release `fold` immediately, and fan out
    /// every dirty `(funding-pool U payoff-coupling)` island to the concurrent `SearchPool`.
    #[allow(clippy::too_many_arguments)]
    fn price(
        self,
        economic: &mut EconomicState,
        compiler: &mut Compiler,
        kinds: &mut BTreeMap<String, u64>,
        submit: &Arc<SubmitterHub>,
        searches: &SearchPool,
        blobs: &tape::blob::BlobStore,
        tracker: &mut IslandTracker,
    ) -> Answered {
        let Self {
            fold,
            evidence,
            zstar,
            market,
            chain,
            ledger,
            change,
            issue,
            mut reaction,
            refresh,
            island_mode,
        } = self;
        let cut = issue.cut;
        let mut read = evidence.as_ref();
        read.market = Some(market);
        read.market_blobs = MarketEvidenceMode::Store(blobs.clone());
        read.zstar_reads = zstar.as_ref();
        let single_change = Arc::clone(&change);
        let prepared = if island_mode {
            prepare_islands_at(
                &fold,
                compiler,
                read,
                kinds,
                chain,
                &ledger,
                0,
                Some(change),
                None,
                economic,
                (&mut reaction, refresh),
                tracker,
            )
            .map(PreparedWork::Islands)
        } else {
            prepare_at_mode(
                &fold,
                compiler,
                read,
                kinds,
                chain,
                &ledger,
                0,
                Some(change),
                None,
                economic,
                Some((&mut reaction, refresh)),
                DispatchMode::Single,
            )
            .map(|opt| match opt {
                Some(work) => work,
                None => PreparedWork::Islands(Vec::new()),
            })
        };
        let deadlines = vec![economic.menus.next_deadline(), economic.forecast_deadline];
        // Release `fold` (`PricingSnapshot`) BEFORE handing searches to the concurrent pool so
        // the fold loop immediately advances live state and prepares the next dirty cut.
        drop(fold);
        let decided = match prepared {
            Ok(PreparedWork::Islands(works)) => {
                let work_count = works.len();
                let mut res = Ok(false);
                for work in works {
                    if let Err(err) = searches.enqueue(SearchTask {
                        scope_key: work.scope_key,
                        cut,
                        search: work.search,
                        snapshot: work.snapshot,
                        issue: issue.clone(),
                        change: work.change,
                    }) {
                        res = Err(err);
                        break;
                    }
                }
                if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
                    let counts = searches.counts();
                    log_mem_audit("after_enqueue", cut, json!({
                        "enqueued": work_count,
                        "search_running": counts.map(|(r, _)| r),
                        "search_pending": counts.map(|(_, p)| p),
                    }));
                }
                res
            }
            Ok(PreparedWork::Single(search)) => searches
                .enqueue(SearchTask {
                    scope_key: String::new(),
                    cut,
                    search,
                    snapshot: reaction,
                    issue,
                    change: Some(single_change),
                })
                .map(|()| false),
            Err(reason) => {
                let timeout = issue.timeout();
                submit
                    .dispatch(
                        "",
                        ScopeSubmitJob {
                            cut,
                            result: Err(reason),
                            snapshot: None,
                            seed: issue.seed,
                            timeout,
                        },
                    )
                    .map(|()| false)
            }
        };
        Answered { decided, deadlines }
    }
}

impl Portfolio {
    // Submission has its own per-scope async lanes. Only the permission to issue a new
    // prepare pass waits for the reader to observe prepare's completion.
    fn ready(&mut self, tally: &Tally, terminal: bool) -> Result<(), String> {
        let Some(search) = &self.searching else {
            return Ok(());
        };
        if tally.cut > search.cut {
            search.change.notify();
        }
        let answered = if terminal {
            self.answers.recv().map_err(|_| "portfolio worker stopped")?
        } else {
            match self.answers.try_recv() {
                Ok(result) => result,
                Err(std::sync::mpsc::TryRecvError::Empty) => return Ok(()),
                Err(std::sync::mpsc::TryRecvError::Disconnected) => {
                    return Err("portfolio worker stopped".into());
                }
            }
        };
        if answered.decided? {
            self.last_decided_cut = search.cut;
        }
        self.deadlines = Some(answered.deadlines);
        self.searching = None;
        Ok(())
    }
}

fn policy_cursor(lane: &Submitter, scope: &str) -> Result<PolicyCursor, String> {
    let req = if scope.is_empty() {
        r#"{"kind":"policy_cursor"}"#.to_owned()
    } else {
        json!({"kind": "policy_cursor", "scope": scope}).to_string()
    };
    let reply = lane.send(req.as_bytes()).map_err(|e| e.to_string())?;
    serde_json::from_str(&reply).map_err(|e| format!("invalid custody cursor: {e}"))
}

fn latest_issuance(lane: &Submitter) -> Result<Option<intake::execution::IssuanceReceipt>, String> {
    let reply = lane
        .send(br#"{"kind":"latest_issuance"}"#)
        .map_err(|e| e.to_string())?;
    serde_json::from_str(&reply).map_err(|e| format!("invalid latest custody issuance: {e}"))
}

struct ScopeLaneMailbox {
    pending: Option<ScopeSubmitJob>,
    stopped: bool,
}

struct ScopeLane {
    mailbox: Arc<(Mutex<ScopeLaneMailbox>, Condvar)>,
}

impl ScopeLane {
    fn enqueue(&self, job: ScopeSubmitJob) -> Result<bool, String> {
        let (lock, cvar) = &*self.mailbox;
        let mut guard = lock.lock().map_err(|_| "scope lane lock poisoned")?;
        if guard.stopped {
            return Err("scope submit lane stopped".into());
        }
        let replaced = match &guard.pending {
            Some(existing) if existing.cut > job.cut => return Ok(false),
            Some(_) => true,
            None => false,
        };
        guard.pending = Some(job);
        cvar.notify_one();
        Ok(!replaced)
    }
}

type RecordedAck = (u64, AccountEquity, Q, String, intake::execution::IssuanceReceipt);

/// Per-scope async submitter hub: each independent island scope (`"polymarket-us"`, `"kalshi"`,
/// `"ibkr"`, `"coinbase"`, `"kalshi+polymarket-us"`, or `""` in deterministic `--until` mode)
/// runs its own dedicated thread owning its own `PolicyCursor`, `reaction::Handle`, SHM `Markets`
/// reader, and capture sockets — zero global `PolicyCursor` or cross-venue submit serialization.
struct SubmitterHub {
    tape: PathBuf,
    ring: PathBuf,
    state_path: PathBuf,
    report: Arc<Mutex<BufWriter<File>>>,
    root_reactor: Mutex<reaction::Handle>,
    pulse: Arc<pulse::Pulse>,
    lanes: Mutex<BTreeMap<String, Arc<ScopeLane>>>,
    recorded_ledger: Mutex<Vec<RecordedAck>>,
    seed_save: Mutex<u64>,
    stopped: Mutex<Option<String>>,
    in_flight: Arc<(Mutex<usize>, Condvar)>,
}

impl SubmitterHub {
    fn new(
        tape: PathBuf,
        ring: PathBuf,
        report: PathBuf,
        state_path: PathBuf,
        root_reactor: reaction::Handle,
        pulse: Arc<pulse::Pulse>,
    ) -> Result<Self, String> {
        let out = BufWriter::new(
            File::options()
                .append(true)
                .create(true)
                .open(&report)
                .map_err(|e| format!("{}: {e}", report.display()))?,
        );
        Ok(Self {
            tape,
            ring,
            state_path,
            report: Arc::new(Mutex::new(out)),
            root_reactor: Mutex::new(root_reactor),
            pulse,
            lanes: Mutex::new(BTreeMap::new()),
            recorded_ledger: Mutex::new(Vec::new()),
            seed_save: Mutex::new(0),
            stopped: Mutex::new(None),
            in_flight: Arc::new((Mutex::new(0usize), Condvar::new())),
        })
    }

    fn fail(&self, reason: String) {
        if let Ok(mut stopped) = self.stopped.lock() {
            if stopped.is_none() {
                *stopped = Some(reason);
            }
        }
        self.in_flight.1.notify_all();
    }

    fn check_stopped(&self) -> Result<(), String> {
        let guard = self.stopped.lock().map_err(|_| "submitter hub lock poisoned")?;
        if let Some(reason) = &*guard {
            return Err(format!("the submitter stopped: {reason}"));
        }
        Ok(())
    }

    fn drain_recorded(&self) -> Result<(bool, Vec<RecordedAck>), String> {
        self.check_stopped()?;
        let acks = {
            let mut guard = self
                .recorded_ledger
                .lock()
                .map_err(|_| "submitter recorded lock poisoned")?;
            std::mem::take(&mut *guard)
        };
        let idle = match self.in_flight.0.lock() {
            Ok(n) => *n == 0,
            Err(_) => false,
        };
        Ok((idle, acks))
    }

    fn wait_idle(&self) -> Result<(), String> {
        let (lock, cvar) = &*self.in_flight;
        let mut n = lock.lock().map_err(|_| "submitter in_flight lock poisoned")?;
        while *n > 0 {
            self.check_stopped()?;
            n = cvar.wait(n).map_err(|_| "submitter in_flight lock poisoned")?;
        }
        self.check_stopped()
    }

    fn dispatch(self: &Arc<Self>, scope: &str, job: ScopeSubmitJob) -> Result<(), String> {
        self.check_stopped()?;
        let lane = self.lane_for(scope)?;
        let added = lane.enqueue(job)?;
        if added {
            let (lock, _) = &*self.in_flight;
            let mut n = lock.lock().map_err(|_| "submitter in_flight lock poisoned")?;
            *n += 1;
        }
        Ok(())
    }

    fn lane_for(self: &Arc<Self>, scope: &str) -> Result<Arc<ScopeLane>, String> {
        let mut lanes = self.lanes.lock().map_err(|_| "submitter lanes lock poisoned")?;
        if let Some(existing) = lanes.get(scope) {
            return Ok(Arc::clone(existing));
        }
        let mailbox = Arc::new((
            Mutex::new(ScopeLaneMailbox {
                pending: None,
                stopped: false,
            }),
            Condvar::new(),
        ));
        let scope_owned = scope.to_owned();
        let thread_name = if scope.is_empty() {
            "submit-global".to_owned()
        } else {
            format!("submit-{scope}")
        };
        let lane_mailbox = Arc::clone(&mailbox);
        let hub = Arc::clone(self);
        let reactor = self
            .root_reactor
            .lock()
            .map_err(|_| "root reactor lock poisoned")?
            .fork(&self.ring, scope)?;
        let publication = intake::markets::Markets::open(&self.ring).map_err(|e| e.to_string())?;
        std::thread::Builder::new()
            .name(thread_name)
            .spawn(move || {
                if let Err(reason) = scope_submit_loop(
                    scope_owned,
                    hub.clone(),
                    reactor,
                    publication,
                    lane_mailbox.clone(),
                ) {
                    hub.fail(reason);
                }
                let (lock, cvar) = &*lane_mailbox;
                if let Ok(mut guard) = lock.lock() {
                    guard.stopped = true;
                }
                cvar.notify_all();
            })
            .map_err(|e| format!("scope submit thread for {scope}: {e}"))?;
        let lane = Arc::new(ScopeLane { mailbox });
        lanes.insert(scope.to_owned(), Arc::clone(&lane));
        Ok(lane)
    }
}

fn scope_submit_loop(
    scope: String,
    hub: Arc<SubmitterHub>,
    mut reactor: reaction::Handle,
    mut publication: intake::markets::Markets,
    mailbox: Arc<(Mutex<ScopeLaneMailbox>, Condvar)>,
) -> Result<(), String> {
    let decisions = Submitter::decisions(&hub.tape);
    let orders = Submitter::new(&hub.tape);
    let mut cursor = policy_cursor(&decisions, &scope)?;
    let mut last_cut = 0u64;
    loop {
        let job = {
            let (lock, cvar) = &*mailbox;
            let mut guard = lock.lock().map_err(|_| "scope mailbox lock poisoned")?;
            while guard.pending.is_none() && !guard.stopped {
                guard = cvar.wait(guard).map_err(|_| "scope mailbox lock poisoned")?;
            }
            if guard.stopped {
                return Ok(());
            }
            guard.pending.take().ok_or("missing scope submit job")?
        };
        let finish_flight = || {
            let (lock, cvar) = &*hub.in_flight;
            if let Ok(mut n) = lock.lock() {
                *n = n.checked_sub(1).expect("submitter in_flight underflow");
            }
            cvar.notify_all();
        };
        if job.cut < last_cut {
            finish_flight();
            continue;
        }
        last_cut = job.cut;
        let outcome = (|| -> Result<(), String> {
            let _publication = handoff::publishing(&hub.tape)?;
            let mut recorded_ledger: Option<(AccountEquity, Q, intake::execution::IssuanceReceipt)> =
                None;
            let made_result = match job.result {
                Ok(finalize) => finalize(Some(cursor.clone())).and_then(|mut made| {
                    if let Some(mut snap) = job.snapshot {
                        let answered = tape::clock::now().monotonic_ns;
                        conditional::prepare(&mut made, &mut publication, &mut snap)?;
                        made.timing["answered_monotonic_ns"] = json!(answered);
                        made.timing["bound_monotonic_ns"] = json!(tape::clock::now().monotonic_ns);
                    }
                    Ok(made)
                }),
                Err(reason) => Err(reason),
            };
            match made_result {
                Ok(made) => {
                    let (request, payload) = lane_request(job.cut, &made.record)?;
                    let recording_started = tape::clock::now().monotonic_ns;
                    let mut recorded = decisions
                        .send_within(&request, job.timeout)
                        .map_err(|e| e.to_string());
                    let retained = made.record.get("retain_grant") == Some(&Value::Bool(true));
                    if let Ok(reply) = &recorded {
                        let seq = reaction::receipt_seq(job.cut, reply)?;
                        cursor.commit(seq, payload, retained)?;
                    } else {
                        let actual = policy_cursor(&decisions, &scope)?;
                        if let Some(seq) = actual.compare(&cursor, payload)? {
                            recorded = Ok(format!("recorded:{seq}"));
                        }
                        cursor = actual;
                    }
                    let recording_finished = tape::clock::now().monotonic_ns;
                    let mut sent = Vec::new();
                    let mut published_ns = None;
                    let mut preparation = None;
                    let mut unavailable = BTreeMap::new();
                    if recorded.is_ok() {
                        if !retained {
                            let receipt =
                                cursor.prior.as_ref().ok_or("missing committed issuance")?;
                            let pub_rec = reactor.recorded(job.cut, receipt)?;
                            if made.requests.is_empty() {
                                reactor.activate(pub_rec)?;
                                published_ns = Some(tape::clock::now().monotonic_ns);
                            } else {
                                let ready = reactor.prepare_grant(
                                    pub_rec,
                                    &made.requests,
                                    made.plan.as_ref(),
                                    &decisions,
                                    &orders,
                                );
                                let ready = ready.map(|mut prepared| {
                                    published_ns = Some(tape::clock::now().monotonic_ns);
                                    sent = prepared.collect(&reactor, &made.requests);
                                    unavailable = prepared.unavailable;
                                    prepared.ack
                                });
                                preparation = Some(ready);
                            }
                        }
                        if let Some(issued) = cursor.prior.clone() {
                            recorded_ledger = Some((made.equity, made.at_ns, issued));
                        }
                    }
                    let line = json!({
                        "decision": made.record,
                        "recorded": recorded,
                        "recording_started_ns": recording_started,
                        "recording_finished_ns": recording_finished,
                        "published_ns": published_ns,
                        "preparation": preparation,
                        "unavailable_columns": unavailable,
                        "sent": sent,
                        "timing": made.timing,
                    });
                    {
                        let mut out = hub.report.lock().map_err(|_| "report lock poisoned")?;
                        writeln!(out, "{line}").map_err(|e| e.to_string())?;
                        out.flush().map_err(|e| e.to_string())?;
                    }
                    hub.pulse.decided(&line);
                }
                Err(reason) => {
                    let line = json!({"cut": job.cut, "scope": scope, "error": reason});
                    {
                        let mut out = hub.report.lock().map_err(|_| "report lock poisoned")?;
                        writeln!(out, "{line}").map_err(|e| e.to_string())?;
                        out.flush().map_err(|e| e.to_string())?;
                    }
                    hub.pulse.failed();
                    hub.pulse.decided(&line);
                }
            }
            if let Some((equity, at_ns, issued)) = recorded_ledger {
                let seed = job.seed.finish();
                {
                    let mut last_saved = hub
                        .seed_save
                        .lock()
                        .map_err(|_| "seed save lock poisoned")?;
                    if job.cut >= *last_saved {
                        save_seed_evidence(&hub.state_path, &seed)?;
                        *last_saved = job.cut;
                    }
                }
                let mut acks = hub
                    .recorded_ledger
                    .lock()
                    .map_err(|_| "submitter recorded lock poisoned")?;
                acks.push((job.cut, equity, at_ns, seed.digest, issued));
            }
            Ok(())
        })();
        finish_flight();
        outcome?;
    }
}

/// Once both lookaheads prove the requested prefix, a gap beyond it
/// belongs to the next valuation. At the live frontier still poll both
/// writers for replacement, sparse progress and terminal status.
fn needs_ledger_poll(through: u64, published: u64, covered: u64) -> bool {
    through >= published || covered < through
}

#[derive(Clone)]
struct MakerTouch {
    bid: Option<Q>,
    ask: Option<Q>,
}

impl MakerTouch {
    #[cfg(test)]
    fn at(market: &view::Market, origin: &str, listing: &Agreement) -> Result<Self, String> {
        let cell = market.cell_of(origin, listing).ok_or("maker lacks market")?;
        let (bids, asks) = match (&cell.book, &cell.top) {
            (Some(book), _) => (&book.bids, &book.asks),
            (None, Some(top)) => (&top.bids, &top.asks),
            (None, None) => return Err("maker lacks priced book".into()),
        };
        Ok(Self {
            bid: bids.first().map(|level| level.price),
            ask: asks.first().map(|level| level.price),
        })
    }

    fn own(&self, side: Side) -> Result<&Q, String> {
        match side {
            Side::Buy => self.bid.as_ref().ok_or_else(|| "maker lacks bid".into()),
            Side::Sell => self.ask.as_ref().ok_or_else(|| "maker lacks ask".into()),
        }
    }

    fn guard(
        &self,
        origin: &str,
        listing: Agreement,
        side: Side,
        limit: &Q,
    ) -> Result<QuoteGuard, String> {
        // An improving order cannot supply its own touch before dispatch.
        // Deeper orders still withdraw when the book retreats past the limit.
        let external = self.own(side)?;
        let (low, high) = match side {
            Side::Buy => (Some(limit.min(external)), None),
            Side::Sell => (None, Some(limit.max(external))),
        };
        Ok(QuoteGuard {
            source: GuardSource::Book { origin: origin.to_owned(), listing },
            low,
            high,
        })
    }
}

/// A newer unrelated receipt cannot refresh the book or any observation
/// guarding the order. Require the actual publisher, not just a quantity name.
struct InputTimes {
    // A fresh native order can still lack a current observation branch.
    // Only a replacement covering that claim may make it executable.
    latest: Option<u64>,
    horizons: [Option<(u64, u64)>; 2],
    conditional_only: std::collections::BTreeSet<(String, Key, bool)>,
    clocks: Arc<view::market::MarketClocks>,
    makers: inputs::Touches,
    dispatch: desk::outcome::menu::DispatchOrder,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum GuardKey<'a> {
    Book(&'a str, &'a [u8], &'a [u8]),
    Stream(&'a [u8], &'a [u8], &'a [u8], &'a [u8]),
}

impl<'a> GuardKey<'a> {
    fn of(source: &'a GuardSource) -> Self {
        match source {
            GuardSource::Book { origin, listing } => {
                let id = listing.id();
                Self::Book(origin.as_str(), id.registry(), id.code())
            }
            GuardSource::Stream { party, quantity } => {
                let p = party.id();
                let q = quantity.id();
                Self::Stream(p.registry(), p.code(), q.registry(), q.code())
            }
        }
    }
}

#[derive(Default)]
struct GuardCache<'a> {
    entries: std::collections::HashMap<GuardKey<'a>, Result<u64, String>>,
}

#[allow(clippy::type_complexity)]
fn collect_replacements<'a>(
    conditional: &'a [desk::outcome::observation::ConditionalLaw],
    times: &InputTimes,
    at_mono: u64,
) -> (
    std::collections::HashMap<(&'a str, &'a Key), Vec<(u64, u64)>>,
    std::collections::HashSet<&'a Key>,
) {
    let mut replacements = std::collections::HashMap::<(&'a str, &'a Key), Vec<(u64, u64)>>::new();
    let mut conditional_keys = std::collections::HashSet::<&'a Key>::new();
    let mut guard_cache = GuardCache::default();
    for law in conditional {
        for (_, key) in law.claims.iter() {
            conditional_keys.insert(key);
        }
        if law.valid_until_ns <= at_mono || law.guards.is_empty() {
            continue;
        }
        let Ok(guard_oldest) = times.oldest_cached(at_mono, &law.guards, at_mono, &mut guard_cache)
        else {
            continue;
        };
        for (origin, key) in law.claims.iter() {
            let entry = replacements.entry((origin.as_str(), key)).or_default();
            if let Some((_, existing_until)) = entry.iter_mut().find(|(g, _)| *g == guard_oldest) {
                if law.valid_until_ns > *existing_until {
                    *existing_until = law.valid_until_ns;
                }
            } else {
                entry.push((guard_oldest, law.valid_until_ns));
            }
        }
    }
    (replacements, conditional_keys)
}

struct InputContext<'a> {
    books: &'a BookIndex,
    fixings: &'a Fixings,
    dependencies: &'a BTreeMap<(String, Key), Vec<QuoteGuard>>,
    issued: view::Stamp,
    replacements: &'a std::collections::HashMap<(&'a str, &'a Key), Vec<(u64, u64)>>,
    obs_keys: std::collections::HashSet<(&'a str, &'a Key)>,
}

impl InputTimes {
    #[cfg(test)]
    fn at(view: &Folded) -> Self {
        Self::from_clocks(Arc::new(view::market::MarketClocks::at(&view.market, view.cut_u64())))
    }

    fn from_clocks(clocks: Arc<view::market::MarketClocks>) -> Self {
        Self { latest: None, horizons: [None; 2], clocks, makers: inputs::Touches::default(), dispatch: Default::default(), conditional_only: Default::default() }
    }

    fn book(&self, origin: &str, listing: &Agreement) -> Result<u64, String> {
        self.clocks.observed(&(origin.to_owned(), scoped_key(listing.id())))
            .ok_or_else(|| format!("no current book at {origin}"))
    }

    fn oldest(&self, mut first: u64, guards: &[QuoteGuard], at: u64) -> Result<u64, String> {
        if first > at {
            return Err("order cites a future book".into());
        }
        for guard in guards {
            let observed = match &guard.source {
                GuardSource::Book { origin, listing } => self.book(origin, listing)?,
                GuardSource::Stream { party, quantity } => self
                    .clocks.stream(&(scoped_key(party.id()), scoped_key(quantity.id())))
                    .ok_or("guard lacks a unique publisher observation")?,
            };
            if observed > at {
                return Err("guard cites future evidence".into());
            }
            first = first.min(observed);
        }
        Ok(first)
    }

    fn oldest_cached<'g>(
        &self,
        mut first: u64,
        guards: &'g [QuoteGuard],
        at: u64,
        cache: &mut GuardCache<'g>,
    ) -> Result<u64, String> {
        if first > at {
            return Err("order cites a future book".into());
        }
        for guard in guards {
            let key = GuardKey::of(&guard.source);
            let observed = match cache.entries.get(&key) {
                Some(cached) => cached.clone()?,
                None => {
                    let res = match &guard.source {
                        GuardSource::Book { origin, listing } => self.book(origin, listing),
                        GuardSource::Stream { party, quantity } => self
                            .clocks
                            .stream(&(scoped_key(party.id()), scoped_key(quantity.id())))
                            .ok_or_else(|| "guard lacks a unique publisher observation".to_owned()),
                    };
                    let val = res.clone();
                    cache.entries.insert(key, res);
                    val?
                }
            };
            if observed > at {
                return Err("guard cites future evidence".into());
            }
            first = first.min(observed);
        }
        Ok(first)
    }

    fn aged_flags(requests: &[OrderRequest]) -> BTreeMap<String, bool> {
        let mut counts = BTreeMap::<(u64, u64), usize>::new();
        let mut parents = std::collections::BTreeSet::<String>::new();
        for req in requests {
            if let Some(d) = &req.decision {
                *counts.entry((d.cut, d.alternative)).or_default() += 1;
            }
            if let Some(p) = &req.contingent {
                parents.insert(p.client_order_id.clone());
            }
        }
        let mut aged = BTreeMap::<String, bool>::new();
        for req in requests {
            let is_aged = match &req.act {
                Act::RfqQuote { .. } => true,
                Act::Cancel { .. } => false,
                Act::Enter { .. } => {
                    if req.contingent.is_some() {
                        true
                    } else if parents.contains(&req.client_order_id) {
                        false
                    } else {
                        req.decision.as_ref().is_some_and(|d| {
                            counts
                                .get(&(d.cut, d.alternative))
                                .copied()
                                .is_some_and(|n| n > 1)
                        })
                    }
                }
            };
            aged.insert(req.client_order_id.clone(), is_aged);
        }
        aged
    }

    fn observed_with_age(&self, req: &OrderRequest, at: u64, aged: bool) -> Result<u64, String> {
        let mut own_unaged = None;
        let first = match &req.act {
            Act::Enter { listing, .. } => {
                let book_ns = self.book(&req.origin, listing)?;
                if book_ns > at {
                    return Err("order cites a future book".into());
                }
                if aged {
                    book_ns
                } else {
                    own_unaged = Some((req.origin.as_str(), listing));
                    at
                }
            }
            Act::RfqQuote { observed, .. } => observed.monotonic_ns,
            Act::Cancel { .. } => at,
        };
        let mut oldest = first;
        if oldest > at {
            return Err("order cites a future book".into());
        }
        for guard in &req.guards {
            let observed = match &guard.source {
                GuardSource::Book { origin, listing } => self.book(origin, listing)?,
                GuardSource::Stream { party, quantity } => self
                    .clocks
                    .stream(&(scoped_key(party.id()), scoped_key(quantity.id())))
                    .ok_or("guard lacks a unique publisher observation")?,
            };
            if observed > at {
                return Err("guard cites future evidence".into());
            }
            // A lone passive/limit order's own maker-touch QuoteGuard checks live touch
            // equality at wire time in capture::orders; a quiet book's historical last-tick
            // stamp must not drag the order's read-anchored authority into the past.
            let is_own_unaged = matches!(
                (&guard.source, own_unaged),
                (GuardSource::Book { origin, listing }, Some((req_origin, req_listing)))
                    if origin == req_origin && listing == req_listing
            );
            if !is_own_unaged {
                oldest = oldest.min(observed);
            }
        }
        Ok(oldest)
    }

    // Stop a live search only on an explicit economic/caller deadline (`cap > 0`).
    // Never abort Round 1 on the unguarded `validity_ns` fallback (`5.0 s`): newer market
    // cuts preempt cleanly once Round 1 completes, and per-order `QuoteGuard` + `SemanticGuard`
    // enforce real book/rule validity locally at microsecond wire time inside `capture::orders`.
    fn search_expiry(
        &self,
        read_at: Option<Instant>,
        issued: u64,
        _cancel: bool,
        cap: u64,
    ) -> Result<Option<Instant>, String> {
        let Some(read) = read_at else { return Ok(None) };
        if cap == 0 {
            return Ok(None);
        }
        if cap <= issued {
            return Ok(Some(read));
        }
        read.checked_add(Duration::from_nanos(cap - issued))
            .map(Some)
            .ok_or_else(|| "search expiry overflow".to_owned())
    }

    #[cfg(test)]
    fn require_current(
        &mut self,
        context: &InputContext<'_>,
        origin: &str,
        listing: &Key,
        observed: Option<u64>,
        leg: &desk::outcome::Leg,
        joint: bool,
    ) -> Result<(), String> {
        self.require_current_inner(context, origin, listing, observed, leg, joint, None, None)
            .map(|_| ())
    }

    #[allow(clippy::too_many_arguments)]
    fn require_current_inner(
        &mut self,
        context: &InputContext<'_>,
        origin: &str,
        listing: &Key,
        observed: Option<u64>,
        leg: &desk::outcome::Leg,
        _joint: bool,
        known_obs: Option<bool>,
        maker_sides: Option<(bool, bool)>,
    ) -> Result<Option<(bool, bool)>, String> {
        let InputContext { books, fixings, dependencies, issued, replacements, obs_keys } = context;
        let issued = *issued;
        let at = issued.monotonic_ns;
        let native = match &leg.quote {
            Some(quote) => self.oldest(quote.oldest_input_ns, &quote.guards, at)?,
            None => observed.ok_or("order lacks a book")?,
        };
        let immediate = leg.quote.is_some() || leg.mode.immediate();
        // A book's own silence never invalidates a live continuous-socket orderbook (single or
        // joint): `MarketClocks` already drops disconnected/retired books, `QuoteGuard` enforces
        // live top-of-book validity at wire time, and `fills::depth` prices execution latency.
        // Only explicit venue RFQ quotes (`leg.quote.is_some()`) expire by fixed quote age.
        // Live continuous-socket books, RFQ quotes carrying `QuoteGuard`s, and observation /
        // options-surface / cross-claim validity regions carry no arbitrary 2 s / 5 s clock wall:
        // `MarketClocks` retires disconnected/closed books directly, `QuoteGuard` + `SemanticGuard`
        // + `SourceEpoch` enforce live validity at wire time, and `fills::depth` prices real book
        // age. Enforce only true causal ordering (`native <= at`) and real economic deadlines.
        if native > at {
            return Err("order cites future evidence".into());
        }
        let mut learned_sides = None;
        if leg.quote.is_none() && !leg.mode.immediate() {
            if let Some((has_bid, has_ask)) = maker_sides {
                match leg.side {
                    Side::Buy if !has_bid => return Err("maker lacks bid".into()),
                    Side::Sell if !has_ask => return Err("maker lacks ask".into()),
                    Side::Buy | Side::Sell => {}
                }
            } else if let Some(touch) = self.makers.get(origin, listing) {
                let sides = (touch.bid.is_some(), touch.ask.is_some());
                touch.own(leg.side)?;
                learned_sides = Some(sides);
            } else {
                let key = (origin.to_owned(), listing.clone());
                let (bid, ask) = books.touch(&key).ok_or("maker lacks priced book")?;
                let touch = MakerTouch { bid: bid.clone(), ask: ask.clone() };
                let sides = (touch.bid.is_some(), touch.ask.is_some());
                touch.own(leg.side)?;
                self.makers.insert(key.0, key.1, touch);
                learned_sides = Some(sides);
            }
        }
        let is_obs = match known_obs {
            Some(v) => v,
            None => obs_keys.contains(&(origin, listing)),
        };
        if !is_obs {
            return Ok(learned_sides);
        }
        let key = (origin.to_owned(), listing.clone());
        let current = || -> Result<u64, String> {
            let mut first = at;
            let mut cap = u64::MAX;
            if let Some(inputs) = dependencies.get(&key) {
                first = self.oldest(first, inputs, at)?;
            }
            if let Some(regions) = fixings.get(&key) {
                let (guards, deadline) = order_guards(leg, self, Some(regions), issued, 0)?;
                first = self.oldest(first, &guards, at)?;
                if deadline <= at {
                    return Err("fixing expired at decision cut".into());
                }
                cap = deadline;
            }
            if first > at {
                return Err("order cites future evidence".into());
            }
            Ok(cap)
        };
        let replacement = replacements
            .get(&(origin, listing))
            .into_iter()
            .flatten()
            .filter_map(|&(guard_oldest, valid_until_ns)| {
                (guard_oldest <= at && valid_until_ns > at).then_some(valid_until_ns)
            })
            .max();
        let latest = match current() {
            Ok(until) => Some(until).max(replacement),
            Err(reason) => {
                let Some(until) = replacement else { return Err(reason) };
                self.conditional_only.insert((key.0.clone(), key.1.clone(), immediate));
                Some(until)
            }
        };
        if let Some(end) = latest.filter(|&end| end < u64::MAX) {
            self.latest = self.latest.max(Some(end));
            let (earliest, latest) = self.horizons[usize::from(immediate)].get_or_insert((end, end));
            *earliest = (*earliest).min(end);
            *latest = (*latest).max(end);
        }
        Ok(learned_sides)
    }
}

/// Local column/leg names exist only while solving. Commit the complete
/// ordered economic requests before deriving any native idempotency keys.
fn issue(
    cursor: PolicyCursor,
    menu: [u8; 32],
    issued: view::Stamp,
    requests: &mut [OrderRequest],
    attribution: &mut [SleeveOrderRecord],
    branches: &mut [Value],
) -> Result<Issuance, String> {
    let mut content = Sha256::new()
        .chain_update(b"semarb:issuance:v1")
        .chain_update(menu)
        .chain_update(issued.wall_ns.to_le_bytes())
        .chain_update(issued.monotonic_ns.to_le_bytes());
    let mut encoded = Vec::new();
    for request in requests.iter() {
        encoded.clear();
        request.encode(&mut encoded);
        content.update(Sha256::digest(&encoded));
    }
    let issuance = Issuance { cursor, content: content.finalize().into() };
    let namespace = Sha256::digest(serde_json::to_vec(&issuance).map_err(|e| e.to_string())?);
    let mut ids = BTreeMap::new();
    for request in requests.iter_mut() {
        let digest = Sha256::new().chain_update(namespace)
            .chain_update(request.client_order_id.as_bytes()).finalize();
        let id = hex(&digest[..16]);
        let local = std::mem::replace(&mut request.client_order_id, id.clone());
        if ids.insert(local, id).is_some() {
            return Err("duplicate order in funded issuance".into());
        }
    }
    for request in requests.iter_mut() {
        if let Some(parent) = &mut request.contingent {
            parent.client_order_id = ids
                .get(&parent.client_order_id)
                .ok_or("missing contingent parent order")?
                .clone();
        }
    }
    for leg in attribution {
        leg.client_order_id = ids.get(&leg.client_order_id).ok_or("missing attributed order")?.clone();
    }
    for branch in branches {
        if let Some(orders) = branch.get_mut("orders").and_then(Value::as_array_mut) {
            for order in orders {
                let id = ids.get(order.as_str().ok_or("invalid branch order")?).ok_or("missing branch order")?;
                *order = Value::String(id.clone());
            }
        }
    }
    Ok(issuance)
}

/// Bind the canonical bytes and a separate, nonrenewable expiry to the action.
/// Orders honor their explicit economic deadline if present, or carry `u64::MAX` while
/// `QuoteGuard`, `SemanticGuard` + SHM `SemGen`, and source-epoch liveness enforce real-time
/// validity at `capture::orders::exercise` (zero arbitrary 2 s / 5 s transport ceilings).
fn authorize_requests(
    requests: &mut [OrderRequest],
    observed: impl Fn(&OrderRequest) -> Result<u64, String>,
) -> Result<Vec<Value>, String> {
    let mut witnesses = Vec::with_capacity(requests.len());
    for req in requests {
        let _obs = observed(req)?;
        let expiry = match req.deadline_monotonic_ns {
            0 => u64::MAX,
            earlier => earlier,
        };
        req.deadline_monotonic_ns = expiry;
        witnesses.push(desk::hot_path::Authorization::new(req, expiry)?.json());
    }
    Ok(witnesses)
}

/// Keep valuation work pending through an outstanding search and its durable
/// acknowledgment. A read freezes every change observed up to that point.
/// Crossings between two ledger receipts are first-class inputs.
#[derive(Default)]
struct ValuationWake {
    pending: bool,
    monotonic: Option<u64>,
    wall: Option<u64>,
}

impl ValuationWake {
    fn due(&self, now: tape::clock::Stamp) -> bool {
        self.pending
            || self.monotonic.is_some_and(|ns| now.monotonic_ns >= ns)
            || self.wall.is_some_and(|ns| now.wall_ns >= ns)
    }

    fn priced(deadlines: &[(Option<u64>, Option<u64>)]) -> Self {
        Self {
            pending: false,
            monotonic: deadlines.iter().filter_map(|deadline| deadline.0).min(),
            wall: deadlines.iter().filter_map(|deadline| deadline.1).min(),
        }
    }
}

fn live(mut fields: BTreeMap<String, String>) -> Result<(), String> {
    let ring = path(&mut fields, "--ring")?;
    let standby_socket = fields.remove("--standby").map(PathBuf::from);
    let tape = path(&mut fields, "--tape")?;
    let report = path(&mut fields, "--report")?;
    let until = fields
        .remove("--until")
        .map(|s| s.parse::<u64>().map_err(|_| "invalid terminal cut"))
        .transpose()?;
    let state_path = match fields.remove("--state") {
        Some(p) => PathBuf::from(p),
        None => report.with_extension("state.json"),
    };
    let forecasts = forecasts(&tape, &mut fields)?;
    if !fields.is_empty() {
        return Err(format!("unknown arguments {:?}\n{USAGE}", fields.keys()));
    }
    let pulse = pulse::Pulse::start().map_err(|e| format!("the heartbeat's thread: {e}"))?;
    if standby_socket.is_none() {
        handoff::own(&tape)?;
    }
    let blobs = tape::blob::BlobStore::for_tape_dir(&tape);
    // Start following publications before a potentially long checkpoint
    // restore. Authority still comes exclusively from recorded decisions.
    let mut follower = Follower::attach(&ring, Replica::new(blobs.clone()))
        .map_err(|e| format!("ring: {e}"))?;
    let decisions_lane = Submitter::decisions(&tape);
    let initial = policy_cursor(&decisions_lane, "")?;
    let latest_issued = latest_issuance(&decisions_lane)?;
    let owner = initial.owner.clone();
    let began_seq = if owner.run == follower.writer() {
        owner.epoch
    } else {
        0
    };
    let reactor = reaction::Handle::start(&tape, &ring, follower.writer(), began_seq)?;
    let mut snapshot = reactor.snapshot(&ring)?;
    // The fold thread's half of the economy. The pricing worker owns the other half.
    let mut folding = Folding::default();
    let mut fold_compiler = Compiler::default().with_bodies(Some(desk::tape_bodies(blobs.clone())));
    let economic = EconomicState::default();
    let mut tally = Tally::new(Meaning::subscribe(&tape)?)?;
    if state_path.exists() {
        let seed = load_seed_evidence(&state_path)?;
        if seed.source.cut == 0 || seed.source.first_ns > seed.source.through_ns {
            return Err("invalid empirical checkpoint span".into());
        }
        eprintln!("decide live: verifying {} at {} ({} fill contexts, {} reward contexts)",
            seed.digest, seed.source.cut, seed.fills.len(), seed.rewards.len());
        tally.checkpoint = Some(Checkpoint {
            path: state_path.clone(),
            seed,
            full_observations: follower.full_observations(),
        });
    }
    let mut standby = handoff::start(
        standby_socket,
        &state_path,
        tally.checkpoint.as_ref().map(|c| &c.seed),
    )?;
    let mut attachment = attachment::Attachment::open(&tape, tally.meaning.catalog_epoch()?)?;
    let mut zstar_tailer = forecasts.map(|reader| reader.attach(&tape, &initial)).transpose()?;
    // decide's own state comes from its last decision's root, or from nothing and the seed prior.
    // The planes come from their stores at the newest frontier either way: nothing recorded is
    // replayed to reach the present.
    pulse.stage(pulse::Stage::Repairing);
    let landing = Instant::now();
    let (carried, mut pending_feed, mut ledger) =
        match attachment.restore(&ring, &follower, &mut tally, latest_issued.as_ref())? {
            Some((feed, ledger, carried)) => (carried, Some(feed), ledger),
            None => (jump::Carried::genesis(seed_prior(&tape, &mut tally)?), None, Ledger::default()),
        };
    let mut latest_acked_seq = match &latest_issued {
        Some(receipt) => receipt.seq,
        None => 0,
    };
    (follower, _) = jump::land(&tape, &ring, &blobs, &mut tally, carried, &owner, false)?;
    // What the last landing took, and where decide has followed from since.
    let mut landed = jump::Landed { took: landing.elapsed(), at: Instant::now(), cut: tally.cut };
    eprintln!("decide live: attached at {}{}", tally.cut, match &pending_feed {
        Some(feed) => format!(" market {}/{}", feed.source.run(), feed.source.position()),
        None => String::new(),
    });
    if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
        log_mem_audit("attached", tally.cut, json!({
            "market_cells": follower.folded().market.cells().len(),
            "market_ticks": follower.folded().market.stream_ticks().len(),
            "began_seq": began_seq,
        }));
    }
    let mut empirical: Option<empirical::Handle> = None;
    let mut live_cells: Option<intake::markets::LiveCellsReader> = None;
    let mut chain = follower.chain().ok_or("a landed follower without its chain")?;
    let submit_hub = Arc::new(SubmitterHub::new(
        tape.clone(),
        ring.clone(),
        report.clone(),
        state_path.clone(),
        reactor,
        Arc::clone(&pulse),
    )?);
    // Async per-island pipeline: `"prepare"` runs incremental menus+credal, drops
    // `PricingSnapshot` immediately, and fans dirty `(funding-pool U payoff-coupling)` islands
    // into concurrent lock-free `"search-*"` workers feeding independent per-scope
    // `"submit-<scope>"` lanes (each owning its own `PolicyCursor` and `reaction::Handle`).
    // classified(measured_machine): four concurrent live search workers match probe-2's active venue pools without serializing unrelated islands
    const LIVE_SEARCH_WORKERS: usize = 4;
    let island_mode = until.is_none();
    let search_workers = if island_mode { LIVE_SEARCH_WORKERS } else { 1 };
    let search_pool = Arc::new(SearchPool::spawn(search_workers, Arc::clone(&submit_hub))?);
    let (schedule, jobs) = std::sync::mpsc::sync_channel::<PricingJob>(1);
    let (send_result, answers) = std::sync::mpsc::sync_channel(1);
    let mut portfolio = Portfolio { answers, searching: None, last_decided_cut: 0, deadlines: None };
    let submit = Arc::clone(&submit_hub);
    let worker_searches = Arc::clone(&search_pool);
    let worker_bodies = desk::tape_bodies(blobs.clone());
    let worker_blobs = blobs.clone();
    std::thread::Builder::new()
        .name("prepare".into())
        .spawn(move || {
            let mut economic = economic;
            let mut compiler = Compiler::default().with_bodies(Some(worker_bodies));
            let mut kinds: BTreeMap<String, u64> = BTreeMap::new();
            let mut tracker = IslandTracker::default();
            while let Ok(job) = jobs.recv() {
                let answer = job.price(
                    &mut economic,
                    &mut compiler,
                    &mut kinds,
                    &submit,
                    &worker_searches,
                    &worker_blobs,
                    &mut tracker,
                );
                if send_result.send(answer).is_err() {
                    break;
                }
            }
        })
        .map_err(|e| format!("prepare thread: {e}"))?;
    let mut wake = ValuationWake { pending: tally.cut != 0, ..Default::default() };
    let mut last_fill_evidence: (u64, Arc<desk::outcome::fills::FillEvidence>) = (0, Arc::default());
    let mut asked_stores = Instant::now();
    loop {
        // Freeze this prefix. New arrivals belong to the next valuation.
        let before_drain = tally.cut;
        let published = follower.published();
        pulse.progress(tally.cut, published);
        pulse.stage(pulse::Stage::Following);
        if until.is_some_and(|end| published > end) {
            return Err("publisher passed its terminal cut".into());
        }
        // Join the next valuation at its authenticated semantic reply.
        // Otherwise arrivals during every decode can overtake every proof.
        // Neither publication, the market feed, the reaction lane nor an
        // in-flight search waits on this consumer's choice of prefix.
        let mut through = if tally.market_owner_ready(&owner)? && tally.catalog_observed()
        {
            tally.meaning.valuation_limit(tally.cut, published)
        } else {
            published
        };
        let mut deliver = |state: &mut Tally, _| -> Result<(), String> {
            portfolio.ready(state, until == Some(state.cut))
        };
        {
            // classified(measured_machine): cap one batched empirical pause during ledger bursts so `<ring>.changes` never laps
            const EMP_BATCH_MAX: Duration = Duration::from_millis(250);
            let mut emp_batch: Option<(empirical::DecisionGuard<'_>, empirical::GridDirty, Instant)> = None;
            loop {
                if until == Some(tally.cut) {
                    if let Some((mut guard, dirty, _)) = emp_batch.take() {
                        guard.refresh_grids(follower.view(), &dirty);
                    }
                }
                deliver(&mut tally, chain)?;
                if !needs_ledger_poll(through, published, follower.covered()) {
                    break;
                }
                match follower
                    .poll_through(through)
                    .map_err(|s| format!("ring stopped: {s:?}"))?
                {
                    Followed::Step(applied) => {
                        let prior_cut = tally.cut;
                        tally.step_published(&applied, follower.folded(), follower.heads())?;
                        if let Some(emp) = &empirical {
                            let (guard, dirty, started_batch) = match emp_batch.as_mut() {
                                Some(batch) => batch,
                                None => emp_batch.insert((
                                    emp.pause_for_decision()?,
                                    empirical::GridDirty::default(),
                                    Instant::now(),
                                )),
                            };
                            guard.apply_step(
                                prior_cut,
                                &applied.receipt,
                                &mut follower,
                                &applied.outcome,
                                dirty,
                            )?;
                            if started_batch.elapsed() >= EMP_BATCH_MAX {
                                if let Some((mut guard, dirty, _)) = emp_batch.take() {
                                    guard.refresh_grids(follower.view(), &dirty);
                                }
                            }
                        }
                        chain = applied.chain;
                        wake.pending = true;
                    }
                    Followed::Gap { .. } => {
                        // Flush any dirty grids and drop the batched guard before `emp.jump` reacquires.
                        if let Some((mut guard, dirty, _)) = emp_batch.take() {
                            guard.refresh_grids(follower.view(), &dirty);
                        }
                        // The rings overwrote steps decide had not taken. Stand at the stores'
                        // newest frontier instead of reading the history between.
                        pulse.stage(pulse::Stage::Repairing);
                        let landing = Instant::now();
                        let carried = jump::Carried::taken(&mut follower)?;
                        let (next_follower, crossed) =
                            jump::land(&tape, &ring, &blobs, &mut tally, carried, &owner, true)?;
                        follower = next_follower;
                        if crossed.is_some() {
                            if let Some(emp) = &empirical {
                                emp.jump(tally.cut, follower.folded())?;
                            }
                            if let Some(cells) = &mut live_cells {
                                cells.reset();
                            }
                        }
                        landed = jump::Landed { took: landing.elapsed(), at: Instant::now(), cut: tally.cut };
                        chain = follower.chain().ok_or("a landed follower without its chain")?;
                        through = through.max(tally.cut);
                        pulse.progress(tally.cut, follower.published());
                        pulse.stage(pulse::Stage::Following);
                        wake.pending = true;
                    }
                    Followed::Level => break,
                }
            }
            if let Some((mut guard, dirty, _)) = emp_batch.take() {
                guard.refresh_grids(follower.view(), &dirty);
            }
        }
        let terminal = until == Some(tally.cut);
        if let Some(deadlines) = portfolio.deadlines.take() {
            let mut all = deadlines;
            all.push(folding.bankroll.next_deadline());
            wake = ValuationWake::priced(&all);
        }
        let (submitter_idle, recorded_acks) = submit_hub.drain_recorded()?;
        for (ack_cut, equity, at_ns, digest, issued) in recorded_acks {
            empirical
                .as_ref()
                .ok_or("decision ACK without empirical worker")?
                .recorded_cut(ack_cut)?;
            ledger.note(&equity, &at_ns);
            if issued.seq >= latest_acked_seq {
                latest_acked_seq = issued.seq;
                attachment.acknowledge(digest, issued);
            }
        }
        // A decide the publishers have left behind stands at the stores' newest frontier rather
        // than taking every step to it: a valuation at a trailing ledger clock judges live books
        // by a stale one. Only between valuations, with nothing in flight (including an in-flight
        // catalog reply that intentionally holds `through = cut`), and only where the landing
        // beats following ([`jump::Landed::beaten_by`]).
        if submitter_idle
            && portfolio.searching.is_none()
            && search_pool.idle()
            && asked_stores.elapsed() >= jump::ASK_EVERY
        {
            asked_stores = Instant::now();
            let trailing = follower.view().last_stamp().and_then(|stamp| {
                tape::clock::now().wall_ns.checked_sub(stamp.wall_ns)
            });
            if trailing.is_some_and(|ns| u128::from(ns) > jump::BEHIND.as_nanos())
                && jump::frontier(&tape)?.is_some_and(|frontier| landed.beaten_by(frontier, tally.cut))
            {
                pulse.stage(pulse::Stage::Repairing);
                let landing = Instant::now();
                let carried = jump::Carried::taken(&mut follower)?;
                let (next_follower, crossed) =
                    jump::land(&tape, &ring, &blobs, &mut tally, carried, &owner, false)?;
                follower = next_follower;
                if crossed.is_some() {
                    if let Some(emp) = &empirical {
                        emp.jump(tally.cut, follower.folded())?;
                    }
                    if let Some(cells) = &mut live_cells {
                        cells.reset();
                    }
                }
                landed = jump::Landed { took: landing.elapsed(), at: Instant::now(), cut: tally.cut };
                chain = follower.chain().ok_or("a landed follower without its chain")?;
                pulse.progress(tally.cut, follower.published());
                wake.pending = true;
                continue;
            }
        }
        if !tally.market_owner_ready(&owner)? {
            pulse.stage(pulse::Stage::AwaitingOwner);
            if terminal {
                return Err("recording ended before the market owner began".into());
            }
            std::thread::yield_now();
            continue;
        }
        if tally.checkpoint.is_some() {
            pulse.stage(pulse::Stage::AwaitingCheckpoint);
            if terminal {
                return Err("recording ended before empirical checkpoint".into());
            }
            std::thread::yield_now();
            continue;
        }
        // The seed covers an exclusive position in one recording. Attach the background
        // empirical accumulator to `<ring>.changes` and the hot decision loop directly to SHM
        // `Cells` so market bursts never head-of-line block custody polls or live pricing.
        let empirical = match &mut empirical {
            Some(handle) => handle,
            None => {
                let feed = match pending_feed.take() {
                    Some(feed) => feed,
                    None => {
                        let run = follower.writer();
                        let start = match tally.prediction.market_cursor() {
                            Some((old, end)) if old == run => end,
                            previous @ Some(_) => {
                                tally.prediction.replace_market(previous, run)?;
                                0
                            }
                            None => 0,
                        };
                        market::Feed::live(&ring, run, start)?
                    }
                };
                let pred = std::mem::replace(&mut tally.prediction, prediction::State::new()?);
                tally.prediction_offloaded = true;
                let emp_market = follower.folded().market.clone();
                let handle =
                    empirical::Handle::start(pred, feed, emp_market, follower.view(), tally.cut)?;
                let reader = intake::markets::LiveCellsReader::open(&ring)
                    .map_err(|e| format!("live market cells: {e}"))?;
                if reader.run() != handle.run() {
                    return Err("live cells and market changes belong to different runs".into());
                }
                live_cells = Some(reader);
                tally.reread_market = true;
                if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
                    log_mem_audit("empirical_started", tally.cut, json!({
                        "market_cells": follower.folded().market.cells().len(),
                        "market_ticks": follower.folded().market.stream_ticks().len(),
                    }));
                }
                empirical.insert(handle)
            }
        };
        let live_cells = live_cells.as_mut().ok_or("missing live cells reader")?;
        if empirical.run() != follower.writer() || live_cells.run() != follower.writer() {
            return Err("market and ledger publications belong to different runs".into());
        }
        empirical.check_fatal()?;
        // Let the independent catalog reader decode during market repair.
        let readiness = if tally.cut != 0 {
            tally.semantics_ready(follower.covered())?
        } else {
            SemanticReady::Waiting
        };
        let paired = readiness.is_ready();
        wake.pending |= readiness.updated();
        if let Some(reader) = &mut zstar_tailer {
            wake.pending |= reader.refresh(tally.cut)?;
        }
        pulse.stage(pulse::Stage::Draining);
        let (emp_changed, _emp_reread) = empirical.take_activity();
        let terminal_drained = if terminal {
            empirical.drain_to_idle()?
        } else {
            false
        };
        let live_sync = live_cells
            .sync(follower.market_mut())
            .map_err(|e| format!("live cells sync: {e}"))?;
        let observed = tape::clock::now();
        let changed_market = live_sync.changed || emp_changed || terminal_drained;
        wake.pending |= changed_market;
        // Index actual new receipts while solving or awaiting custody.
        // The old snapshot still owns its priced inputs and issuance chain.
        // Syncing live SHM Cells here neither consumes a wake nor advances the WAL read.
        if changed_market || tally.cut != before_drain || tally.reset_market || tally.reread_market {
            let (clocks, changed) = folding.observe(
                follower.market_mut(),
                tally.cut,
                std::mem::take(&mut tally.reset_market),
                std::mem::take(&mut tally.reread_market),
            );
            snapshot.advance(&follower.folded().market, live_cells, &clocks, &changed)?;
        }
        if submitter_idle && portfolio.searching.is_none() && search_pool.idle() && standby.is_none() {
            attachment.maintain_empirical(&follower, &tally, empirical, &ledger, terminal)?;
        }
        // Decode and lower off this thread. The market read remains
        // independently current and the capture owner rechecks custody.
        if let Some(candidate) = standby.take_if(|_| paired) {
            candidate.activate(&tape, tally.first_ns, tally.cut)?;
            // The publisher may have advanced during the ownership change.
            // Refresh the frontier before scheduling any valuation.
            wake.pending = true;
            continue;
        }
        if let Some(Search { change, .. }) = &portfolio.searching {
            pulse.stage(pulse::Stage::Searching);
            if wake.due(tape::clock::now()) {
                change.notify();
            }
            if follower.published() == tally.cut {
                std::thread::yield_now();
            }
            continue;
        }
        if terminal && zstar_tailer.as_ref().is_some_and(zstar::Live::pending) {
            std::thread::yield_now();
            continue;
        }
        if terminal && !wake.pending {
            search_pool.wait_idle()?;
            let decided_cut = portfolio.last_decided_cut.max(search_pool.last_decided_cut());
            if decided_cut != tally.cut {
                return Err("terminal input not evaluated".into());
            }
            submit_hub.wait_idle()?;
            load_seed_evidence(&state_path)?;
            eprintln!(
                "decide live: terminal applied={} evidence={} recorded={}",
                follower.view().cut_u64(),
                tally.cut,
                decided_cut
            );
            return Ok(());
        }
        // No search is running, so the worker has dropped every snapshot it read: one still
        // held would leave the projection unable to step, and no valuation would follow.
        if !folding.ready() {
            return Err("a pricing snapshot outlived its valuation".into());
        }
        if paired && wake.due(observed) {
            pulse.stage(pulse::Stage::Pricing);
            let started = Instant::now();
            let cut = follower.view().cut_u64();
            let custody = follower.view().last_stamp().ok_or("decision without a receipt stamp")?;
            let refreshing = Instant::now();
            let profile = std::env::var_os("SEMARB_DESK_PROFILE").is_some();
            // Park the background empirical worker strictly across the `< 5 ms` atomic CoW
            // boundary capture (`live_cells.sync` + `slot_witnesses` + `seal_read` + `O(|dirty|)`
            // CoW `FillsSnapshot`) so `live_cells >= emp_fold` and `seal_read` monotonicity stay
            // 100% replay-exact, then unpause `empirical` IMMEDIATELY before `folding.freeze()`
            // (`projector_advance`) so `<ring>.changes` never laps.
            let mut emp_guard = empirical.pause_for_decision()?;
            let t_paused = profile.then(|| refreshing.elapsed().as_secs_f64());
            let _ = live_cells
                .sync(follower.market_mut())
                .map_err(|e| format!("live cells sync: {e}"))?;
            let t_synced = profile.then(|| refreshing.elapsed().as_secs_f64());
            if profile {
                log_mem_audit("after_live_sync", cut, json!({
                    "market_cells": follower.folded().market.cells().len(),
                    "market_ticks": follower.folded().market.stream_ticks().len(),
                }));
            }
            emp_guard.sync_non_integer_series(follower.market_mut());
            let emp_witnesses = emp_guard.slot_witnesses();
            let ahead = live_cells.witnesses_ahead_of(&emp_witnesses);
            let ahead_len = ahead.len();
            let t_witnesses = profile.then(|| refreshing.elapsed().as_secs_f64());
            let live_read = market::commit_live_cells(&ahead);
            let t_commit = profile.then(|| refreshing.elapsed().as_secs_f64());
            let observed = tape::clock::now();
            // A failed or unfunded read cannot rearm a spent timer. Only
            // deadlines computed for the new menu describe future work.
            wake = ValuationWake::default();
            let boundary = if observed.monotonic_ns < custody.monotonic_ns
                || observed.wall_ns == 0
                || live_read.as_ref().is_some_and(|live| live.last_ns > observed.monotonic_ns)
            {
                drop(emp_guard);
                Err("valuation clock or market cursor regressed".into())
            } else {
                // `capture_boundary` consumes `emp_guard`, immediately unpausing `empirical`.
                emp_guard.capture_boundary(cut, observed.wall_ns, observed.monotonic_ns, live_read)
            };
            let t_boundary = profile.then(|| refreshing.elapsed().as_secs_f64());
            if profile {
                log_mem_audit("after_boundary", cut, json!({
                    "ahead_len": ahead_len,
                }));
            }
            let (clocks, changed) = folding.observe(
                follower.market_mut(),
                cut,
                std::mem::take(&mut tally.reset_market),
                std::mem::take(&mut tally.reread_market),
            );
            let t_observe = profile.then(|| refreshing.elapsed().as_secs_f64());
            snapshot.refresh(&follower.folded().market, live_cells, &clocks, &changed)?;
            let refresh = refreshing.elapsed();
            if profile {
                log_mem_audit("after_snapshot_refresh", cut, json!({
                    "changed_slots": changed.len(),
                }));
            }
            if profile {
                eprintln!("refresh_stage {}", json!({
                    "cut": cut,
                    "pause_s": t_paused,
                    "sync_s": t_synced.zip(t_paused).map(|(b, a)| b - a),
                    "witnesses_s": t_witnesses.zip(t_synced).map(|(b, a)| b - a),
                    "commit_s": t_commit.zip(t_witnesses).map(|(b, a)| b - a),
                    "capture_s": t_boundary.zip(t_commit).map(|(b, a)| b - a),
                    "boundary_s": t_boundary.zip(t_synced).map(|(b, a)| b - a),
                    "observe_s": t_observe.zip(t_boundary).map(|(b, a)| b - a),
                    "snapshot_s": t_observe.map(|a| refresh.as_secs_f64() - a),
                    "total_s": refresh.as_secs_f64(),
                    "ahead_len": ahead_len,
                    "changed_slots": changed.len(),
                }));
            }
            let frozen = match boundary {
                Ok(boundary) => {
                    let issued = view::Stamp {
                        wall_ns: observed.wall_ns,
                        monotonic_ns: observed.monotonic_ns,
                    };
                    match folding.freeze(follower.folded(), &mut fold_compiler, issued, &tally.sleeves) {
                        Ok(Some(fold)) => Ok(Some((fold, boundary))),
                        Ok(None) => {
                            empirical.discard_pending();
                            Ok(None)
                        }
                        Err(why) => {
                            empirical.discard_pending();
                            Err(why)
                        }
                    }
                }
                Err(why) => Err(why),
            };
            match frozen {
                Ok(Some((fold, boundary))) => {
                    if profile {
                        let (proj_books, proj_ticks, proj_claims, proj_roster) =
                            folding.projector.audit_counts();
                        let counts = search_pool.counts();
                        log_mem_audit("after_freeze", cut, json!({
                            "proj_books": proj_books,
                            "proj_ticks": proj_ticks,
                            "proj_claims": proj_claims,
                            "proj_roster": proj_roster,
                            "sem_declared": fold.semantic.declared.len(),
                            "sem_ancestors": fold.semantic.ancestors.len(),
                            "search_running": counts.map(|(r, _)| r),
                            "search_pending": counts.map(|(_, p)| p),
                        }));
                    }
                    let sealed = boundary.into_sealed(
                        &fold.snapshot,
                        fold.reset,
                        &mut last_fill_evidence,
                    );
                    if profile {
                        log_mem_audit("after_sealed", cut, json!({
                            "obs_paths": sealed.obs.paths.len(),
                        }));
                    }
                    let read = sealed.read.clone();
                    let issue = PricingCut {
                        cut,
                        started,
                        seed: Arc::new(FrozenSeed::capture_with(
                            &tally,
                            chain,
                            sealed.market_cursor,
                            Arc::clone(&sealed.fills_kinds),
                            Arc::clone(&sealed.rewards_kinds),
                        )),
                    };
                    match tally.live_evidence_from_empirical(sealed) {
                        Ok(evidence) => {
                            let change = Arc::new(conditional::Change::default());
                            schedule.send(PricingJob {
                                fold,
                                evidence,
                                zstar: zstar_tailer.as_ref().map(|reader| reader.current().clone()),
                                market: read,
                                chain,
                                ledger: ledger.clone(),
                                change: Arc::clone(&change),
                                issue,
                                reaction: snapshot.publication(),
                                refresh,
                                island_mode,
                            }).map_err(|_| "portfolio worker stopped")?;
                            portfolio.searching = Some(Search { cut, change });
                        }
                        Err(reason) => {
                            empirical.discard_pending();
                            let timeout = issue.timeout();
                            submit_hub.dispatch(
                                "",
                                ScopeSubmitJob {
                                    cut,
                                    result: Err(reason),
                                    snapshot: None,
                                    seed: issue.seed,
                                    timeout,
                                },
                            )?;
                        }
                    }
                }
                Ok(None) => {
                    wake = ValuationWake::priced(&[folding.bankroll.next_deadline()]);
                }
                Err(reason) => {
                    let issue = PricingCut {
                        cut,
                        started,
                        seed: Arc::new(FrozenSeed::capture_with(
                            &tally,
                            chain,
                            None,
                            Arc::default(),
                            Arc::default(),
                        )),
                    };
                    let timeout = issue.timeout();
                    submit_hub.dispatch(
                        "",
                        ScopeSubmitJob {
                            cut,
                            result: Err(reason),
                            snapshot: None,
                            seed: issue.seed,
                            timeout,
                        },
                    )?;
                }
            }
            continue;
        }
        pulse.stage(pulse::Stage::Idle);
        std::thread::yield_now();
    }
}

/// Build a warm start by applying exactly the desk's execution and reward
/// observations on a prefix. No menu, simulated orders or retrospective fills.
fn learn(mut fields: BTreeMap<String, String>) -> Result<(), String> {
    let tape = path(&mut fields, "--tape")?;
    let out = path(&mut fields, "--state-out")?;
    let until = fields.remove("--until")
        .map(|s| s.parse::<u64>().map_err(|_| "invalid final record"))
        .transpose()?;
    let mut reader = TapeReader::open(&tape).map_err(|e| format!("open tape: {e}"))?;
    let mut tally = Tally::for_tape(&tape, desk::tape_bodies(reader.blob_store()))?;
    if let Some(path) = fields.remove("--state") {
        apply_seed_evidence(&mut tally, &load_seed_evidence(Path::new(&path))?)?;
    }
    if !fields.is_empty() {
        return Err(format!("unknown arguments {:?}\n{USAGE}", fields.keys()));
    }
    let mut fold = Intake::with_blob_store(reader.blob_store());
    let mut publisher = intake::bus::Publisher::new(Intake::new()).publication();
    let mut chain = [0; 32];
    while until.is_none_or(|last| tally.cut <= last) {
        let Some(env) = reader.read_next().map_err(|e| format!("read tape: {e}"))? else {
            if until.is_some() {
                return Err(format!("recording ended at cut {}", tally.cut));
            }
            break;
        };
        let step = fold.take(&env);
        let receipt = intake::bus::Receipt::of(&env.record);
        tally.step_fast_only(&receipt, fold.folded(), &step)?;
        chain = publisher.publish(receipt, step).map_err(|e| format!("publish: {e}"))?.chain;
        if tally.cut.is_power_of_two() {
            eprintln!("decide learn: cut {} kinds {}", tally.cut, tally.prediction.fills.kinds().len());
        }
    }
    if tally.cut == 0 {
        return Err("empty recording".into());
    }
    let seed = snapshot_seed_evidence(&tally, chain);
    save_seed_evidence(&out, &seed)?;
    println!("{}", json!({
        "cut": tally.cut, "chain": hex(&chain), "seed": seed.digest,
        "wall_ns": tally.through_ns, "fill_contexts": seed.fills.len(),
        "arrival_labels": seed.fills.iter().map(|(_, c)| c.labels).sum::<u64>(),
        "reward_contexts": seed.rewards.len(),
    }));
    Ok(())
}

fn shadow(mut fields: BTreeMap<String, String>) -> Result<(), String> {
    let tape = path(&mut fields, "--tape")?;
    let report = path(&mut fields, "--report")?;
    let mut record_bound = |name: &str| match fields.remove(name) {
        None => Ok(None),
        Some(text) => text
            .parse::<u64>()
            .map(Some)
            .map_err(|_| format!("{name} is a record of the tape")),
    };
    let from = record_bound("--from")?;
    let until = record_bound("--until")?;
    // Fixed exclusive cuts provide repeatable warm vs cold diagnostics.
    // Only the choice of inputs changes. Authority still starts at the read.
    let mut cuts = fields.remove("--cuts").map(|list| {
        let values = list.split(',').map(|item| item.parse::<u64>().map_err(|_| "invalid shadow cut"))
            .collect::<Result<VecDeque<_>, _>>()?;
        if values.front() == Some(&0) || !values.iter().is_sorted_by(|a, b| a < b)
            || from.is_some() || until.is_some()
        {
            return Err("--cuts requires strictly increasing positive cuts without --from or --until");
        }
        Ok(values)
    }).transpose()?;
    let state_path = fields.remove("--state").map(PathBuf::from);
    let mut zstar_tailer = forecasts(&tape, &mut fields)?;
    if !fields.is_empty() {
        return Err(format!("unknown arguments {:?}\n{USAGE}", fields.keys()));
    }
    let mut reader = TapeReader::open(&tape).map_err(|e| format!("open tape: {e}"))?;
    let mut fold = Intake::with_blob_store(reader.blob_store());
    let mut publisher = intake::bus::Publisher::new(Intake::new()).publication();
    let mut out =
        BufWriter::new(File::create(&report).map_err(|e| format!("{}: {e}", report.display()))?);
    let mut compiler = Compiler::default().with_bodies(Some(desk::tape_bodies(reader.blob_store())));
    let mut ledger = Ledger::default();
    let mut kinds: BTreeMap<String, u64> = BTreeMap::new();
    let mut tally = Tally::for_tape(&tape, desk::tape_bodies(reader.blob_store()))?;
    if let Some(p) = &state_path {
        if p.exists() {
            let seed = load_seed_evidence(p)?;
            apply_seed_evidence(&mut tally, &seed)?;
        }
    }
    // The next decision is due once the tape's clock has passed the last one's time plus what it
    // took to make: as often as deciding allows, as it would have run live.
    let mut economic = EconomicState::default();
    let mut folding = Folding::default();
    let mut due_ns = Q::zero();
    let mut decided = 0u64;
    let mut unfunded = 0u64;
    let began = Instant::now();
    // Seconds spent in the view's fold and in the tally beside it.
    let mut spent = [Duration::ZERO; 2];
    while let Some(env) = reader.read_next().map_err(|e| format!("read tape: {e}"))? {
        if until.is_some_and(|last| env.seq.0 > last) {
            break;
        }
        let t0 = Instant::now();
        let step = fold.take(&env);
        let t1 = Instant::now();
        let receipt = intake::bus::Receipt::of(&env.record);
        tally.step(&receipt, fold.folded(), &step)?;
        let chain = publisher
            .publish(receipt, step)
            .map_err(|e| format!("shadow chain: {e}"))?
            .chain;
        spent[0] += t1 - t0;
        spent[1] += t1.elapsed();
        // Progress at each power-of-two record, as a line of its own on standard error.
        if env.seq.0.is_power_of_two() {
            let rss_mb = current_rss_mib();
            eprintln!(
                "decide shadow: record {} folded in {:.0} s (view {:.0}, tally {:.0}), {decided} decisions, rss={rss_mb} MiB",
                env.seq.0,
                began.elapsed().as_secs_f64(),
                spent[0].as_secs_f64(),
                spent[1].as_secs_f64(),
            );
        }
        if from.is_some_and(|first| env.seq.0 < first) {
            continue;
        }
        let view = fold.folded();
        let Some(now) = view.current_utc() else {
            continue;
        };
        let at = now.ticks_ns().to_q();
        if let Some(targets) = &mut cuts {
            if targets.front() != Some(&view.cut_u64()) {
                continue;
            }
            targets.pop_front();
        } else if at.compare(&due_ns) == exact::num::Cmp::Less {
            continue;
        }
        let started = Instant::now();
        let zstar_reads = zstar_tailer.as_mut().map(|t| t.poll(view.cut_u64())).transpose()?;
        let cut = view.cut_u64();
        folding.observe(
            &mut fold.folded_mut().market,
            cut,
            std::mem::take(&mut tally.reset_market),
            std::mem::take(&mut tally.reread_market),
        );
        let view = fold.folded();
        let made = tally.borrow_evidence(zstar_reads).and_then(|evidence| {
            let custody = view.last_stamp().ok_or("decision without a receipt stamp")?;
            let issued = match evidence.market.as_ref() {
                Some(read) => read.at(custody)?,
                None => custody,
            };
            let Some(frozen) = folding.freeze(view, &mut compiler, issued, evidence.sleeves)? else {
                return Ok(None);
            };
            let made = prepare_at(
                &frozen,
                &mut compiler,
                evidence,
                &mut kinds,
                chain,
                &ledger,
                0,
                Some(Arc::new(conditional::Change::shadow(started))),
                None,
                &mut economic,
                None,
            )?
            .map(|work| work())
            .transpose()?;
            Ok(made)
        });
        let line = match made {
            Ok(None) => {
                unfunded += 1;
                None
            }
            Ok(Some(made)) => {
                ledger.note(&made.equity, &made.at_ns);
                decided += 1;
                Some(json!({
                    "decision": made.record,
                    "requests_hex": made.requests.iter().map(|request| {
                        let mut bytes = Vec::new();
                        request.encode(&mut bytes);
                        hex(&bytes)
                    }).collect::<Vec<_>>(),
                    "seconds": started.elapsed().as_secs_f64(),
                    "timing": made.timing,
                }))
            }
            Err(reason) => Some(json!({"cut": view.cut_u64(), "error": reason})),
        };
        if let Some(line) = line {
            writeln!(out, "{line}").map_err(|e| e.to_string())?;
            out.flush().map_err(|e| e.to_string())?;
        }
        if cuts.as_ref().is_some_and(VecDeque::is_empty) {
            break;
        }
        let took = Q::from_u64(
            u64::try_from(started.elapsed().as_nanos()).map_err(|_| "decision time overflow")?,
        );
        due_ns = at.add(&took);
    }
    if let Some(missing) = cuts.and_then(|targets| targets.front().copied()) {
        return Err(format!("tape lacks timed shadow cut {missing}"));
    }
    eprintln!("decide shadow: {decided} decisions, {unfunded} cuts with no funded pool");
    Ok(())
}

/// The evidence a recorded decision cites: the cut it was read at, the tally's gaps then,
/// deferred System One schedules, and the digest of its counts.
struct Cited {
    market: Option<Value>,
    market_blob: bool,
    at: u64,
    gaps: Vec<(u64, u64)>,
    semantic_next: u64,
    /// Exclusive receipt cut from which the semantic fold booted (`0` for cut-0 folds).
    semantic_origin: u64,
    /// Whether the semantic fold retracted ended/closed/settled clauses after absorbing their
    /// sufficient statistics.
    semantic_evict_ended: bool,
    /// The receipt the publication it priced from was next to take, or `None` for a blank publication.
    semantic_publication: Option<u64>,
    counts: String,
    replay_after: Option<usize>,
}

/// One interpretation of durable issuance and the ordered evidence it
/// cites. Restart stops at custody's verified receipt. Audit checks all.
struct Recorded {
    activations: reaction::replay::Activations,
    recorded: BTreeMap<(u64, u64), Vec<u8>>,
    cited: BTreeMap<(u64, u64), Cited>,
    gaps: Vec<(u64, u64)>,
    cited_seed: Option<String>,
    split: Option<reaction::replay::Split>,
}

fn decision_history(tape: &Path, through: Option<&PolicyCursor>) -> Result<Recorded, String> {
    // The WAL sequence orders distinct publications at one evidence prefix.
    let mut recorded: BTreeMap<(u64, u64), Vec<u8>> = BTreeMap::new();
    let mut activations = reaction::replay::Activations::default();
    let mut owner: Option<intake::execution::PolicyOwner> = None;
    let mut cursors: BTreeMap<String, PolicyCursor> = BTreeMap::new();
    let mut source = None;
    let mut first_run = None;
    let mut reader = TapeReader::open(tape).map_err(|e| format!("open tape: {e}"))?;
    let last = through.map(|head| match &head.prior {
        Some(receipt) => receipt.seq,
        None => head.owner.epoch,
    });
    while last.is_none_or(|seq| reader.next_seq().0 <= seq) {
        let Some(env) = reader.read_next().map_err(|e| format!("read tape: {e}"))? else { break };
        if source.is_none() {
            source = Some(tape::blob::sha256_bytes(&tape::record::encode_envelope(&env).map_err(|e| e.to_string())?));
        }
        if let Record::Began { run_id, .. } = &env.record {
            first_run.get_or_insert(*run_id);
            activations.clear();
            let run_owner = intake::execution::PolicyOwner {
                tape: source.ok_or("missing source epoch")?, epoch: env.seq.0, run: *run_id,
            };
            owner = Some(run_owner.clone());
            cursors.clear();
            cursors.insert(String::new(), PolicyCursor::new(run_owner));
        }
        if let Record::OrderIntent { origin, payload, .. } = &env.record {
            activations.intent(origin, env.seq.0, payload)?;
        }
        if matches!(&env.record, Record::Frame { origin, channel, kind: intake::execution::ACTIVATION_KIND, .. }
            if origin == intake::execution::VERIFIER_ORIGIN && channel == intake::execution::VERIFIER_CHANNEL)
        {
            activations.accept(&env.record, env.seq.0)?;
        }
        if let Record::EconomicDecision {
            cut,
            schema,
            payload,
        } = &env.record
        {
            let run_owner = owner.clone().ok_or("decision before run")?;
            let digest = tape::blob::sha256_bytes(payload);
            let mut retain = false;
            let mut nonempty = false;
            let mut scope = String::new();
            if *schema == ECONOMIC_INLINE_SCHEMA {
                if cut.0 > env.seq.0 {
                    return Err("decision cites a future prefix".into());
                }
                #[derive(serde::Deserialize)]
                struct Header {
                    issuance: Issuance,
                    orders: Vec<String>,
                    #[serde(default)]
                    retain_grant: bool,
                }
                let header: Header = serde_json::from_slice(payload).map_err(|e| format!("issuance at {}: {e}", env.seq.0))?;
                scope = header.issuance.cursor.scope.clone();
                let current = cursors
                    .entry(scope.clone())
                    .or_insert_with(|| PolicyCursor::for_scope(run_owner.clone(), scope.clone()));
                if header.issuance.cursor != *current {
                    return Err("decision issuance lineage mismatch".into());
                }
                retain = header.retain_grant;
                nonempty = !header.orders.is_empty();
                recorded.insert((cut.0, env.seq.0), payload.clone());
            }
            let current = cursors
                .entry(scope.clone())
                .or_insert_with(|| PolicyCursor::for_scope(run_owner, scope.clone()));
            if !retain {
                if nonempty {
                    activations.stage(current, env.seq.0, digest)?;
                } else {
                    activations.clear_scope(&scope);
                }
            }
            current.commit(env.seq.0, digest, retain)?;
        }
    }
    if let Some(expected) = through {
        if cursors.get(&expected.scope) != Some(expected) {
            return Err("decision WAL differs from the custody cursor".into());
        }
    }
    // The last affecting semantic receipt and the count digest are checked independently.
    let mut cited: BTreeMap<(u64, u64), Cited> = BTreeMap::new();
    let mut gaps: Vec<(u64, u64)> = Vec::new();
    let mut cited_seed: Option<Option<String>> = None;
    let mut paired = None;
    for (&key, bytes) in &recorded {
        let cut = &key.0;
        let record: Value =
            serde_json::from_slice(bytes).map_err(|e| format!("decision at {cut}: {e}"))?;
        if record.get("menu_version").and_then(Value::as_u64) != Some(MENU_VERSION) {
            return Err(format!("decision at {cut} needs its original menu protocol for replay"));
        }
        let evidence = record
            .get("evidence")
            .ok_or_else(|| format!("the decision at {cut} cites no evidence"))?;
        let joined = match (evidence.get("catalog"), evidence.get("custody")) {
            (Some(_), Some(_)) => true,
            (None, None) if evidence.get("market").is_none() => false,
            (None, None) | (Some(_), None) | (None, Some(_)) => {
                return Err(format!("decision at {cut} needs both publication heads"));
            }
        };
        if paired.replace(joined).is_some_and(|prior| prior != joined) {
            return Err("decision stream changed its evidence protocol".into());
        }
        let at = evidence
            .get("cut")
            .and_then(Value::as_u64)
            .ok_or("evidence without its cut")?;
        if at > *cut {
            return Err(format!("future evidence {at} at decision {cut}"));
        }
        let stated_seed = evidence
            .get("seed")
            .and_then(Value::as_str)
            .map(str::to_owned);
        match &cited_seed {
            None => cited_seed = Some(stated_seed),
            Some(prev) if *prev != stated_seed => {
                return Err(format!(
                    "the decision at {cut} changed evidence seed mid-tape"
                ));
            }
            Some(_) => {}
        }
        let stated: Vec<(u64, u64)> = serde_json::from_value(
            evidence
                .get("gaps")
                .cloned()
                .ok_or("evidence without its gaps")?,
        )
        .map_err(|e| format!("evidence gaps at {cut}: {e}"))?;
        let counts = evidence
            .get("counts")
            .and_then(Value::as_str)
            .ok_or("evidence without its counts")?;
        let semantic_next = evidence.get("semantic_next").and_then(Value::as_u64)
            .ok_or_else(|| format!("decision at {cut} requires its original semantic replay protocol"))?;
        if semantic_next > at {
            return Err(format!("future semantic evidence at {cut}"));
        }
        let semantic_publication = match evidence.get("semantic_publication") {
            Some(Value::Null) => None,
            Some(raw) => {
                let pub_cut = raw.as_u64().ok_or_else(|| {
                    format!("decision at {cut} names an invalid publication it priced from")
                })?;
                if pub_cut > at {
                    return Err(format!("future semantic publication at {cut}"));
                }
                Some(pub_cut)
            }
            None => return Err(format!("decision at {cut} names no publication it priced from")),
        };
        let semantic_origin = match evidence.get("semantic_origin") {
            None => 0u64,
            Some(raw) => {
                let origin = raw.as_u64().filter(|&n| n > 0).ok_or_else(|| {
                    format!("decision at {cut} names an invalid semantic origin")
                })?;
                match semantic_publication {
                    Some(pub_cut) if origin <= pub_cut => origin,
                    Some(_) => return Err(format!("semantic origin past publication at {cut}")),
                    None => return Err(format!("blank publication cannot name a semantic origin at {cut}")),
                }
            }
        };
        let semantic_evict_ended = match evidence.get("semantic_evict_ended") {
            None => false,
            Some(Value::Bool(true)) => {
                if semantic_publication.is_none() {
                    return Err(format!("blank publication cannot set semantic_evict_ended at {cut}"));
                }
                true
            }
            Some(_) => {
                return Err(format!("decision at {cut} names an invalid semantic_evict_ended"));
            }
        };
        if stated.len() < gaps.len() || stated[..gaps.len()] != gaps[..] {
            return Err(format!(
                "the decision at {cut} states gaps its predecessors' do not begin"
            ));
        }
        gaps = stated.clone();
        let replay_after = match (
            evidence.get("search_budget_hit"),
            evidence.get("repricing_interrupted_after"),
        ) {
            (None, None) => None,
            (Some(Value::Bool(true)), None) => Some(0),
            (None, Some(count)) => {
                let n = count.as_u64().filter(|&n| n > 0).ok_or("invalid completed searches")?;
                Some(usize::try_from(n).map_err(|_| "search count overflow")?)
            }
            _ => return Err("conflicting interruption evidence".into()),
        };
        let (market, market_blob) = match evidence.get("market") {
            None => (None, false),
            Some(raw_market) => match raw_market.get("blob") {
                None => (Some(raw_market.clone()), false),
                Some(blob) => {
                    let sha_hex = blob
                        .get("sha256")
                        .and_then(Value::as_str)
                        .ok_or_else(|| format!("invalid market blob digest at {cut}"))?;
                    let sha256 = parse_digest(sha_hex)?;
                    let expected_bytes = blob
                        .get("bytes")
                        .and_then(Value::as_u64)
                        .filter(|n| *n > 0)
                        .ok_or_else(|| format!("invalid market blob length at {cut}"))?;
                    let mut blob_reader = reader
                        .blob_store()
                        .reader(sha256, expected_bytes)
                        .map_err(|e| format!("open market evidence blob at {cut}: {e}"))?;
                    let mut payload_bytes = Vec::new();
                    std::io::Read::read_to_end(&mut blob_reader, &mut payload_bytes)
                        .map_err(|e| format!("read market evidence blob at {cut}: {e}"))?;
                    blob_reader
                        .finish()
                        .map_err(|e| format!("verify market evidence blob at {cut}: {e}"))?;
                    let loaded: Value = serde_json::from_slice(&payload_bytes)
                        .map_err(|e| format!("decode market evidence blob at {cut}: {e}"))?;
                    if loaded.get("run") != raw_market.get("run")
                        || loaded.get("monotonic_ns") != raw_market.get("monotonic_ns")
                        || loaded.get("wall_ns") != raw_market.get("wall_ns")
                    {
                        return Err(format!("market evidence blob header mismatch at {cut}"));
                    }
                    (Some(loaded), true)
                }
            },
        };
        cited.insert(
            key,
            Cited {
                at,
                market,
                market_blob,
                gaps: stated,
                semantic_next,
                semantic_origin,
                semantic_evict_ended,
                semantic_publication,
                counts: counts.to_owned(),
                replay_after,
            },
        );
    }
    let mut split = None;
    for (&(cut, _), citation) in &cited {
        if let Some(market) = &citation.market {
            if citation.at != cut {
                return Err(format!("independent market read without its ledger cut {cut}"));
            }
            let run = market["run"].as_u64().ok_or("missing market run")?;
            if split.is_none() {
                let reads = cited.iter().filter_map(|(&(cut, _), citation)| {
                    citation.market.as_ref().map(|read| (cut, read))
                });
                split = Some(reaction::replay::Split::open(tape, run, reads)?);
            }
        }
    }
    if split.is_some() && cited.values().any(|c| c.market.is_none()) {
        return Err("decision stream changed its publisher".into());
    }
    if split.is_none() && paired == Some(true) {
        let run = first_run.ok_or("decision without a recorded run")?;
        split = Some(reaction::replay::Split::open(tape, run, std::iter::empty())?);
    }
    Ok(Recorded { activations, recorded, cited, gaps, cited_seed: cited_seed.flatten(), split })
}

fn replay(mut fields: BTreeMap<String, String>) -> Result<(), String> {
    let tape = path(&mut fields, "--tape")?;
    let state_path = fields.remove("--state").map(PathBuf::from);
    if !fields.is_empty() {
        return Err(format!("unknown arguments {:?}\n{USAGE}", fields.keys()));
    }
    let Recorded { activations, recorded, cited, gaps, cited_seed, mut split, .. } = decision_history(&tape, None)?;
    let mut zstar_replay = zstar::Replay::open(&tape)?;
    let mut last_use = BTreeMap::new();
    for (&key, citation) in &cited {
        last_use.insert(citation.at, key);
    }
    // Each `((origin_cut, evict_ended), pub_cut)` a recorded valuation priced from: replay boots
    // any nonzero semantic origin from the exact catalog-plane `View` at `origin_cut`, pins each
    // publication at `pub_cut`, and withholds what the changes after it can move. Each is let go
    // after the last valuation that priced from it. Decisions priced from a blank publication
    // (`None`) pin nothing and price from the blank mirror directly.
    let mut pins: BTreeMap<u64, BTreeSet<semantics::ReaderKey>> = BTreeMap::new();
    let mut all_pin_cuts: BTreeSet<u64> = BTreeSet::new();
    let mut origin_last_pin: BTreeMap<semantics::ReaderKey, u64> = BTreeMap::new();
    let mut needed: BTreeMap<u64, BTreeSet<Option<(semantics::ReaderKey, u64)>>> = BTreeMap::new();
    let mut pin_use: BTreeMap<(semantics::ReaderKey, u64), u64> = BTreeMap::new();
    for citation in cited.values() {
        let reader_key = (citation.semantic_origin, citation.semantic_evict_ended);
        let key = citation.semantic_publication.map(|pub_cut| (reader_key, pub_cut));
        needed.entry(citation.at).or_default().insert(key);
        if let Some((rk, pin)) = key {
            pins.entry(pin).or_default().insert(rk);
            all_pin_cuts.insert(pin);
            let last_origin = origin_last_pin.entry(rk).or_default();
            *last_origin = (*last_origin).max(pin);
            let last = pin_use.entry((rk, pin)).or_default();
            *last = (*last).max(citation.at);
        }
    }
    let mut boot_origins: BTreeMap<u64, BTreeSet<bool>> = BTreeMap::new();
    for &(origin, evict_ended) in origin_last_pin.keys() {
        if origin > 0 {
            boot_origins.entry(origin).or_default().insert(evict_ended);
        }
    }
    let mut read: BTreeMap<(u64, Option<(semantics::ReaderKey, u64)>), Evidence> = BTreeMap::new();
    let mut reader = TapeReader::open(&tape).map_err(|e| format!("open tape: {e}"))?;
    let mut fold = Intake::with_blob_store(reader.blob_store());
    let mut catalog_pub = (split.is_none() && !boot_origins.is_empty()).then(|| {
        intake::bus::Publisher::new(
            intake::Fold::exact_with_blob_store(reader.blob_store()).for_plane(intake::Plane::Catalog),
        )
    });
    let mut compiler = Compiler::default().with_bodies(Some(desk::tape_bodies(reader.blob_store())));
    let mut ledger = Ledger::default();
    let mut kinds: BTreeMap<String, u64> = BTreeMap::new();
    let documents = desk::catalog::Documents::at(&tape)?;
    let bodies = desk::tape_bodies(reader.blob_store());
    let cut0_modes: Vec<bool> = origin_last_pin
        .keys()
        .filter_map(|&(origin, evict)| (origin == 0).then_some(evict))
        .collect();
    let mut tally = Tally::new(Meaning::reconstruct_replay(&documents, bodies.clone(), &cut0_modes)?)?;
    // No change before the first publication a recorded valuation priced from is read.
    tally.floor = match all_pin_cuts.first() {
        Some(&first) => first,
        None => u64::MAX,
    };
    if let Some(expected_seed) = &cited_seed {
        let seed_file = state_path
            .as_ref()
            .ok_or("recorded decision cites an empirical seed; supply --state FILE")?;
        let seed = load_cited_seed(seed_file, expected_seed)?;
        apply_seed_evidence(&mut tally, &seed)?;
    }
    let mut checked = 0u64;
    let mut pending = recorded.iter().peekable();
    // Relink canonical published bytes. A recorded digest is a claim, not an input.
    let mut publisher = intake::bus::Publisher::new(Intake::new()).publication();
    let mut linked = [0; 32];
    // Discovery already read the complete tape. The second fold is only
    // for evidence cited by decisions. Split advances its independent
    // socket reader through all witnessed frames before each comparison.
    while pending.peek().is_some() {
        let env = reader.read_next().map_err(|e| format!("read tape: {e}"))?
            .ok_or("a recorded decision's cut lies past the tape")?;
        let seq = env.seq.0;
        // A ring gap changes transport, not the economic history. Both paths consume
        // every receipt. Publish the transport witness at its completed cut.
        if let Some(&gap) = gaps.iter().find(|(_, to)| *to == seq) {
            tally.gaps.push(gap);
        }
        loop {
            let next = pending.peek().filter(|(key, _)| key.0 == seq);
            let citation = next.and_then(|(key, _)| cited.get(*key));
            if let Some(replay) = split.as_mut() {
                replay.drain_at(seq, &mut tally)?;
                if let Some(market) = citation.and_then(|c| c.market.as_ref()) {
                    replay.advance(market, &mut tally)?;
                }
            }
            let folded = match &split {
                Some(replay) => replay.folded(),
                None => fold.folded(),
            };
            if let Some(modes) = boot_origins.remove(&seq) {
                let catalog_view = match (&split, &catalog_pub) {
                    (Some(replay), _) => replay.catalog_view(),
                    (None, Some(catalog)) => catalog.view(),
                    (None, None) => return Err("missing catalog view for nonzero semantic origin".into()),
                };
                for evict_ended in modes {
                    tally.meaning.boot_origin(seq, evict_ended, catalog_view, &documents, bodies.clone())?;
                }
            }
            if tally.cut == seq {
                if let Some(readers) = pins.remove(&seq) {
                    for rk in readers {
                        tally.meaning.pin(rk, seq, &tally.changes)?;
                    }
                    tally.meaning.retire_origins(seq, &origin_last_pin);
                }
            }
            if last_use.get(&seq).is_some_and(|key| key.0 > seq || next.is_some()) {
                for &pin in needed.get(&seq).into_iter().flatten() {
                    if let std::collections::btree_map::Entry::Vacant(slot) = read.entry((seq, pin)) {
                        tally.meaning.select(pin)?;
                        slot.insert(tally.evidence()?);
                    }
                }
                // Changes before the oldest publication still to be read from are read by none.
                if let Some(oldest) = tally.meaning.release(seq, &pin_use) {
                    tally.changes.retain(|(cut, _)| *cut > oldest);
                    tally.floor = tally.floor.max(oldest);
                } else {
                    tally.changes.clear();
                    tally.floor = match all_pin_cuts.range(seq + 1..).next() {
                        Some(&upcoming) => tally.floor.max(upcoming),
                        None => u64::MAX,
                    };
                }
            }
            let Some((key, bytes)) = next else { break };
            let cut = &key.0;
            let recorded: Value =
                serde_json::from_slice(bytes).map_err(|e| format!("decision at {cut}: {e}"))?;
            let chain = chain_of(&recorded)?;
            if chain != linked {
                return Err(format!("recorded decision chain mismatch at cut {cut}"));
            }
            let Cited {
                at,
                market,
                market_blob,
                gaps: stated,
                semantic_next,
                semantic_origin,
                semantic_evict_ended,
                semantic_publication,
                counts,
                replay_after,
            } = citation.ok_or("a decision without its evidence")?;
            let read_key = semantic_publication.map(|pub_cut| ((*semantic_origin, *semantic_evict_ended), pub_cut));
            let evidence = read.get(&(*at, read_key)).ok_or_else(|| {
                format!("the evidence the decision at {cut} cites was never read")
            })?;
            if evidence.gaps != *stated
                || evidence.semantic_next != *semantic_next
                || evidence.semantic_origin != *semantic_origin
                || evidence.semantic_evict_ended != *semantic_evict_ended
                || evidence.semantic_publication != *semantic_publication
                || hex(&evidence.digest) != *counts
            {
                return Err(format!(
                    "the evidence the decision at {cut} cites is not the tape's count"
                ));
            }
            let mut priced_evidence = evidence.as_ref();
            priced_evidence.zstar_reads = zstar_replay.restore(&recorded, *cut)?;
            priced_evidence.cursor = Some(serde_json::from_value(recorded["issuance"]["cursor"].clone())
                .map_err(|e| format!("invalid issuance cursor: {e}"))?);
            priced_evidence.replay_refined = recorded["evidence"].get("refined_active") == Some(&Value::Bool(true));
            priced_evidence.selection_limit = recorded["evidence"].get("selection_limit")
                .map(|n| serde_json::from_value(n.clone())).transpose().map_err(|e| e.to_string())?;
            if let Some(repriced) = recorded["evidence"].get("repriced_branches") {
                priced_evidence.repriced_branches =
                    serde_json::from_value(repriced.clone()).map_err(|e| e.to_string())?;
            }
            if let Some(interrupted) = recorded["evidence"].get("interrupted_branches") {
                priced_evidence.interrupted_branches =
                    serde_json::from_value(interrupted.clone()).map_err(|e| e.to_string())?;
                if priced_evidence.interrupted_branches.iter().any(|index| {
                    priced_evidence.repriced_branches.contains_key(index)
                }) {
                    return Err("conflicting contingent interruption evidence".into());
                }
            }
            priced_evidence.market = market.clone().map(serde_json::from_value)
                .transpose().map_err(|e| format!("market evidence at {cut}: {e}"))?;
            priced_evidence.market_blobs = if *market_blob {
                MarketEvidenceMode::HashOnly
            } else {
                MarketEvidenceMode::Inline
            };
            let mut made = decide_at(
                folded,
                &mut compiler,
                priced_evidence,
                &mut kinds,
                chain,
                &ledger,
                0,
                None,
                *replay_after,
            )?
            .ok_or_else(|| format!("a decision was recorded at cut {cut} with no funded pool"))?;
            if let Some(cells) = recorded.get("market_cells") {
                conditional::replay(&mut made, &folded.market, cells)?;
            }
            if let Some(replay) = split.as_mut() {
                replay.restore_emp_market();
            }
            if made.record != recorded {
                let differing: Vec<String> = match (made.record.as_object(), recorded.as_object()) {
                    (Some(replayed), Some(original)) => replayed
                        .keys()
                        .chain(original.keys())
                        .filter(|key| replayed.get(*key) != original.get(*key))
                        .map(|key| match (replayed.get(key), original.get(key)) {
                            (Some(Value::Object(a)), Some(Value::Object(b))) => {
                                let inner: Vec<&String> = a.keys().chain(b.keys())
                                    .filter(|inner| a.get(*inner) != b.get(*inner)).collect();
                                format!("{key} {inner:?}")
                            }
                            (Some(_) | None, Some(_) | None) => key.clone(),
                        })
                        .collect(),
                    (Some(_) | None, Some(_) | None) => vec!["the whole record".to_owned()],
                };
                return Err(format!(
                    "the decision recorded at cut {cut} differs from its replay in {differing:?}"
                ));
            }
            activations.verify(*cut, key.1, &made.requests)?;
            ledger.note(&made.equity, &made.at_ns);
            if last_use.get(at) == Some(*key) {
                read.retain(|(cut, _), _| cut != at);
            }
            checked += 1;
            pending.next();
        }
        if pending.peek().is_none() {
            break;
        }
        if let Some(replay) = split.as_mut() {
            linked = replay.take(&env, &mut tally)?;
            continue;
        }
        let step = fold.take(&env);
        let receipt = intake::bus::Receipt::of(&env.record);
        tally.step(&receipt, fold.folded(), &step)?;
        if let Some(catalog) = catalog_pub.as_mut() {
            if let Some(cstep) = catalog.take(&env).map_err(|e| format!("replay catalog: {e}"))? {
                tally.meaning.apply_transition(
                    catalog.view(),
                    cstep.step.transition.events(),
                    Some(false),
                )?;
            }
        }
        linked = publisher
            .publish(receipt, step)
            .map_err(|e| format!("replay chain: {e}"))?
            .chain;
    }
    println!("{}", json!({"replayed": checked}));
    Ok(())
}

pub(crate) fn parse_digest(text: &str) -> Result<[u8; 32], String> {
    if text.len() != 64 || !text.is_ascii() {
        return Err("a digest is 32 bytes".into());
    }
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = u8::from_str_radix(&text[2 * i..2 * i + 2], 16).map_err(|e| e.to_string())?;
    }
    Ok(out)
}

fn chain_of(record: &Value) -> Result<[u8; 32], String> {
    let text = record
        .get("chain")
        .and_then(Value::as_str)
        .ok_or("a decision record without its chain")?;
    parse_digest(text).map_err(|_| "a chain is 32 bytes".into())
}

fn main() -> ExitCode {
    // Every panic, on any thread, is reported with its thread, time and
    // backtrace before anything else happens to the process.
    std::panic::set_hook(Box::new(|info| {
        let current = std::thread::current();
        let thread = match current.name() {
            Some(name) => name.to_owned(),
            None => format!("{:?}", current.id()),
        };
        let backtrace = std::backtrace::Backtrace::force_capture();
        eprintln!("decide: panic in thread {thread} at wall {} ns: {info}\n{backtrace}", tape::clock::now().wall_ns);
    }));
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = match args.split_first() {
        Some((mode, rest)) => match options(rest) {
            Ok(fields) => match mode.as_str() {
                "live" => live(fields),
                "wait" => desk::startup::wait(fields, &[
                    intake::Plane::Catalog, intake::Plane::Custody, intake::Plane::Market,
                ]),
                "shadow" => shadow(fields),
                "learn" => learn(fields),
                "replay" => replay(fields),
                other => Err(format!("{other:?} is not a mode\n{USAGE}")),
            },
            Err(reason) => Err(reason),
        },
        None => Err(USAGE.to_owned()),
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(reason) => {
            eprintln!("decide: exit at wall {} ns: {reason}", tape::clock::now().wall_ns);
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use intake::bus::{join::Publishers, Publisher};
    use tape::{
        clock,
        record::{Direction, Record},
        store::{TapeConfig, TapeWriter},
    };
    use view::OrderIntent;

    fn scratch(label: &str) -> PathBuf {
        PathBuf::from("/tmp").join(format!(
            "sa-decide-test-{label}-{}-{}",
            std::process::id(),
            clock::now().monotonic_ns % 1_000_000
        ))
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum CatalogMode {
        Off,
        Live,
        CheckpointBoot,
        CheckpointBootEvictEnded,
        CheckpointBootEvictEndedTamperedFalse,
        CheckpointBootTamperedOrigin,
        CheckpointBootZeroOrigin,
        CheckpointBootPastPubOrigin,
        SilentBlank,
        SilentBlankMissingKey,
        SilentBlankWithOrigin,
        SilentBlankWithEvictEnded,
    }

    fn write_recorded_tape_and_decision(
        dir: &Path,
        gap_mode: Option<bool>,
        tamper_digest: bool,
        catalog_mode: CatalogMode,
    ) -> Result<u64, String> {
        write_recorded_tape_and_decisions(dir, gap_mode, tamper_digest, catalog_mode, &[])
    }

    /// The tape's regular files and directories. A socket bound in it belongs to the process that
    /// bound it and is no part of what replay reads.
    fn copy_tape_dir(from: &Path, to: &Path) -> Result<(), String> {
        std::fs::create_dir_all(to).map_err(|e| format!("create {}: {e}", to.display()))?;
        for entry in std::fs::read_dir(from).map_err(|e| format!("read {}: {e}", from.display()))? {
            let entry = entry.map_err(|e| e.to_string())?;
            let kind = entry.file_type().map_err(|e| e.to_string())?;
            let target = to.join(entry.file_name());
            if kind.is_dir() {
                copy_tape_dir(&entry.path(), &target)?;
            } else if kind.is_file() {
                std::fs::copy(entry.path(), &target)
                    .map_err(|e| format!("copy {}: {e}", entry.path().display()))?;
            }
        }
        Ok(())
    }

    /// Write the recorded tape and its decision under `catalog_mode`, and beside it each
    /// `variants` tape: the same tape with the decision as that adversarial mode alters it.
    fn write_recorded_tape_and_decisions(
        dir: &Path,
        gap_mode: Option<bool>,
        tamper_digest: bool,
        catalog_mode: CatalogMode,
        variants: &[(&Path, CatalogMode)],
    ) -> Result<u64, String> {
        let use_catalog = catalog_mode != CatalogMode::Off;
        let _ = std::fs::remove_dir_all(dir);
        let ring = dir.with_extension("ring");
        let _ = std::fs::remove_file(&ring);
        let writer = TapeWriter::open(dir, TapeConfig::unbounded())
            .map_err(|e| format!("open tape writer: {e}"))?;
        let blobs = writer.blob_store();
        let mut publisher = Publishers::new(blobs.clone());
        publisher
            .ring(&ring, 128 << 20, 1, 0)
            .map_err(|e| format!("ring: {e}"))?;
        let mut append_and_publish = |record: Record| -> Result<u64, String> {
            let env = writer.append(record).map_err(|e| format!("append: {e}"))?;
            let seq = env.seq.0;
            publisher.take(&env).map_err(|e| format!("publish: {e}"))?;
            Ok(seq)
        };

        // 0: run start
        append_and_publish(Record::Began {
            run_id: 1,
            monotonic_clock: "test".into(),
            binary_sha256: [0u8; 32],
        })?;
        // Full checked-in source bundle (declarations + governing documents), exactly as capture
        // records them at startup.
        let sources_dir =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
        let bundle = intake::provenance::load_source_bundle(&sources_dir)
            .map_err(|e| format!("load source bundle: {e}"))?;
        for frame in bundle.frames {
            append_and_publish(Record::Frame {
                stream_id: 0,
                origin: frame.origin,
                channel: frame.channel,
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: frame.payload,
            })?;
        }
        // A recorded Kalshi incentive program list: declarations a reader that crosses this
        // recording would not take. Listings stay out: this recording's live System One is a
        // subscription no producer feeds, which a declared listing would set apart from its replay.
        let programs: Value = serde_json::from_str(include_str!(
            "../../../../rows/evidence/fixtures/kalshi/incentive_programs.json"
        )).map_err(|e| e.to_string())?;
        append_and_publish(Record::Frame {
            stream_id: 0,
            origin: "kalshi".into(),
            channel: "rest/incentives".into(),
            account: String::new(),
            direction: Direction::In,
            kind: 200,
            payload: serde_json::to_vec(&programs["payload"]).map_err(|e| e.to_string())?,
        })?;
        // Custody word + keeper designation + TLS-verified production session environment.
        append_and_publish(Record::Word {
            said: "test".into(),
            at: "2026-12-14T17:00:00Z".into(),
            given_in: "test".into(),
            acting: vec!["polymarket-us".into()],
            withdrawn_bound: None,
        })?;
        append_and_publish(Record::Frame {
            stream_id: 1,
            origin: "capture".into(),
            channel: "keeper/designation".into(),
            account: "pmus-test".into(),
            direction: Direction::In,
            kind: 1,
            payload: b"polymarket-us".to_vec(),
        })?;
        append_and_publish(Record::Frame {
            stream_id: 1,
            origin: "capture".into(),
            channel: "session/environment".into(),
            account: "pmus-test".into(),
            direction: Direction::In,
            kind: 1,
            payload: br#"{"schema":1,"origin":"polymarket-us","account":"pmus-test","host":"api.polymarket.us","tls_verified":true,"authenticated":true,"channel":"rest/balances"}"#.to_vec(),
        })?;
        // NTPv4 clock reading establishing bounded clock truth (`clock_bound_ns` for CashLaw).
        let mut ntp = vec![0u8; 64];
        ntp[0] = (4 << 3) | 4;
        ntp[1] = 2;
        let now_unix = u32::try_from(clock::now().wall_ns / 1_000_000_000).expect("unix secs");
        ntp[40..44].copy_from_slice(&now_unix.wrapping_add(2_208_988_800).to_be_bytes());
        ntp[48..56].copy_from_slice(&0i64.to_le_bytes());
        ntp[56..64].copy_from_slice(&500_000u64.to_le_bytes());
        append_and_publish(Record::Frame {
            stream_id: 3,
            origin: "cloudflare_ntp".into(),
            channel: "ntp/v4".into(),
            account: String::new(),
            direction: Direction::In,
            kind: 4,
            payload: ntp,
        })?;
        // PMUS opening balance, complete empty inventory walk, and complete empty history walk ->
        // Funded::Admits (same protocol verified in intake/tests/history_coverage.rs).
        append_and_publish(Record::Frame {
            stream_id: 1,
            origin: "polymarket-us".into(),
            channel: "rest/balances".into(),
            account: "pmus-test".into(),
            direction: Direction::In,
            kind: 200,
            payload: br#"{"balances":[{"currency":"USD","currentBalance":"155.45","buyingPower":"155.45","marginRequirement":"0"}]}"#.to_vec(),
        })?;
        append_and_publish(Record::Frame {
            stream_id: 1,
            origin: "capture".into(),
            channel: "history/request".into(),
            account: "pmus-test".into(),
            direction: Direction::Out,
            kind: 200,
            payload: br#"{"schema":1,"origin":"polymarket-us","channel":"rest/positions","base_path":"/v1/portfolio/positions","target":"/v1/portfolio/positions?limit=100","cursor":null,"cursor_param":"cursor","limit":100,"walk_id":"test-inv-1","page":1}"#.to_vec(),
        })?;
        append_and_publish(Record::Frame {
            stream_id: 1,
            origin: "polymarket-us".into(),
            channel: "rest/positions".into(),
            account: "pmus-test".into(),
            direction: Direction::In,
            kind: 200,
            payload: br#"{"positions":{},"nextCursor":"","eof":true}"#.to_vec(),
        })?;
        append_and_publish(Record::Frame {
            stream_id: 1,
            origin: "capture".into(),
            channel: "history/request".into(),
            account: "pmus-test".into(),
            direction: Direction::Out,
            kind: 200,
            payload: br#"{"schema":1,"origin":"polymarket-us","channel":"rest/activities","base_path":"/v1/portfolio/activities","target":"/v1/portfolio/activities?limit=100","cursor":null,"cursor_param":"cursor","limit":100,"walk_id":"test-act-1","page":1}"#.to_vec(),
        })?;
        append_and_publish(Record::Frame {
            stream_id: 1,
            origin: "polymarket-us".into(),
            channel: "rest/activities".into(),
            account: "pmus-test".into(),
            direction: Direction::In,
            kind: 200,
            payload: br#"{"activities":[],"nextCursor":"","eof":true}"#.to_vec(),
        })?;
        // Real recorded Polymarket US incentives fixture (contains day_of, early, live,
        // recurring daily_event pools started months ago, and explicit-end periods).
        let fixture_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../rows/evidence/fixtures/polymarket-us/incentives.json");
        let fixture: Value = serde_json::from_slice(
            &std::fs::read(&fixture_path).map_err(|e| format!("read pmus fixture: {e}"))?,
        )
        .map_err(|e| format!("parse pmus fixture: {e}"))?;
        let inc_payload = serde_json::to_vec(&fixture["payload"])
            .map_err(|e| format!("encode pmus fixture payload: {e}"))?;
        let inc_seq = append_and_publish(Record::Frame {
            stream_id: 2,
            origin: "polymarket-us".into(),
            channel: "rest/incentives".into(),
            account: String::new(),
            direction: Direction::In,
            kind: 200,
            payload: inc_payload,
        })?;
        writer.flush().map_err(|e| format!("flush: {e}"))?;

        let gap_before =
            gap_mode.map(|include_inc| if include_inc { inc_seq + 1 } else { inc_seq });

        // Build live view + tally (either straight from 0, or resuming past a gap skipping declarations).
        let mut follower = Follower::attach(&ring, Replica::new(blobs.clone()))
            .map_err(|e| format!("attach: {e}"))?;
        let mut chain = [0u8; 32];
        while let Followed::Step(applied) = follower.poll().map_err(|s| format!("poll: {s:?}"))? {
            assert!(
                applied.outcome.decode_error.is_none(),
                "fixture step {} decode error: {:?}",
                applied.outcome.cut,
                applied.outcome.decode_error
            );
            chain = applied.chain;
        }
        // The seed evidence and its restarts do not depend on how the catalog answers, so they are
        // checked once, on the straight subscribed tape, and not again under every catalog mode.
        if catalog_mode == CatalogMode::Live && gap_before.is_none() {
            let rebuild = |seed: Option<SeedEvidence>, full_observations| -> Result<SeedEvidence, String> {
                let mut restored = Tally::for_tape(dir, desk::tape_bodies(blobs.clone()))?;
                restored.checkpoint = seed.map(|seed| Checkpoint {
                    path: dir.join("state.json"),
                    seed,
                    full_observations,
                });
                let mut replay_chain = [0; 32];
                advance_replica_forward(
                    dir,
                    Replica::new(blobs.clone()),
                    inc_seq + 1,
                    &mut restored,
                    &mut replay_chain,
                    |_, _| Ok(()),
                )?;
                assert!(restored.checkpoint.is_none());
                Ok(snapshot_seed_evidence(&restored, replay_chain))
            };
            let first = rebuild(None, true)?;
            let restarted = rebuild(Some(first.clone()), true)?;
            assert_eq!(first.digest, restarted.digest);
            // An independently observed window is absent from the exact
            // steps. A full publisher must still reproduce every count.
            let mut observed = first.clone();
            observed.rewards.push((
                desk::outcome::reward::Kind {
                    origin: "kalshi".into(), buy: true, octave: 6,
                    tail_price: true, spread_tier: Some(0),
                },
                desk::outcome::reward::Count {
                    first: u64::try_from(observed.rewards.len()).unwrap(),
                    windows: 1, filled: 1, retained: 0,
                },
            ));
            observed.rewards.sort_by(|a, b| a.0.cmp(&b.0));
            let sign = |s: &mut SeedEvidence| {
                s.digest = hex(&seed_digest(&s.source, &s.fills, &s.rewards, &s.sleeves));
            };
            sign(&mut observed);
            assert!(rebuild(Some(observed.clone()), true).is_err());
            assert_eq!(observed.digest, rebuild(Some(observed.clone()), false)?.digest);
            let mut forged = observed.clone();
            forged.sleeves.lip_risk_by_origin.insert(("venue".into(), "acct".into()), (1.0, 0.0));
            sign(&mut forged);
            assert!(matches!(rebuild(Some(forged), false),
                Err(e) if e == "sleeve attribution differs from the custody prefix"));
            let mut forged = observed.clone();
            forged.source.through_ns += 1;
            sign(&mut forged);
            assert!(rebuild(Some(forged), false).is_err());
            let mut forged = observed.clone();
            forged.source.chain[0] ^= 1;
            sign(&mut forged);
            assert!(rebuild(Some(forged), false).is_err());
            observed.rewards[0].1.windows += 1;
            assert!(rebuild(Some(observed), false).is_err());
            // Exercise a cold restart across a pruned prefix, a gap and
            // a writer still one receipt behind the ring. The empirical
            // checkpoint is independent of the ops retention window.
            let catalog_dir = intake::ops::plane_dir(dir, &intake::ops::identity(), intake::Plane::Catalog);
            let mut store = intake::ops::Store::open_dir(&catalog_dir, 0)
                .map_err(|e| e.to_string())?;
            let mut raw = TapeReader::open(dir).map_err(|e| e.to_string())?;
            let mut source = Publisher::new(Intake::exact_with_blob_store(blobs.clone()).for_plane(intake::Plane::Catalog));
            let mut append = |record: bool, store: &mut intake::ops::Store| -> Result<(), String> {
                let env = raw.read_next().map_err(|e| e.to_string())?.ok_or("missing test row")?;
                let Some(row) = source.take(&env).map_err(|e| e.to_string())? else { return Ok(()) };
                if record {
                    let count = intake::ops::Counted::of(source.fold().count(), &row.step.receipt);
                    store.append(&row, count).map_err(|e| e.to_string())?;
                }
                Ok(())
            };
            for cut in 0..inc_seq {
                if cut == 4 {
                    store.resume_after_gap(cut).map_err(|e| e.to_string())?;
                }
                append(cut > 0 && cut != 3, &mut store)?;
            }
            store.flush().map_err(|e| e.to_string())?;
            assert_eq!(first.digest, rebuild(Some(first.clone()), true)?.digest);
            append(true, &mut store)?;
            store.flush().map_err(|e| e.to_string())?;
            assert_eq!(first.digest, rebuild(None, true)?.digest);
            let mut partial = Tally::for_tape(dir, desk::tape_bodies(blobs.clone()))?;
            let mut held = [0; 32];
            let prefix = advance_replica_forward(
                dir, Replica::new(blobs.clone()), inc_seq, &mut partial, &mut held,
                |_, _| Ok(()),
            )?;
            held[0] ^= 1;
            let mut foreign = prefix.heads();
            foreign.catalog.chain[0] ^= 1;
            let forged = Replica::at(prefix.into_folded(), blobs.clone(), foreign);
            assert!(advance_replica_forward(dir, forged, inc_seq + 1, &mut partial, &mut held, |_, _| Ok(())).is_err());
            let mut wrong = first;
            wrong.source.chain[0] ^= 1;
            assert!(rebuild(Some(wrong), true).is_err());
        }
        let mut tally = if use_catalog {
            Tally::new(Meaning::subscribe(dir)?)?
        } else {
            Tally::for_tape(dir, desk::tape_bodies(blobs.clone()))?
        };
        let replica = if let Some(target) = gap_before {
            let mut repaired_chain = [0; 32];
            let replica = advance_replica_forward(
                dir,
                Replica::new(blobs.clone()),
                target,
                &mut tally,
                &mut repaired_chain,
                |_, _| Ok(()),
            )?;
            if target == inc_seq + 1 {
                assert_eq!(repaired_chain, chain);
            }
            replica
        } else {
            Replica::new(blobs.clone())
        };
        let mut f = Follower::attach(&ring, replica).map_err(|e| format!("attach: {e}"))?;
        if gap_before.is_none() {
            assert_eq!(f.resumes_at(), 0, "straight test ring must not wrap");
        }
        let mut resumed = if let Some(target) = gap_before {
            let frozen = tally.prediction.freeze();
            let mut payload = Vec::new();
            frozen.write_checkpoint(&mut payload)?;
            let restored = prediction::State::read_checkpoint(payload.as_slice())?;
            assert_eq!(restored.next(), target);
            assert!(prediction::State::read_checkpoint(&payload[..payload.len() - 1]).is_err());
            payload[0] ^= 1;
            assert!(prediction::State::read_checkpoint(payload.as_slice()).is_err());
            Some(restored)
        } else {
            None
        };
        while let Followed::Step(applied) = f.poll().map_err(|s| format!("poll: {s:?}"))? {
            if let Some(restored) = &mut resumed {
                restored.cover(tally.cut, applied.outcome.cut)?;
                restored.apply(&applied.receipt, f.folded(), &applied.outcome)?;
                assert!(restored.apply(&applied.receipt, f.folded(), &applied.outcome).is_err());
            }
            tally.step_published(&applied, f.folded(), f.heads())?;
        }
        if let Some(restored) = resumed {
            let mut uninterrupted = Vec::new();
            tally.prediction.write_checkpoint(&mut uninterrupted)?;
            let mut after = Vec::new();
            restored.write_checkpoint(&mut after)?;
            assert_eq!(uninterrupted, after);
            tally.prediction = restored;
        }
        let mut silent_catalog = None;
        let mut checkpoint_origin = 0u64;
        match catalog_mode {
            CatalogMode::Off => {}
            CatalogMode::Live => {
                // Holding no catalog reply yet still prices from the blank publication (None).
                let blank_ev = tally.borrow_evidence(None)?;
                assert_eq!(blank_ev.semantic_publication, None);
                assert!(blank_ev.lowered.claims.is_empty());
                semantics::verify_recorded_catalog(dir, &ring, &mut tally)?;
            }
            CatalogMode::CheckpointBoot
            | CatalogMode::CheckpointBootTamperedOrigin
            | CatalogMode::CheckpointBootZeroOrigin
            | CatalogMode::CheckpointBootPastPubOrigin => {
                checkpoint_origin =
                    semantics::verify_checkpoint_boot_catalog(dir, &ring, &mut tally, false)?;
            }
            CatalogMode::CheckpointBootEvictEnded
            | CatalogMode::CheckpointBootEvictEndedTamperedFalse => {
                checkpoint_origin =
                    semantics::verify_checkpoint_boot_catalog(dir, &ring, &mut tally, true)?;
            }
            CatalogMode::SilentBlank
            | CatalogMode::SilentBlankMissingKey
            | CatalogMode::SilentBlankWithOrigin
            | CatalogMode::SilentBlankWithEvictEnded => {
                // Bind a real catalog socket that completes the Forms handshake, reads requests,
                // and NEVER sends a CatalogReply. Pricing MUST proceed immediately (both initially
                // and after raising `tally.floor` as `jump::land` does) from the blank publication
                // (`semantic_publication: None`), never deadlocking on catalog catch-up.
                use std::os::unix::net::UnixListener;
                use std::sync::{
                    atomic::{AtomicBool, Ordering},
                    Arc,
                };
                let listener = UnixListener::bind(dir.join("catalog")).map_err(|e| e.to_string())?;
                listener.set_nonblocking(true).map_err(|e| e.to_string())?;
                let stop = Arc::new(AtomicBool::new(false));
                let stop_flag = Arc::clone(&stop);
                let handle = std::thread::spawn(move || {
                    let mut held_streams = Vec::new();
                    while !stop_flag.load(Ordering::Relaxed) {
                        match listener.accept() {
                            Ok((mut stream, _)) => {
                                let mut form_bytes = Vec::new();
                                view::custody::catalog_forms().encode(&mut form_bytes);
                                let _ = desk::catalog::write_frame(&mut stream, &form_bytes);
                                let _ = stream.set_read_timeout(Some(Duration::from_millis(50)));
                                let _ = desk::catalog::read_frame(&mut stream);
                                held_streams.push(stream);
                            }
                            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                                std::thread::sleep(Duration::from_millis(5));
                            }
                            Err(_) => break,
                        }
                    }
                    drop(held_streams);
                });
                assert!(tally.semantics_ready(f.covered())?.is_ready());
                let ev_before = tally.borrow_evidence(None)?;
                assert_eq!(ev_before.semantic_publication, None);
                assert!(ev_before.lowered.claims.is_empty());
                let rev_before = ev_before.semantic_delta.revision;
                // Simulate a jump raising `tally.floor = tally.cut`: blank pricing stays live.
                tally.floor = tally.cut;
                assert!(tally.semantics_ready(f.covered())?.is_ready());
                let ev_after = tally.borrow_evidence(None)?;
                assert_eq!(ev_after.semantic_publication, None);
                assert_eq!(ev_after.semantic_delta.revision, rev_before);
                silent_catalog = Some((stop, handle));
            }
        }

        // Advance the market socket beyond the funded custody cut, as live does.
        let mut next_read = None;
        let split_read = if gap_mode.is_none() && !use_catalog {
            let cells = tape::shm::cells::Cells::create(&ring.with_extension("cells"), 1)
                .map_err(|e| e.to_string())?;
            let mut sockets = intake::book_cells::Replay::new(
                std::sync::Arc::new(cells),
                std::sync::Arc::clone(publisher.catalog.fold().codecs()),
            );
            let fixture: Value = serde_json::from_slice(include_bytes!(
                "../../../../rows/evidence/fixtures/kalshi/orderbook_snapshot_populated.json"
            )).expect("recorded book");
            let mut publish = |direction, payload: Value| {
                let frame = writer.append(Record::Frame {
                    origin: fixture["origin"].as_str().unwrap().into(),
                    channel: "ws/v2".into(),
                    stream_id: 7,
                    account: String::new(),
                    direction,
                    kind: 1,
                    payload: serde_json::to_vec(&payload).unwrap(),
                }).map_err(|e| e.to_string())?;
                sockets.take(&frame)?;
                Ok::<_, String>(frame.seq.0)
            };
            publish(Direction::Out, json!({
                "cmd": "subscribe",
                "params": {"channels": ["orderbook_delta"], "use_yes_price": true}
            }))?;
            // The lower tape receipt is delivered later by a different
            // socket. Drain twice at this same cut, as the live worker can.
            let delayed = writer.append(Record::Frame {
                origin: "coinbase".into(),
                channel: "ws/advanced".into(),
                stream_id: 81,
                account: String::new(),
                direction: Direction::In,
                kind: 1,
                payload: include_bytes!("../../../../rows/evidence/fixtures/coinbase/ws_l2_snapshot_spot.json").to_vec(),
            }).map_err(|e| e.to_string())?;
            let receipt = publish(Direction::In, fixture["payload"].clone())?;
            let mut feed = market::Feed::open(&ring)?;
            // Discard an unrecorded valuation. Its drain must still be
            // cited by the next decision that reaches custody.
            assert!(feed.drain(&mut follower, &mut tally)?);
            let skipped = feed.read_drained(&tally, clock::now())?;
            assert_eq!(skipped.schedule.len(), 1);
            let original_market = tally.prediction.market_cursor();
            let (answer, answers) = std::sync::mpsc::sync_channel(1);
            let cut = follower.view().cut_u64();
            let issue = PricingCut { cut, started: Instant::now(), seed: Arc::new(FrozenSeed::capture(&tally, chain)) };
            let mut pending = Portfolio {
                answers,
                searching: Some(Search { cut, change: Arc::default() }),
                last_decided_cut: 0,
                deadlines: None,
            };
            let (mut after, mut continued, mut resumed_feed) =
                attachment::verify_recorded_attachment(dir, &ring, &follower, &tally, &feed)?;
            let mut wake = ValuationWake::default();
            let custody_cut = follower.covered();
            let now = clock::now();
            wake.pending |= feed.drain(&mut follower, &mut tally)?;
            assert!(!wake.due(now));
            sockets.take(&delayed)?;
            // This write belongs to the next overlay even though it is in
            // the ring by the time the previous read is sealed.
            let prior = feed.read_drained(&tally, now)?;
            assert_eq!(prior.schedule, skipped.schedule);
            assert_eq!(json!(&prior)["monotonic_ns"], now.monotonic_ns);
            assert!(feed.read_drained(&tally, clock::Stamp { monotonic_ns: 0, ..now }).is_err());
            assert_eq!(tally.prediction.market_cursor(), original_market);
            wake.pending |= feed.drain(&mut follower, &mut tally)?;
            assert!(wake.due(now));
            assert_eq!(follower.covered(), custody_cut);
            // The second socket advanced while the valuation was outstanding.
            // Even an interrupted answer carries precisely the issued read.
            assert_ne!(tally.prediction.market_cursor(), original_market);
            let result = ScopeSubmitJob {
                cut: issue.cut,
                result: Err("interrupted".into()),
                snapshot: None,
                seed: Arc::clone(&issue.seed),
                timeout: issue.timeout(),
            };
            answer.send(Answered { decided: Ok(result.result.is_ok()), deadlines: Vec::new() })
                .map_err(|_| "missing search receiver")?;
            pending.ready(&tally, false)?;
            assert!(pending.searching.is_none());
            assert_eq!(pending.last_decided_cut, 0);
            assert!(result.result.is_err());
            let seed = result.seed.finish();
            assert_eq!(seed.source.market, original_market);
            assert_eq!(seed.source.chain, chain);
            let mut forged = seed.clone();
            forged.source.market = tally.prediction.market_cursor();
            assert!(install_measurements(&mut continued, &forged).is_err());
            // Delivery still needs a valuation even after a quiet poll.
            wake.pending |= feed.drain(&mut follower, &mut tally)?;
            assert!(wake.due(now));
            let read = feed.read_drained(&tally, clock::now())?;
            // The restored reader attaches to the live cells. Its first overlay
            // states a discontinuity and reads every cell again, so it cites a
            // different change history from the uninterrupted reader. The books
            // it values are the same ones.
            assert!(resumed_feed.drain(&mut after, &mut continued)?);
            assert!(continued.reset_market);
            let restarted = resumed_feed.verify(&continued, &read, &mut market::ReplaySlots::default());
            let Err(why) = &restarted else { panic!("a restored reader cited the uninterrupted change history") };
            assert_eq!(why.rsplit_once(" at ").map(|(what, _)| what), Some("market event history differs"));
            let (mut uninterrupted, mut restored) = (Vec::new(), Vec::new());
            follower.folded().market.encode(&mut uninterrupted);
            after.folded().market.encode(&mut restored);
            assert!(uninterrupted == restored, "restored books differ from the uninterrupted ones");
            assert_eq!(json!(&read)["last_receipt"], receipt);
            assert_eq!(read.schedule.len(), 2);
            assert_eq!(read.schedule[0].runs, [market::Run(receipt, 7, 1)]);
            assert_eq!(read.schedule[1].runs, [market::Run(delayed.seq.0, 81, 1)]);
            let mut slots = market::ReplaySlots::default();
            assert!(Arc::ptr_eq(&read.schedule[0], &skipped.schedule[0]));
            assert!(read.schedule[0].change_digest.is_some());
            let mut altered = read.clone();
            Arc::make_mut(&mut altered.schedule[0]).change_digest = None;
            assert!(feed.verify(&tally, &altered, &mut slots).is_err());
            altered = read.clone();
            Arc::make_mut(&mut altered.schedule[0]).read_digest.clear();
            assert!(feed.verify(&tally, &altered, &mut slots).is_err());
            altered = read.clone();
            Arc::make_mut(&mut altered.schedule[1]).reads[0].0 = altered.schedule[0].reads[0].0;
            assert!(feed.verify(&tally, &altered, &mut slots).is_err());
            feed.verify(&tally, &read, &mut slots)?;
            let expiry = now.monotonic_ns + 2_000_000_000;
            let lifecycle = now.wall_ns + 5_000_000_000;
            wake = ValuationWake::priced(&[(Some(expiry), None), (Some(expiry + 1), Some(lifecycle))]);
            assert!(!wake.due(now));
            assert!(wake.due(clock::Stamp { monotonic_ns: expiry, ..now }));
            assert!(wake.due(clock::Stamp { wall_ns: lifecycle, ..now }));
            wake = ValuationWake::priced(&[(Some(expiry), Some(lifecycle)), (Some(expiry - 1), None)]);
            assert!(wake.due(clock::Stamp { monotonic_ns: expiry - 1, ..now }));
            wake = ValuationWake::priced(&[(None, None), (None, None), (None, Some(lifecycle))]);
            assert!(wake.due(clock::Stamp { wall_ns: lifecycle, ..now }));
            assert!(!wake.due(clock::Stamp { wall_ns: lifecycle - 1, ..now }));
            assert!(!feed.drain(&mut follower, &mut tally)?);
            let later = feed.read_drained(&tally, clock::now())?;
            assert!(later.schedule.is_empty());
            next_read = Some(later);
            let mut bad = read.clone();
            Arc::make_mut(&mut bad.schedule[1]).runs[0].2 += 1;
            let forged = json!(bad);
            let cut = follower.view().cut_u64();
            assert!(reaction::replay::Split::open(dir, 1, [(cut, &forged)].into_iter()).is_err());
            Some(read)
        } else {
            None
        };
        let mut evidence = tally.evidence()?;
        // Real PMUS fixture has 8 periods across 4 markets: 7 resolve immediately (2 explicit-end,
        // 3 daily_event recurring Eastern-day pools, 1 early, 1 day_of); 1 live waits on market close.
        // The three programs of the recorded Kalshi incentive list resolve beside them.
        assert_eq!(
            evidence.rewards.programs(),
            10,
            "7 of 8 real PMUS fixture programs and the 3 Kalshi ones must resolve (refusals: {:?})",
            evidence.rewards.refusal_counts()
        );
        if tamper_digest {
            evidence.digest[0] ^= 0xff;
        }
        let mut compiler = Compiler::default().with_bodies(Some(desk::tape_bodies(blobs.clone())));
        let mut kinds = BTreeMap::new();
        let ledger = Ledger::default();
        let cut = follower.view().cut_u64();
        let first = TapeReader::open(dir).map_err(|e| e.to_string())?
            .read_next().map_err(|e| e.to_string())?.ok_or("missing initial envelope")?;
        let mut cursor = PolicyCursor::new(intake::execution::PolicyOwner {
            tape: tape::blob::sha256_bytes(&tape::record::encode_envelope(&first).map_err(|e| e.to_string())?),
            epoch: first.seq.0, run: 1,
        });
        let mut live = evidence.as_ref();
        live.cursor = Some(cursor.clone());
        live.market = split_read;
        if let Some(read) = &live.market {
            let custody = follower.view().last_stamp().expect("custody receipt");
            let issued = read.at(custody)?;
            assert!(read.at(view::Stamp {
                monotonic_ns: issued.monotonic_ns + 1,
                ..custody
            }).is_err());
        }
        let made = decide_at(
            follower.folded(),
            &mut compiler,
            live,
            &mut kinds,
            chain,
            &ledger,
            0,
            None,
            None,
        )?
        .ok_or_else(|| {
            let bankroll = BankrollState::from_view(follower.folded(), &mut compiler, numeraire(), &follower.view().current_utc().expect("clock"));
            let diag: Vec<String> = follower
                .view()
                .accounts()
                .values()
                .map(|l| {
                    let f = match follower.view().check_funded(
                        &l.origin,
                        &l.account,
                        &l.asset,
                        &Q::zero(),
                    ) {
                        exact::funding::Funded::Admits { .. } => "Admits",
                        exact::funding::Funded::Short { .. } => "Short",
                        exact::funding::Funded::Invalid { reason } => match reason {
                            exact::funding::FundingInvalid::ConservationRefused => {
                                "ConservationRefused"
                            }
                            exact::funding::FundingInvalid::BalanceMissing => "BalanceMissing",
                            exact::funding::FundingInvalid::ReserveMissing => "ReserveMissing",
                            exact::funding::FundingInvalid::ReserveNegative => "ReserveNegative",
                            exact::funding::FundingInvalid::DebitMissing => "DebitMissing",
                            exact::funding::FundingInvalid::DebitNegative => "DebitNegative",
                        },
                    };
                    let cov = follower
                        .view()
                        .keeper_coverage(&l.origin, &l.account, &l.asset);
                    let open = match follower.view().check_opening_cash(l) {
                        exact::certificate::Verdict::Established { .. } => "Established",
                        exact::certificate::Verdict::Refuted { .. } => "Refuted",
                        exact::certificate::Verdict::Rejected { .. } => "Rejected",
                    };
                    format!(
                        "{}/{}: funded={f} cov={cov:?} open={open} clock={:?}",
                        l.origin,
                        l.account,
                        follower.view().clock_bound_ns()
                    )
                })
                .collect();
            format!(
                "expected funded pool decision (refusals: {:?}, diag: {:?})",
                bankroll.map(|b| b.refusals),
                diag
            )
        })?;
        if gap_mode == Some(false) && !tamper_digest && !use_catalog {
            let mut retained = EconomicState::default();
            let mut folding = Folding::default();
            for (reset, stop) in [(true, None), (false, Some(0)), (false, None), (true, None)] {
                folding.observe(follower.market_mut(), cut, reset, false);
                // A replayed read issues at its custody stamp, as decide_at's does.
                let issued = follower.folded().last_stamp().ok_or("missing provisional clock")?;
                let frozen = folding
                    .freeze(follower.folded(), &mut compiler, issued, &evidence.sleeves)?
                    .expect("funded retained fold");
                let warm = prepare_at(
                    &frozen,
                    &mut compiler,
                    evidence.as_ref(),
                    &mut BTreeMap::new(),
                    chain,
                    &ledger,
                    0,
                    None,
                    stop,
                    &mut retained,
                    None,
                )?
                .expect("funded retained read")()?;
                drop(frozen);
                let cold = decide_at(
                    follower.folded(),
                    &mut Compiler::default().with_bodies(Some(desk::tape_bodies(blobs.clone()))),
                    evidence.as_ref(),
                    &mut BTreeMap::new(),
                    chain,
                    &ledger,
                    0,
                    None,
                    stop,
                )?.expect("funded independent read");
                assert_eq!(warm.record, cold.record);
                let encode = |result: &Made| {
                    let mut bytes = Vec::new();
                    for request in &result.requests {
                        request.encode(&mut bytes);
                    }
                    bytes
                };
                assert_eq!(encode(&warm), encode(&cold));
            }
        }
        // The decision as each catalog mode records it: the base mode's own, and each adversarial
        // mode's alteration of that same record.
        let recorded_payload = |mode: CatalogMode| -> Result<Vec<u8>, String> {
            Ok(match mode {
                CatalogMode::SilentBlank => {
                    assert_eq!(made.record["evidence"]["semantic_publication"], Value::Null);
                    assert!(made.record["evidence"].get("semantic_origin").is_none());
                    serde_json::to_vec(&made.record).map_err(|e| e.to_string())?
                }
                CatalogMode::SilentBlankMissingKey => {
                    assert_eq!(made.record["evidence"]["semantic_publication"], Value::Null);
                    let mut broken = made.record.clone();
                    broken["evidence"]
                        .as_object_mut()
                        .expect("evidence obj")
                        .remove("semantic_publication");
                    serde_json::to_vec(&broken).map_err(|e| e.to_string())?
                }
                CatalogMode::SilentBlankWithOrigin => {
                    assert_eq!(made.record["evidence"]["semantic_publication"], Value::Null);
                    let mut broken = made.record.clone();
                    broken["evidence"]["semantic_origin"] = json!(1u64);
                    serde_json::to_vec(&broken).map_err(|e| e.to_string())?
                }
                CatalogMode::SilentBlankWithEvictEnded => {
                    assert_eq!(made.record["evidence"]["semantic_publication"], Value::Null);
                    let mut broken = made.record.clone();
                    broken["evidence"]["semantic_evict_ended"] = json!(true);
                    serde_json::to_vec(&broken).map_err(|e| e.to_string())?
                }
                CatalogMode::CheckpointBoot => {
                    assert_eq!(made.record["evidence"]["semantic_origin"], json!(checkpoint_origin));
                    assert!(made.record["evidence"].get("semantic_evict_ended").is_none());
                    serde_json::to_vec(&made.record).map_err(|e| e.to_string())?
                }
                CatalogMode::CheckpointBootEvictEnded => {
                    assert_eq!(made.record["evidence"]["semantic_origin"], json!(checkpoint_origin));
                    assert_eq!(made.record["evidence"]["semantic_evict_ended"], json!(true));
                    serde_json::to_vec(&made.record).map_err(|e| e.to_string())?
                }
                CatalogMode::CheckpointBootEvictEndedTamperedFalse => {
                    assert_eq!(made.record["evidence"]["semantic_evict_ended"], json!(true));
                    let mut broken = made.record.clone();
                    broken["evidence"]["semantic_evict_ended"] = json!(false);
                    serde_json::to_vec(&broken).map_err(|e| e.to_string())?
                }
                CatalogMode::CheckpointBootTamperedOrigin => {
                    assert_eq!(made.record["evidence"]["semantic_origin"], json!(checkpoint_origin));
                    // `inc_seq` sits right after a custody-only `rest/activities` receipt, so the
                    // catalog-plane `View` has `cut_u64() < inc_seq`: replay MUST fail closed on mismatch.
                    let mut broken = made.record.clone();
                    broken["evidence"]["semantic_origin"] = json!(inc_seq);
                    serde_json::to_vec(&broken).map_err(|e| e.to_string())?
                }
                CatalogMode::CheckpointBootZeroOrigin => {
                    let mut broken = made.record.clone();
                    broken["evidence"]["semantic_origin"] = json!(0u64);
                    serde_json::to_vec(&broken).map_err(|e| e.to_string())?
                }
                CatalogMode::CheckpointBootPastPubOrigin => {
                    let mut broken = made.record.clone();
                    broken["evidence"]["semantic_origin"] = json!(cut + 1);
                    serde_json::to_vec(&broken).map_err(|e| e.to_string())?
                }
                CatalogMode::Off | CatalogMode::Live => {
                    assert!(made.record["evidence"].get("semantic_origin").is_none());
                    serde_json::to_vec(&made.record).map_err(|e| e.to_string())?
                }
                    })
        };
        // Each adversarial tape is this tape through the receipt before its decision, followed by
        // the decision as its mode alters it: the pipeline that made the decision runs once.
        if !variants.is_empty() {
            writer.flush().map_err(|e| format!("flush before variants: {e}"))?;
            for &(variant_dir, mode) in variants {
                let _ = std::fs::remove_dir_all(variant_dir);
                copy_tape_dir(dir, variant_dir)?;
                let variant = TapeWriter::open(variant_dir, TapeConfig::unbounded())
                    .map_err(|e| format!("open variant tape: {e}"))?;
                variant
                    .append(Record::EconomicDecision {
                        cut: tape::record::Seq(cut),
                        schema: ECONOMIC_INLINE_SCHEMA,
                        payload: recorded_payload(mode)?,
                    })
                    .map_err(|e| format!("append variant decision: {e}"))?;
                variant.flush().map_err(|e| format!("flush variant decision: {e}"))?;
            }
        }
        let payload = recorded_payload(catalog_mode)?;
        let digest = tape::blob::sha256_bytes(&payload);
        let published = writer
            .append(Record::EconomicDecision {
                cut: tape::record::Seq(cut),
                schema: ECONOMIC_INLINE_SCHEMA,
                payload,
            })
            .map_err(|e| format!("append decision: {e}"))?;
        if let Some(market) = next_read {
            let mut following = Ledger::default();
            following.note(&made.equity, &made.at_ns);
            let mut read = evidence.as_ref();
            cursor.commit(published.seq.0, digest, made.record["retain_grant"] == Value::Bool(true))?;
            read.cursor = Some(cursor.clone());
            read.market = Some(market);
            let next = decide_at(follower.folded(), &mut compiler, read, &mut kinds,
                chain, &following, 0, None, Some(0))?.ok_or("missing second generation")?;
            assert_eq!(next.record["retain_grant"], true);
            let payload = serde_json::to_vec(&next.record).map_err(|e| e.to_string())?;
            let digest = tape::blob::sha256_bytes(&payload);
            let second = writer.append(Record::EconomicDecision {
                cut: tape::record::Seq(cut), schema: ECONOMIC_INLINE_SCHEMA, payload,
            }).map_err(|e| e.to_string())?;
            cursor.commit(second.seq.0, digest, true)?;
        }
        writer.flush().map_err(|e| format!("flush decision: {e}"))?;
        if gap_mode.is_none() && !tamper_digest && !use_catalog {
            // The old full image was captured after just the first socket.
            // Restore both issued reads at the same cut, including the one
            // that retained its predecessor, without re-running a solve.
            let state_path = dir.join("compact.json");
            let resumed = Tally::new(Meaning::subscribe(dir)?)?;
            let old = attachment::Attachment::open(dir, resumed.meaning.catalog_epoch()?)?;
            {
                // Custody issued after this root. The restart still attaches,
                // reads current books from the cells and replays nothing.
                let live = Follower::attach(&ring, Replica::new(blobs.clone()))
                    .map_err(|e| e.to_string())?;
                let mut restarted = Tally::new(Meaning::subscribe(dir)?)?;
                restarted.checkpoint = Some(Checkpoint {
                    path: state_path.clone(), full_observations: false,
                    seed: snapshot_seed_evidence(&tally, chain),
                });
                let (feed, _, _) = old.restore(&ring, &live, &mut restarted, cursor.prior.as_ref())?
                    .ok_or("a later issuance must restore without replay")?;
                assert_eq!(feed.source.run(), follower.writer());
                assert!(restarted.checkpoint.is_none() && restarted.reset_market);
                assert!(restarted.cut != 0 && restarted.cut <= cut);
            }
            // Start a raw bridge at a nonzero cursor. Make the funded answer
            // available after replay starts, before it reaches the next step.
            let (tx, answers) = std::sync::mpsc::sync_channel(1);
            let mut portfolio = Portfolio {
                answers,
                searching: Some(Search { cut, change: Arc::default() }),
                last_decided_cut: 0,
                deadlines: None,
            };
            let issue = || PricingCut {
                cut,
                started: Instant::now(),
                seed: Arc::new(FrozenSeed::capture(&tally, chain)),
            };
            let lane = ScopeLane {
                mailbox: Arc::new((
                    Mutex::new(ScopeLaneMailbox { pending: None, stopped: false }),
                    Condvar::new(),
                )),
            };
            let mut answer = Some(ScopeSubmitJob {
                cut,
                result: Ok(Box::new(move |_| Ok(made))),
                snapshot: None,
                seed: issue().seed,
                timeout: issue().timeout(),
            });
            let delayed = ScopeSubmitJob {
                cut,
                result: Err("interrupted".into()),
                snapshot: None,
                seed: issue().seed,
                timeout: issue().timeout(),
            };
            let mut delivered = None;
            let mut prefix = chain;
            advance_replica_forward(
                dir, follower.take_replica(), cut + 1, &mut tally, &mut prefix,
                |state, _| {
                    if let Some(answer) = answer.take() {
                        let accepted = lane.enqueue(answer)?;
                        tx.send(Answered {
                            decided: Ok(accepted),
                            deadlines: Vec::new(),
                        }).map_err(|_| "answer receiver lost")?;
                        // The scope lane already has the exact answer. The
                        // reader has not polled its completion even once.
                        assert!(portfolio.searching.is_some());
                        let job = lane.mailbox.0.lock().unwrap().pending.take().ok_or("missing independent delivery")?;
                        assert_eq!(job.cut, cut);
                        let record = (job.result?)(None)?.record;
                        assert_eq!(record["cut"], cut);
                        let expected = json!({
                            "kind": "economic_decision",
                            "cut": cut,
                            "schema": ECONOMIC_INLINE_SCHEMA,
                            "decision": record,
                            "evidence_seqs": [],
                        });
                        assert_eq!(lane_request(cut, &record)?.0, expected.to_string().as_bytes());
                        let seed = job.seed.finish();
                        assert_eq!(seed.source.chain, chain);
                        assert_eq!(seed.source.cut, cut);
                        assert!(delivered.replace(seed.digest).is_none());
                    }
                    portfolio.ready(state, false)
                },
            )?;
            assert!(delivered.is_some());
            assert_eq!(portfolio.last_decided_cut, cut);
            assert!(portfolio.searching.is_none());
            assert!(tally.cut > cut);
            assert_ne!(chain, prefix);
            portfolio.searching = Some(Search { cut, change: Arc::default() });
            let accepted = lane.enqueue(delayed)?;
            tx.send(Answered { decided: Ok(accepted), deadlines: Vec::new() }).map_err(|_| "answer receiver lost")?;
            portfolio.ready(&tally, true)?;
            let delayed = lane.mailbox.0.lock().unwrap().pending.take().ok_or("missing delayed answer")?;
            assert!(delayed.result.is_err());
            let seed = delayed.seed.finish();
            assert_eq!(seed.source.cut, cut);
            assert_eq!(seed.source.chain, chain);
            assert_eq!(Some(seed.digest), delivered);
        }
        if let Some((stop, handle)) = silent_catalog {
            stop.store(true, std::sync::atomic::Ordering::Relaxed);
            let _ = handle.join();
        }
        let _ = std::fs::remove_file(ring.with_extension("cells"));
        let _ = std::fs::remove_file(&ring);
        Ok(cut)
    }

    fn replay_tape(dir: &Path) -> Result<(), String> {
        let mut args = BTreeMap::new();
        args.insert("--tape".into(), dir.display().to_string());
        replay(args)
    }

    #[test]
    fn live_tally_evidence_and_gap_rebuilds_replay_byte_identical_and_reject_tampering() {
        let d_straight = scratch("straight");
        write_recorded_tape_and_decision(&d_straight, None, false, CatalogMode::Off).expect("write straight");
        replay_tape(&d_straight).expect("straight replay must pass");
        let _ = std::fs::remove_dir_all(&d_straight);

        // Mid-tape gap through the declarations: the same ordered receipt fold recovers
        // RestingReward rules and step reads the PMUS fixture, matching the exact decision & digest.
        let d_gap = scratch("gap");
        write_recorded_tape_and_decision(&d_gap, Some(false), false, CatalogMode::Off).expect("write gap");
        replay_tape(&d_gap).expect("gap replay must pass");
        let _ = std::fs::remove_dir_all(&d_gap);

        // Mid-tape gap skipping BOTH declarations AND the incentive record itself:
        // The receipt fold recovers all 7 programs during 0..target and replay matches identically.
        let d_gap_all = scratch("gap-all");
        write_recorded_tape_and_decision(&d_gap_all, Some(true), false, CatalogMode::Off)
            .expect("write gap all");
        replay_tape(&d_gap_all).expect("gap-all replay must pass");
        let _ = std::fs::remove_dir_all(&d_gap_all);

        // Adversarial control: tampering with the evidence count digest must fail replay.
        let d_tamper = scratch("tamper");
        let cut = write_recorded_tape_and_decision(&d_tamper, Some(false), true, CatalogMode::Live)
            .expect("write tamper");
        let err = replay_tape(&d_tamper).expect_err("tampered evidence digest must fail replay");
        assert_eq!(
            err,
            format!("the evidence the decision at {cut} cites is not the tape's count"),
            "unexpected error: {err}"
        );
        let _ = std::fs::remove_dir_all(&d_tamper);
    }

    // Straight and recovered prefixes publish the same receipt-paired semantic state without
    // retaining the decoded event payloads. The straight tape also carries the seed evidence
    // checks across restarts, a pruned prefix and a gap.
    #[test]
    fn subscribed_catalog_decisions_replay_byte_identical_straight_and_across_a_gap() {
        let d_catalog = scratch("catalog-straight");
        write_recorded_tape_and_decision(&d_catalog, None, false, CatalogMode::Live)
            .expect("write subscribed straight");
        replay_tape(&d_catalog).expect("subscribed straight replay must pass");
        let _ = std::fs::remove_dir_all(&d_catalog);

        let d_catalog_gap = scratch("catalog-gap");
        write_recorded_tape_and_decision(&d_catalog_gap, Some(true), false, CatalogMode::Live)
            .expect("write subscribed gap");
        replay_tape(&d_catalog_gap).expect("subscribed gap replay must pass");
        let _ = std::fs::remove_dir_all(&d_catalog_gap);
    }

    // Silent catalog socket (never replies) + post-jump raised floor: prices venue-enforced
    // scopes immediately from blank publication (`semantic_publication: null`) and replays
    // byte-for-byte identically. The same decision recorded with what a blank publication cannot
    // state fails replay closed.
    #[test]
    fn silent_catalog_prices_from_the_blank_publication_and_replay_refuses_what_it_cannot_state() {
        let d_silent = scratch("catalog-silent-blank");
        let d_missing_pub = scratch("catalog-missing-pub");
        let d_blank_origin = scratch("blank-with-origin");
        let d_blank_evict = scratch("blank-evict-ended");
        let cut = write_recorded_tape_and_decisions(
            &d_silent,
            None,
            false,
            CatalogMode::SilentBlank,
            &[
                (&d_missing_pub, CatalogMode::SilentBlankMissingKey),
                (&d_blank_origin, CatalogMode::SilentBlankWithOrigin),
                (&d_blank_evict, CatalogMode::SilentBlankWithEvictEnded),
            ],
        )
        .expect("write silent blank");
        replay_tape(&d_silent).expect("silent blank-publication replay must pass byte-identically");

        // Adversarial: omitting `semantic_publication` key entirely MUST still fail replay closed.
        let err_missing = replay_tape(&d_missing_pub).expect_err("missing semantic_publication must fail closed");
        assert_eq!(err_missing, format!("decision at {cut} names no publication it priced from"));

        // Adversarial: `"semantic_origin"` paired with `semantic_publication: null` MUST fail closed.
        let err_blank = replay_tape(&d_blank_origin).expect_err("blank publication with semantic_origin must fail closed");
        assert_eq!(err_blank, format!("blank publication cannot name a semantic origin at {cut}"));

        // Adversarial: `"semantic_evict_ended": true` paired with blank publication MUST fail closed.
        let err_blank_evict = replay_tape(&d_blank_evict).expect_err("blank publication with semantic_evict_ended must fail closed");
        assert_eq!(err_blank_evict, format!("blank publication cannot set semantic_evict_ended at {cut}"));

        for dir in [&d_silent, &d_missing_pub, &d_blank_origin, &d_blank_evict] {
            let _ = std::fs::remove_dir_all(dir);
        }
    }

    #[test]
    fn checkpoint_boot_decision_replays_byte_identical_and_rejects_tampered_origin() {
        // Positive: checkpoint-booted catalog emits `"semantic_origin": C > 0`, and cold replay
        // reproduces the entire recorded decision byte-for-byte identically.
        let d_boot = scratch("checkpoint-boot");
        let d_shift = scratch("checkpoint-boot-tamper");
        let d_zero = scratch("checkpoint-boot-zero");
        let d_past = scratch("checkpoint-boot-past");
        let cut = write_recorded_tape_and_decisions(
            &d_boot,
            None,
            false,
            CatalogMode::CheckpointBoot,
            &[
                (&d_shift, CatalogMode::CheckpointBootTamperedOrigin),
                (&d_zero, CatalogMode::CheckpointBootZeroOrigin),
                (&d_past, CatalogMode::CheckpointBootPastPubOrigin),
            ],
        )
        .expect("write checkpoint boot");
        replay_tape(&d_boot).expect("checkpoint-booted decision must replay byte-identically");

        // Adversarial 1: tampering `"semantic_origin"` to a non-catalog cut MUST fail replay closed.
        let err_shift = replay_tape(&d_shift).expect_err("tampered semantic_origin must fail replay closed");
        assert_eq!(
            err_shift.split_once(':').map(|(head, _)| head),
            Some("boot_from_view cut mismatch"),
            "unexpected tampered origin error: {err_shift}"
        );

        // Adversarial 2: explicit `"semantic_origin": 0` MUST fail closed.
        let err_zero = replay_tape(&d_zero).expect_err("zero semantic_origin must fail closed");
        assert_eq!(err_zero, format!("decision at {cut} names an invalid semantic origin"));

        // Adversarial 3: `"semantic_origin"` past `semantic_publication` MUST fail closed.
        let err_past = replay_tape(&d_past).expect_err("origin past publication must fail closed");
        assert_eq!(err_past, format!("semantic origin past publication at {cut}"));

        for dir in [&d_boot, &d_shift, &d_zero, &d_past] {
            let _ = std::fs::remove_dir_all(dir);
        }
    }

    // Positive: checkpoint-booted catalog with `evict_ended = true` emits
    // `"semantic_evict_ended": true` and cold replay reproduces byte-for-byte identically.
    // Adversarial: the same decision recorded with an explicit `false` MUST fail replay closed.
    #[test]
    fn evict_ended_checkpoint_boot_replays_byte_identical_and_rejects_a_false_flag() {
        let d_evict = scratch("checkpoint-boot-evict");
        let d_evict_false = scratch("checkpoint-boot-evict-false");
        let cut = write_recorded_tape_and_decisions(
            &d_evict,
            None,
            false,
            CatalogMode::CheckpointBootEvictEnded,
            &[(&d_evict_false, CatalogMode::CheckpointBootEvictEndedTamperedFalse)],
        )
        .expect("write checkpoint boot evict_ended");
        replay_tape(&d_evict).expect("evict_ended checkpoint-booted decision must replay byte-identically");
        let err_evict_false = replay_tape(&d_evict_false).expect_err("explicit false semantic_evict_ended must fail closed");
        assert_eq!(err_evict_false, format!("decision at {cut} names an invalid semantic_evict_ended"));
        for dir in [&d_evict, &d_evict_false] {
            let _ = std::fs::remove_dir_all(dir);
        }
    }

    #[test]
    fn ledger_ignores_new_venue_onboarding_working_cancels_and_measures_real_growth() {
        use desk::outcome::world::PoolAccount;
        let usd = numeraire();
        let usd_asset = exact::name::Asset::of(Name::of(b"asset", b"USD"));
        let mut ledger = Ledger::default();
        let t0 = Q::from_u64(1_000_000_000_000);
        let t1 = Q::from_u64(1_001_000_000_000);
        let t1b = Q::from_u64(1_002_000_000_000);
        let t2 = Q::from_u64(4_600_000_000_000);
        let q = |n: u64, d: u64| Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(d).unwrap());
        let empty_view = View::default();

        let kalshi_only = BankrollState::new(
            usd.clone(),
            vec![PoolAccount {
                origin: "kalshi".into(),
                account: "k0".into(),
                asset: usd.clone(),
                available_cash: q(2248, 100),
                numeraire_rate: Q::one(),
                maintenance_floor: Q::zero(),
            }],
            Vec::new(),
            Vec::new(),
        )
        .unwrap();
        let eq0 = account_equity(&empty_view, &kalshi_only);
        ledger.note(&eq0, &t0);
        assert!(ledger.rate(&eq0, &t0).unwrap().is_none());

        // PMUS finishes its opening history walk 1s later ($130.92 liquid + $23.68 open reserve
        // on resting orders): must yield rate == 0, NOT 311%/second fake profit.
        let mut folded_with_reserve = Folded::default();
        let stamp = view::Stamp {
            monotonic_ns: 1,
            wall_ns: 1,
        };
        let submit_ev = view::Event::OrderSubmitted {
            client_order_id: "ord-1".into(),
            origin: "polymarket-us".into(),
            account: "p0".into(),
            asset: usd_asset,
            worst_debit: q(2368, 100),
            worst_loss: q(2368, 100),
            order_intent: Some(OrderIntent::BuyLong),
            listing: None,
            body_sha256: None,
            body_bytes: 0,
            governing_term_sources: Vec::new(),
        };
        folded_with_reserve.apply(1, stamp, &submit_ev);

        let both_venues_reserved = BankrollState::new(
            usd.clone(),
            vec![
                kalshi_only.pools[0].clone(),
                PoolAccount {
                    origin: "polymarket-us".into(),
                    account: "p0".into(),
                    asset: usd.clone(),
                    available_cash: q(13092, 100),
                    numeraire_rate: Q::one(),
                    maintenance_floor: Q::zero(),
                },
            ],
            Vec::new(),
            Vec::new(),
        )
        .unwrap();
        let eq1 = account_equity(&folded_with_reserve.view, &both_venues_reserved);
        assert!(
            ledger.rate(&eq1, &t1).unwrap().unwrap().is_zero(),
            "second venue establishing must never create fake trading growth"
        );
        ledger.note(&eq1, &t1);
        assert!(ledger.rate(&eq1, &t1).unwrap().unwrap().is_zero());

        // Cancelling the $23.68 resting orders releases $23.68 into available_cash ($154.60) and
        // clears the open reserve: total account equity is unchanged, so rate must remain 0.
        let after_cancel = BankrollState::new(
            usd.clone(),
            vec![
                kalshi_only.pools[0].clone(),
                PoolAccount {
                    origin: "polymarket-us".into(),
                    account: "p0".into(),
                    asset: usd.clone(),
                    available_cash: q(15460, 100),
                    numeraire_rate: Q::one(),
                    maintenance_floor: Q::zero(),
                },
            ],
            Vec::new(),
            Vec::new(),
        )
        .unwrap();
        let eq_cancel = account_equity(&empty_view, &after_cancel);
        assert!(
            ledger.rate(&eq_cancel, &t1b).unwrap().unwrap().is_zero(),
            "cancelling resting working orders must never create fake trading growth"
        );

        // Realized +$10 profit across established pools over 3600s produces positive rate.
        let grown = BankrollState::new(
            usd.clone(),
            vec![
                kalshi_only.pools[0].clone(),
                PoolAccount {
                    origin: "polymarket-us".into(),
                    account: "p0".into(),
                    asset: usd,
                    available_cash: q(16460, 100),
                    numeraire_rate: Q::one(),
                    maintenance_floor: Q::zero(),
                },
            ],
            Vec::new(),
            Vec::new(),
        )
        .unwrap();
        let eq2 = account_equity(&empty_view, &grown);
        assert!(ledger.rate(&eq2, &t2).unwrap().unwrap().is_positive());
        let mut loss = eq_cancel.clone();
        let pm = ("polymarket-us".to_owned(), "p0".to_owned());
        loss.insert(pm.clone(), Q::zero());
        let depleted = ledger.rate(&loss, &t2).unwrap().unwrap();
        assert!(depleted.is_negative());
        loss.insert(pm.clone(), Q::one().neg());
        assert!(ledger.rate(&loss, &t2).unwrap().unwrap().sub(&depleted).is_negative());
        loss.remove(&pm);
        assert!(ledger.rate(&loss, &t2).unwrap().is_none());
    }

    fn test_binary_venue_and_settlement(
        origin: &str,
        listing: &Key,
        admits_sell: bool,
        least_fill: PosQ,
    ) -> (
        Arc<desk::markout::cash::Venue>,
        Arc<reading::outcome::Settlement>,
    ) {
        let terms = view::ResolvedVenueTerms {
            origin: origin.into(),
            is_binary: true,
            short_unbounded: false,
            admits_sell,
            full_payout: Some(Q::one()),
            measured: None,
            conditions: view::terms::OrderConditions::default(),
            contract_size: Q::one(),
            least_fill,
            price_tick: PosQ::of(PosMag::one(), PosMag::from_u64(100).unwrap()),
            price_bands: Vec::new(),
            balance_grid: PosQ::of(PosMag::one(), PosMag::from_u64(10_000).unwrap()),
            taker_fee: Ok(exact::fees::FeeSchedule::Zero),
            maker_fee: Some(exact::fees::FeeSchedule::Zero),
            maker_error: None,
            order_fold: view::terms::OrderFeeFoldSpec::PerFill,
            taker_rebate: None,
            flat_ticket_fee: Q::zero(),
            taker_rate: Q::zero(),
            maker_rate: Some(Q::zero()),
            taker_trade_rounding: None,
            maker_trade_rounding: None,
            term_ids_used: Vec::new(),
            fee_term_roles: BTreeMap::new(),
        };
        let settlement = reading::outcome::Settlement {
            cut: 0,
            listing: listing.clone(),
            origin: origin.into(),
            term_id: "test".into(),
            records: Vec::new(),
            witnesses: Arc::from([]),
            asset: exact::name::Asset::of(Name::of(b"asset", b"USD")),
            law: reading::outcome::Law::Complement {
                full: Q::one(),
                measured: None,
            },
            schedule: reading::outcome::Schedule::default(),
            fixing: None,
            quotation_multiplier: None,
        };
        (
            Arc::new(desk::markout::cash::Venue::Claim(terms)),
            Arc::new(settlement),
        )
    }

    #[test]
    fn quote_guards_select_the_priced_interval_and_exclude_the_next_sample() {
        use desk::outcome::{observation::FixingRegion, Leg, Order, Resolution};
        use exact::name::{Party, Quantity};
        use intake::admission::LimitMode;

        let q = |n: u64, d: u64| Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(d).unwrap());
        let listing_key: Key = (b"kalshi market".to_vec(), b"KXBTCD-TEST".to_vec());
        let (venue, settlement) =
            test_binary_venue_and_settlement("kalshi", &listing_key, false, PosQ::one());
        let make_leg = |side: Side, mode: LimitMode, limit: Q| {
            Leg::claim(
                Order {
                    origin: "kalshi".into(),
                    listing: listing_key.clone(),
                    side,
                    mode,
                    limit,
                    quantity: Q::from_u64(10),
                    closing: false,
                },
                venue.clone(),
                settlement.clone(),
            )
            .unwrap()
        };
        let issued = view::Stamp { monotonic_ns: 17, wall_ns: 119_000_000_000 };
        let ioc = make_leg(Side::Buy, LimitMode::IOC, q(55, 100));
        let region = |low, high| FixingRegion {
            guard: QuoteGuard {
                source: GuardSource::Stream {
                    party: Party::of(Name::of(b"publisher", b"cf benchmarks")),
                    quantity: Quantity::of(Name::of(b"cf benchmarks", b"BRTI")),
                },
                low,
                high,
            },
            reference: Q::from_u64(50_000),
            next_sample_ms: 120_000,
            resolution: Resolution::Determined(Q::one()),
        };
        let key = ("kalshi".to_owned(), listing_key.clone());
        let mut fixings = BTreeMap::from([(key.clone(), vec![
            region(None, Some(q(4_999_969, 100))),
            region(Some(q(4_999_970, 100)), None),
        ])]);
        let mut times = InputTimes::at(&Folded::default());
        times.makers.insert(
            key.0.clone(),
            key.1.clone(),
            MakerTouch { bid: Some(q(45, 100)), ask: None },
        );
        let (taking, deadline) = order_guards(&ioc, &times, fixings.get(&key).map(Vec::as_slice), issued, 0).unwrap();
        assert_eq!(deadline, 1_000_000_016);
        assert!(matches!(
            taking.as_slice(),
            [QuoteGuard { source: GuardSource::Stream { .. }, low: Some(low), high: None }]
                if *low == q(4_999_970, 100)
        ));
        let sell = make_leg(Side::Sell, LimitMode::IOC, q(45, 100));
        let (against, deadline) = order_guards(&sell, &times, fixings.get(&key).map(Vec::as_slice), issued, 800).unwrap();
        assert_eq!(deadline, 800);
        assert!(taking == against);

        // 2. Resting buy at 0.45 gets BOTH own-book guard (low=0.45) AND exact BRTI stream guard
        //    (low = 60 * 49999.995 - 59 * 50000 = 49999.70).
        let resting_buy = make_leg(Side::Buy, LimitMode::POST_ONLY, q(45, 100));
        let (guards, _) = order_guards(&resting_buy, &times, fixings.get(&key).map(Vec::as_slice), issued, 0).unwrap();
        fixings.get_mut(&key).unwrap().push(region(None, None));
        assert!(order_guards(&ioc, &times, fixings.get(&key).map(Vec::as_slice), issued, 0).is_err());
        fixings.get_mut(&key).unwrap().truncate(1);
        assert!(order_guards(&ioc, &times, fixings.get(&key).map(Vec::as_slice), issued, 0).is_err());
        assert_eq!(guards.len(), 2);
        assert!(matches!(
            &guards[0],
            QuoteGuard {
                source: GuardSource::Book { origin, .. },
                low: Some(l),
                high: None,
            } if origin == "kalshi" && *l == q(45, 100)
        ));
        assert!(matches!(
            &guards[1],
            QuoteGuard {
                source: GuardSource::Stream { party, quantity },
                low: Some(l),
                high: None,
            } if party.id().code() == b"cf benchmarks"
                && quantity.id().code() == b"BRTI"
                && *l == q(4_999_970, 100)
        ));
    }

    #[test]
    fn unwind_position_beats_holding_and_emits_ioc_sell_long_despite_one_lot_trials() {
        use desk::outcome::fills::{Count as FillCount, Kind as FillKind};
        use desk::outcome::menu::{ActKind, Alternative, Menu, Scoped};
        use desk::outcome::world::{
            BankrollState, ClaimEntry, HeldClaim, PoolAccount, WorldDomain,
        };
        use desk::outcome::{Holding, Leg, Order};
        use exact::instant::{Precision, UtcInstant};
        use exact::name::{Clock, Scoped as NScoped};
        use exact::num::{Int, Mag};
        use intake::admission::LimitMode;

        let q = |n: u64, d: u64| Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(d).unwrap());
        let usd = numeraire();
        let listing_key: Key = (b"polymarket-us market".to_vec(), b"pmus-test-mkt".to_vec());
        let lot = PosQ::of(PosMag::one(), PosMag::from_u64(100).unwrap());
        let (venue, settlement) =
            test_binary_venue_and_settlement("polymarket-us", &listing_key, true, lot.clone());
        let held = HeldClaim {
            origin: "polymarket-us".into(),
            account: "p0".into(),
            holding: Holding {
                listing: listing_key.clone(),
                side: Side::Buy,
                quantity: Q::from_u64(25),
            },
            principal_basis: q(1250, 100),
            venue: venue.clone(),
            settlement: settlement.clone(),
        };
        let bankroll = BankrollState::new(
            usd.clone(),
            vec![PoolAccount {
                origin: "polymarket-us".into(),
                account: "p0".into(),
                asset: usd.clone(),
                available_cash: q(13000, 100),
                numeraire_rate: Q::one(),
                maintenance_floor: Q::zero(),
            }],
            vec![held],
            Vec::new(),
        )
        .unwrap();
        let domain = WorldDomain::compile(
            vec![ClaimEntry {
                origin: "polymarket-us".into(),
                listing: listing_key.clone(),
                venue: venue.clone(),
                settlement: settlement.clone(),
                admits_void_refund: false,
                close: None,
            }],
            &[],
            &[],
        )
        .unwrap();
        let unwind_leg = Leg::claim(
            Order {
                origin: "polymarket-us".into(),
                listing: listing_key.clone(),
                side: Side::Sell,
                mode: LimitMode::IOC,
                limit: q(52, 100),
                quantity: Q::from_u64(25),
                closing: true,
            },
            venue,
            settlement,
        )
        .unwrap();
        let unwind_alt = Alternative::orders(
            ActKind::UnwindPosition,
            vec![unwind_leg],
            vec![lot],
            Vec::new(),
        )
        .unwrap();
        let now = UtcInstant::on(
            Clock::of(NScoped::of(b"clock", b"test")),
            Int::of(Sign::Pos, Mag::from_u128(1_765_746_000_000_000_000)),
            Precision::of(PosMag::from_u64(1_000_000).unwrap()),
        );
        let stamp = view::Stamp {
            monotonic_ns: 1,
            wall_ns: 1_765_746_000_000_000_000,
        };
        let menu = Menu {
            id: [1u8; 32],
            cut: 1,
            at: stamp,
            chain: [0u8; 32],
            numeraire: usd.clone(),
            domain: domain.into(),
            inventory: Arc::new(view::liquidity::PortfolioInventory::default()),
            reserved_uses: Arc::new(Vec::new()),
            alternatives: vec![Alternative::hold(), unwind_alt].into(),
            holdings: vec![0],
            working: Vec::new(),
            now: now.clone(),
        };
        let mut scoped = Scoped {
            cut: 1,
            chain: [0u8; 32],
            menus: vec![menu],
            refusals: BTreeMap::new(),
            timing: BTreeMap::new(),
        };
        // Only the measured 100-lot whole fills can support a 25-lot unwind.
        let mut fills = Fills::default();
        let mut measured = BTreeMap::new();
        measured.insert(
            FillKind {
                origin: "polymarket-us".into(),
                buy: false,
                immediate: true,
                post_only: false,
                through: Some("0".into()),
                spread: Some("1/50".into()),
                quantity: "1".into(),
            },
            FillCount {
                first: 0,
                labels: 100,
                whole: 99,
                paid_labels: 0,
                paid_whole: 0,
                unpaid_labels: 0,
                unpaid_whole: 0,
            },
        );
        measured.insert(
            FillKind {
                origin: "polymarket-us".into(),
                buy: false,
                immediate: true,
                post_only: false,
                through: Some("0".into()),
                spread: Some("1/50".into()),
                quantity: "100".into(),
            },
            FillCount {
                first: 1,
                labels: 100,
                whole: 99,
                paid_labels: 0,
                paid_whole: 0,
                unpaid_labels: 0,
                unpaid_whole: 0,
            },
        );
        fills.replace_counts(Arc::new(measured)).unwrap();
        let mut folded = Folded::default();
        let listing_ag = Agreement::of(NScoped::of(b"polymarket-us market", b"pmus-test-mkt"));
        let book_event = view::Event::BookSnapshot {
            origin: "polymarket-us".into(),
            stream_id: 1,
            listing: listing_ag.clone(),
            extent: exact::schema::BookExtent::Full,
            bids: vec![exact::schema::BookLevel {
                price: q(52, 100),
                qty: Q::from_u64(50),
            }],
            asks: vec![exact::schema::BookLevel {
                price: q(54, 100),
                qty: Q::from_u64(50),
            }],
            sequence: Some(1),
        };
        folded.apply(1, stamp, &book_event);

        let (mut fill_laws, refusals) = fills
            .laws(&folded, &scoped, &CredalSet::vacuous(), &Routes::default().before(folded.cut_u64()))
            .expect("fills.laws");
        assert!(
            !fill_laws.laws.is_empty(),
            "25-lot unwind must get a fill law from larger trials (refusals: {refusals:?})"
        );
        let mut rates = BTreeMap::new();
        rates.insert(bankroll.pools[0].key(), Q::zero());
        // Contact alone does not justify selling. A law where the held
        // claim pays in full makes the sale lose relative to keeping it.
        let unpriced = desk::outcome::joint::decide_priced(&scoped, &bankroll, &fill_laws, &rates)
            .expect("unpriced exit");
        assert!(unpriced.decision.tier.is_none());
        let prior = fill_laws.clone();
        fill_laws.laws.push(desk::outcome::credal::Law::World {
            at: Arc::from([(
                "polymarket-us".into(),
                listing_key.clone(),
                desk::outcome::Resolution::Determined(Q::zero()),
            )]),
            lower: q(9, 10),
            upper: Q::one(),
        });
        let priced = desk::outcome::joint::decide_priced(&scoped, &bankroll, &fill_laws, &rates)
            .expect("decide_priced");
        let (reqs, _) = requests_with_sleeves(
            &priced.joint,
            &priced.decision,
            &bankroll,
            &InputTimes::at(&folded),
            &Fixings::new(),
            &BTreeMap::new(),
            &SemanticGuards::empty(),
            stamp,
            [0u8; 32],
            [0u8; 32],
            1,
            0,
            &|_| Sleeve::CertifiedSurplus,
            &|_| None,
            None,
        )
        .expect("requests");
        assert_eq!(reqs.len(), 1, "expected 1 unwind order, got {}", reqs.len());
        assert!(matches!(
            &reqs[0].act,
            Act::Enter {
                intent: OrderIntent::SellLong,
                immediate: true,
                ..
            }
        ));
        assert!(
            reqs[0].guards.is_empty(),
            "IOC unwind must emit no resting guards"
        );

        amounts::check_reuse(&priced.joint, &priced.decision);
        conditional::assert_ready_before_straggler(priced);

        // A future book band supplies the missing settlement law. Even a
        // second qualifying crossing cannot sell the same inventory twice.
        let claim = ("polymarket-us".to_string(), listing_key);
        let branch = |low| desk::outcome::observation::ConditionalLaw {
            claims: Arc::new(vec![claim.clone()]),
            guards: Arc::from([QuoteGuard {
                source: GuardSource::Book { origin: claim.0.clone(), listing: listing_ag.clone() },
                low: Some(low),
                high: None,
            }]),
            valid_until_ns: stamp.monotonic_ns + 1000,
            credal: Arc::new(CredalSet { laws: vec![fill_laws.laws.last().unwrap().clone()] }),
        };
        let contingent = [branch(q(55, 100)), branch(q(56, 100))];
        let times = InputTimes::at(&folded);
        let mut listings = conditional::Listings::new();
        scoped.require_inputs(
            |_, _| Ok(0),
            |leg| {
                listings.entry(leg.listing.clone()).or_default().insert(leg.origin.clone());
            },
        );
        assert_eq!(listings.len(), 1);
        let funding = desk::outcome::joint::FundingState::default();
        let admissions = conditional::Selections::default();
        let price_with_replay = |interrupted_branches: Vec<usize>, repriced: BTreeMap<usize, usize>, force_budget_hit: bool, expiry: Option<Instant>,
                     times: &InputTimes,
                     scoped: &Scoped,
                     prior: &CredalSet,
                     contingent: &[desk::outcome::observation::ConditionalLaw]| {
            let run = |funding: &desk::outcome::joint::FundingState, admissions: &conditional::Selections| conditional::price(conditional::Pricing {
                funding,
                scoped,
                listings: &listings,
                admissions,
                bankroll: &bankroll,
                credal: &desk::outcome::joint::LawBook::new(&prior.laws, &[]),
                rates: &rates,
                contingent,
                selection_limit: None,
                replay_refined: false,
                interrupted_branches: interrupted_branches.clone(),
                repriced_branches: repriced.clone(),
                sleeves: &SleeveLedger::new(),
                sleeve_of: &|_| Sleeve::CertifiedSurplus,
                forecast_until: &|_| None,
                change: None,
                expiry,
                replay_after: force_budget_hit.then_some(0),
                times,
                fixings: &Fixings::new(),
                dependencies: &BTreeMap::from([(claim.clone(), contingent[1].guards.to_vec())]),
                semantic_guards: &SemanticGuards::empty(),
                issued: stamp,
                menu: [0; 32],
                chain: [0; 32],
                cut: 1,
                deadline_monotonic_ns: 0,
            }).expect("price the guarded unwind");
            let warm = run(&funding, &admissions);
            let cold = run(&Default::default(), &Default::default());
            assert!(warm.requests == cold.requests);
            assert_eq!(warm.branches, cold.branches);
            assert_eq!(warm.acts, cold.acts);
            assert_eq!(warm.repriced, cold.repriced);
            warm
        };
        let price = |missing, timed_out, times: &InputTimes, scoped: &Scoped, prior: &CredalSet,
                     contingent: &[desk::outcome::observation::ConditionalLaw]| {
            price_with_replay(missing, BTreeMap::new(), timed_out, None, times, scoped, prior, contingent)
        };
        let expired = price_with_replay(
            vec![], BTreeMap::new(), false, Some(Instant::now()), &times, &scoped, &prior, &contingent,
        );
        assert!(expired.priced.decision.timed_out);
        assert!(expired.priced.decision.holding.is_none());
        assert!(expired.requests.is_empty() && expired.acts.is_empty());
        assert_eq!(expired.interrupted, vec![0, 1]);
        let replay = price(expired.interrupted, true, &times, &scoped, &prior, &contingent);
        assert_eq!(expired.branches, replay.branches);
        assert_eq!(expired.priced.decision.refusals, replay.priced.decision.refusals);
        // A prior expiry cannot poison the warm search or reserve any depth.
        let armed = price(vec![], false, &times, &scoped, &prior, &contingent);
        assert_eq!(armed.active, 0);
        assert_eq!(armed.requests.len(), 1);
        assert_eq!(armed.acts.len(), 1);
        assert_eq!(armed.sleeve_orders.len(), 1);
        assert!(armed.requests[0].guards.as_slice() == &*contingent[0].guards);
        assert_eq!(armed.requests[0].deadline_monotonic_ns, contingent[0].valid_until_ns);
        assert_eq!(armed.branches[1]["refusal"], "shared exposure or depth");
        let record = json!({"cut": 1, "menu": "menu", "chain": "chain",
            "same_law_lower": "displaced", "branches": armed.branches});
        let issued = view::Stamp { wall_ns: 1, monotonic_ns: 1 };
        let attributed = forecast_orders(armed.sleeve_orders.clone(), &armed.requests, armed.active, &record, [0; 32], issued).unwrap();
        let forecast = attributed[0].forecast.as_ref().unwrap();
        assert_eq!(forecast.branch, Some(0));
        assert_eq!(forecast.valid_until_ns, Some(armed.requests[0].deadline_monotonic_ns));
        assert_eq!(forecast.same_law_log_growth_lower.as_deref(), armed.branches[0]["same_law_lower"].as_str());
        assert_eq!(forecast.modeled_discounted_net_lower_usd.as_deref(), armed.branches[0]["economics"]["modeled_discounted_net_lower_usd"].as_str());
        assert!(forecast.modeled_discounted_net_lower_usd.is_some());
        // Same funding and rank. Reuse admission but bind new guard evidence.
        let renewed = [branch(q(57, 100)), branch(q(58, 100))];
        let fresh = price(vec![], false, &times, &scoped, &prior, &renewed);
        assert!(armed.priced.joint.shares_exposure(&fresh.priced.joint));
        assert_eq!(fresh.requests.len(), 1);
        assert!(renewed.iter().any(|law| fresh.requests[0].guards.as_slice() == &*law.guards));
        let survivor = price(vec![0], false, &times, &scoped, &prior, &contingent);
        let stopped = price_with_replay(
            vec![], BTreeMap::from([(0, 0)]), false, None, &times, &scoped, &prior, &contingent,
        );
        assert_eq!(stopped.repriced, BTreeMap::from([(0, 0)]));
        assert!(stopped.interrupted.is_empty());
        assert_eq!(stopped.branches[0]["search_budget_hit"], true);
        assert!(stopped.requests == survivor.requests);
        assert_eq!(survivor.requests.len(), 1);
        assert!(survivor.requests[0].guards.as_slice() == &*contingent[1].guards);
        let timeout = price(vec![], true, &times, &scoped, &prior, &contingent);
        assert!(timeout.priced.decision.timed_out);
        assert!(timeout.requests == armed.requests);
        assert!(price(vec![1], false, &times, &scoped, &prior, &contingent).requests == armed.requests);
        let reversed = [branch(q(56, 100)), branch(q(55, 100))];
        assert!(price(vec![], false, &times, &scoped, &prior, &reversed).requests == armed.requests);
        // A stronger later bid must displace an earlier bid for the same
        // inventory, including an already profitable active decision.
        let mut competing = [branch(q(55, 100)), branch(q(56, 100))];
        let desk::outcome::credal::Law::World { lower, .. } = &mut Arc::make_mut(&mut competing[0].credal).laws[0]
            else { panic!("expected settlement bound") };
        *lower = q(6, 10);
        let mut weaker = prior.clone();
        weaker.laws.extend(competing[0].credal.laws.clone());
        let preferred = price(vec![], false, &times, &scoped, &weaker, &competing);
        assert_eq!(preferred.active, 0);
        assert!(preferred.displaced.is_some());
        assert!(preferred.priced.decision.units == preferred.priced.joint.hold);

        // Live mode (`expiry = Some(...)`) with an already-profitable active order MUST still
        // run conditional branches (never skipping them via `active_has_orders` or poisoned
        // `auction.stop`), and deterministic replay must reproduce identical branches and orders.
        let live_preferred = price_with_replay(
            vec![],
            BTreeMap::new(),
            false,
            Some(Instant::now() + Duration::from_secs(5)),
            &times,
            &scoped,
            &weaker,
            &competing,
        );
        assert!(
            live_preferred.interrupted.is_empty(),
            "live mode with profitable active order must not skip conditional branches: {:?}",
            live_preferred.branches
        );
        assert_eq!(live_preferred.requests.len(), 1);
        assert!(live_preferred.displaced.is_some());
        let live_replay = price_with_replay(
            live_preferred.interrupted.clone(),
            live_preferred.repriced.clone(),
            live_preferred.priced.decision.timed_out,
            None,
            &times,
            &scoped,
            &weaker,
            &competing,
        );
        assert_eq!(live_preferred.branches, live_replay.branches);
        assert!(live_preferred.requests == live_replay.requests);
        assert!(preferred.requests == survivor.requests);
        competing.reverse();
        let permuted = price(vec![], false, &times, &scoped, &weaker, &competing);
        assert!(preferred.requests == permuted.requests);
        // Outcome liveness + replay-equivalence control: when a live timed cut's
        // branch close margin has passed while active still has time to solve,
        // active completes and publishes its trade instead of being discarded at
        // expiry, and cold replay reproduces the exact same bundle bit-for-bit.
        let active_liveness = conditional::price(conditional::Pricing {
            funding: &funding,
            scoped: &scoped,
            listings: &listings,
            admissions: &admissions,
            bankroll: &bankroll,
            credal: &desk::outcome::joint::LawBook::new(&weaker.laws, &[]),
            rates: &rates,
            contingent: &competing,
            selection_limit: None,
            replay_refined: false,
            interrupted_branches: vec![],
            repriced_branches: BTreeMap::new(),
            sleeves: &SleeveLedger::new(),
            sleeve_of: &|_| Sleeve::CertifiedSurplus,
            forecast_until: &|_| None,
            change: None,
            expiry: Some(Instant::now() + Duration::from_millis(220)),
            replay_after: None,
            times: &times,
            fixings: &Fixings::new(),
            dependencies: &BTreeMap::from([(claim.clone(), competing[1].guards.to_vec())]),
            semantic_guards: &SemanticGuards::empty(),
            issued: stamp,
            menu: [0; 32],
            chain: [0; 32],
            cut: 1,
            deadline_monotonic_ns: 0,
        })
        .expect("live timed cut should publish active before branch expiry");
        assert!(!active_liveness.priced.decision.timed_out);
        assert_eq!(active_liveness.active, 1);
        assert_eq!(active_liveness.requests.len(), 1);
        assert_eq!(active_liveness.interrupted, vec![0, 1]);
        let active_replay = price(
            active_liveness.interrupted.clone(),
            false,
            &times,
            &scoped,
            &weaker,
            &competing,
        );
        assert!(active_liveness.requests == active_replay.requests);
        assert_eq!(active_liveness.branches, active_replay.branches);
        assert_eq!(active_liveness.active, active_replay.active);
        assert_eq!(active_liveness.acts, active_replay.acts);
        let mut stale = InputTimes::at(&folded);
        stale.conditional_only.insert((claim.0.clone(), claim.1.clone(), true));
        let replaced = price(vec![], false, &stale, &scoped, &fill_laws, &contingent);
        assert_eq!(replaced.active, 0);
        assert_eq!(replaced.requests.len(), 1);
        let expired = price(vec![0, 1], false, &stale, &scoped, &fill_laws, &contingent);
        assert!(expired.requests.is_empty());
        let retired = price(vec![], false, &InputTimes::at(&Folded::default()), &scoped, &prior, &contingent);
        assert!(retired.requests.is_empty());
        assert!(retired.acts.is_empty());
        assert!(retired.sleeve_orders.is_empty());
        assert!(retired.branches.iter().all(|entry| entry["refusal"].is_string()));

        // Both tickets have contact. Only the better price beats holding
        // in the first band. In the next band the 25-unit ticket also
        // qualifies, but only fifteen units remain uncommitted.
        let offers = &mut scoped.menus[0].alternatives;
        let mut second = offers[1].clone();
        offers[1].legs[0].quantity = Q::from_u64(10);
        second.legs[0].limit = q(25, 100);
        let contact = desk::outcome::credal::OrderRef::of(&second.legs[0]);
        offers.push(second);
        let mut bands = contingent;
        let desk::outcome::credal::Law::World { lower, .. } = &mut Arc::make_mut(&mut bands[0].credal).laws[0]
            else { panic!("expected settlement bound") };
        *lower = q(6, 10);
        let mut measured = prior.clone();
        measured.laws.push(desk::outcome::credal::Law::Event {
            parts: vec![desk::outcome::credal::Part {
                order: contact, filled: Some(true), paid: None,
            }],
            lower: Q::one(),
            upper: Q::one(),
        });
        let split = price(vec![], false, &times, &scoped, &measured, &bands);
        assert!(!armed.priced.joint.shares_exposure(&split.priced.joint));
        assert_eq!(split.requests.len(), 2, "{:?}", split.branches);
        let retained = price(vec![], false, &times, &scoped, &measured, &bands);
        assert!(split.priced.joint.shares_exposure(&retained.priced.joint));
        assert!(retained.requests == split.requests);
        assert_eq!(retained.branches, split.branches);
        for (order, expected) in split.requests.iter().zip([10, 15]) {
            assert!(matches!(&order.act, Act::Enter { quantity, .. } if *quantity == Q::from_u64(expected)));
        }
        // The same funded portfolio can be reissued on the same evidence.
        // A retry preserves every client key, while even an intervening
        // retention with no new rights must distinguish a later issuance.
        let mut cursor = PolicyCursor::new(intake::execution::PolicyOwner {
            tape: [1; 32], epoch: 0, run: 1,
        });
        let issue_portfolio = |cursor| {
            let mut orders = split.requests.clone();
            let mut legs = split.sleeve_orders.clone();
            let mut branches = split.branches.clone();
            let issuance = issue(cursor, [0; 32], stamp, &mut orders, &mut legs, &mut branches).unwrap();
            for order in &orders {
                assert!(legs.iter().any(|leg| leg.client_order_id == order.client_order_id));
                assert!(branches.iter().any(|branch| branch["orders"].as_array()
                    .is_some_and(|ids| ids.iter().any(|id| id == &order.client_order_id))));
            }
            (issuance, orders)
        };
        let (first, original) = issue_portfolio(cursor.clone());
        let (retry, repeated) = issue_portfolio(cursor.clone());
        assert_eq!(first, retry);
        assert!(original == repeated);
        cursor.commit(1, [8; 32], true).unwrap();
        let (later, replacement) = issue_portfolio(cursor);
        assert_eq!(first.content, later.content);
        assert!(original.iter().all(|a| replacement.iter().all(|b| a.client_order_id != b.client_order_id)));

        // A valid first leg cannot make a rejected bundle executable.
        let offers = &mut scoped.menus[0].alternatives;
        let other = offers.pop().unwrap();
        offers[1].legs.push(other.legs[0].clone());
        let mut admitted = 0;
        scoped.require_inputs(
            |leg, _| if leg.limit == q(25, 100) { Err("withdrawn".into()) } else { Ok(0) },
            |_| admitted += 1,
        );
        assert_eq!(admitted, 0);
        assert_eq!(scoped.menus[0].alternatives.len(), 1);
    }

    #[test]
    fn seed_evidence_persists_warm_loads_and_rejects_tamper() {
        use desk::outcome::fills::{Count as FillCount, Kind as FillKind};
        use desk::outcome::reward::{Count as RewCount, Kind as RewKind};

        let mut t1 = Tally::reconstruct(desk::tapes_bodies(Vec::new())).unwrap();
        let fk = FillKind {
            origin: "polymarket-us".into(),
            buy: false,
            immediate: true,
            post_only: false,
            through: Some("0".into()),
            spread: Some("1/50".into()),
            quantity: "25/2".into(),
        };
        let mut measured = BTreeMap::new();
        measured.insert(
            fk.clone(),
            FillCount {
                first: 0,
                labels: 80,
                whole: 78,
                paid_labels: 10,
                paid_whole: 9,
                unpaid_labels: 12,
                unpaid_whole: 11,
            },
        );
        t1.prediction.fills.replace_counts(Arc::new(measured)).unwrap();
        let rk = RewKind {
            origin: "kalshi".into(),
            buy: true,
            octave: 6,
            tail_price: true,
            spread_tier: Some(0),
        };
        let mut rewards = BTreeMap::new();
        rewards.insert(
            rk.clone(),
            RewCount {
                first: 0,
                windows: 120,
                filled: 1,
                retained: 65_000 * 119,
            },
        );
        t1.prediction.rewards.replace_counts(Arc::new(rewards)).unwrap();
        t1.cut = 42_000;

        let path = scratch("seed").with_extension("state.json");
        let expected = snapshot_seed_evidence(&t1, [1; 32]);
        let frozen = FrozenSeed::capture(&t1, [1; 32]);
        assert!(Arc::ptr_eq(&frozen.fills, t1.prediction.fills.kinds()));
        assert!(Arc::ptr_eq(&frozen.rewards, t1.prediction.rewards.kinds()));
        t1.cut += 1;
        t1.prediction.fills.replace_counts(Arc::default()).unwrap();
        t1.prediction.rewards.replace_counts(Arc::default()).unwrap();
        let seed = frozen.finish();
        assert_eq!(serde_json::to_vec(&seed).unwrap(), serde_json::to_vec(&expected).unwrap());
        save_seed_evidence(&path, &seed).expect("save seed");
        let loaded = load_seed_evidence(&path).expect("load seed");
        assert_eq!(loaded.digest, seed.digest);

        let mut t2 = Tally::reconstruct(desk::tapes_bodies(Vec::new())).unwrap();
        let d = apply_seed_evidence(&mut t2, &loaded).expect("apply seed");
        assert_eq!(hex(&d), seed.digest);
        assert_eq!(t2.prediction.fills.kinds().get(&fk).unwrap().labels, 80);
        assert_eq!(t2.prediction.fills.kinds().keys().next().unwrap().quantity, "25/2");
        assert_eq!(t2.prediction.rewards.kinds().get(&rk).unwrap().windows, 120);

        // Adversarial control: tampering with persisted counts must fail digest verification.
        let mut tampered = loaded;
        tampered.rewards[0].1.filled = 99;
        assert!(apply_seed_evidence(&mut t2, &tampered).is_err());
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn causal_evidence_ordering_refuses_future_stamps_without_artificial_age_wall() {
        for immediate in [true, false] {
            let observed = 123u64;
            assert!(desk::outcome::menu::current_at(observed, observed, immediate).is_ok());
            assert!(desk::outcome::menu::current_at(observed, observed + 60_000_000_000, immediate).is_ok());
            assert!(desk::outcome::menu::current_at(observed, observed - 1, immediate).is_err());
        }
    }

    /// A lone limit leg on a book whose connection is continuous is never refused for the
    /// book's age: the age is the fill law's latency, and the leg's authority runs from the read.
    /// A leg of a simultaneous multi-leg take keeps the book's window, since one leg missing
    /// leaves the others unhedged. A leg whose book has no clock has no continuity and is refused.
    #[test]
    fn a_lone_leg_carries_its_books_age_into_the_law_and_a_joint_leg_does_not() {
        use desk::outcome::{Leg, Order};
        use desk::outcome::observation::ConditionalLaw;
        use exact::name::Scoped as NScoped;
        use intake::admission::LimitMode;

        let q = |n: u64, d: u64| Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(d).unwrap());
        let listing_key: Key = (b"kalshi market".to_vec(), b"KX-QUIET".to_vec());
        let (venue, settlement) = test_binary_venue_and_settlement("kalshi", &listing_key, false, PosQ::one());
        let mut folded = Folded::default();
        folded.apply(1, view::Stamp { monotonic_ns: 1, wall_ns: 1 }, &view::Event::BookSnapshot {
            origin: "kalshi".into(),
            stream_id: 7,
            listing: Agreement::of(NScoped::of(b"kalshi market", b"KX-QUIET")),
            extent: exact::schema::BookExtent::Full,
            bids: vec![exact::schema::BookLevel { price: q(52, 100), qty: Q::from_u64(50) }],
            asks: vec![exact::schema::BookLevel { price: q(54, 100), qty: Q::from_u64(50) }],
            sequence: Some(1),
        });
        let books = BookIndex::at(&folded);
        let key = ("kalshi".to_owned(), listing_key.clone());
        let observed = books.observed(&key);
        assert_eq!(observed, Some(1), "the book has its own clock");
        let leg = Leg::claim(
            Order {
                origin: "kalshi".into(), listing: listing_key, side: Side::Buy, mode: LimitMode::IOC,
                limit: q(54, 100), quantity: Q::from_u64(10), closing: false,
            },
            venue,
            settlement,
        ).unwrap();
        let fixings = Fixings::default();
        let dependencies: BTreeMap<(String, Key), Vec<QuoteGuard>> = BTreeMap::new();
        let replacements: std::collections::HashMap<(&str, &Key), Vec<(u64, u64)>> =
            std::collections::HashMap::new();
        let read = |ns| InputContext {
            books: &books, fixings: &fixings, dependencies: &dependencies,
            issued: view::Stamp { monotonic_ns: ns, wall_ns: ns }, replacements: &replacements,
            obs_keys: std::collections::HashSet::new(),
        };
        let window = 2_000_000_000u64;
        // Thirty seconds of quiet: fifteen windows past the book's last publication.
        let late = 1 + window * 15;
        let mut lone = InputTimes::at(&folded);
        assert_eq!(lone.require_current(&read(late), &key.0, &key.1, observed, &leg, false), Ok(()));
        assert_eq!(lone.horizons[1], None, "continuous-socket books carry no artificial 2 s horizon");
        // Guarded observation leg whose reference guard ticked 30 s ago MUST survive (no 2 s wall),
        // while an expired economic fixing deadline (`deadline <= late`) MUST still be refused.
        let mut deps_obs: BTreeMap<(String, Key), Vec<QuoteGuard>> = BTreeMap::new();
        deps_obs.insert(
            key.clone(),
            vec![QuoteGuard {
                source: GuardSource::Book {
                    origin: "kalshi".into(),
                    listing: Agreement::of(NScoped::of(b"kalshi market", b"KX-QUIET")),
                },
                low: None,
                high: None,
            }],
        );
        let obs_keys_set: std::collections::HashSet<(&str, &Key)> =
            std::collections::HashSet::from([(key.0.as_str(), &key.1)]);
        let obs_ctx = InputContext {
            books: &books,
            fixings: &fixings,
            dependencies: &deps_obs,
            issued: view::Stamp { monotonic_ns: late, wall_ns: late },
            replacements: &replacements,
            obs_keys: obs_keys_set,
        };
        assert_eq!(
            lone.require_current(&obs_ctx, &key.0, &key.1, observed, &leg, false),
            Ok(()),
            "guarded observation take must survive 30 s quiet reference book without artificial 2 s wall"
        );
        let mut joint = InputTimes::at(&folded);
        assert_eq!(
            joint.require_current(&read(late), &key.0, &key.1, observed, &leg, true),
            Ok(()),
            "continuous-socket joint book leg stands past 2 s silence; QuoteGuard enforces wire validity",
        );
        let mut fresh = InputTimes::at(&folded);
        assert_eq!(fresh.require_current(&read(2), &key.0, &key.1, observed, &leg, true), Ok(()), "inside its window a joint leg stands");
        assert_eq!(
            InputTimes::at(&folded).require_current(&read(late), &key.0, &key.1, None, &leg, false),
            Err("order lacks a book".to_owned()),
        );
        // Positive + adversarial control: a lone passive maker carrying its own self-book
        // maker-touch QuoteGuard keeps read-anchored authority (`late`) even when the quiet book
        // last ticked 150 s ago, whereas an aged joint leg (or an external book guard) still uses
        // the guard's book stamp (`1`).
        let self_listing = Agreement::of(NScoped::of(b"kalshi market", b"KX-QUIET"));
        let self_guard = QuoteGuard {
            source: GuardSource::Book {
                origin: "kalshi".into(),
                listing: self_listing.clone(),
            },
            low: Some(q(52, 100)),
            high: None,
        };
        let passive_req = OrderRequest {
            client_order_id: "passive-self-guard".into(),
            origin: "kalshi".into(),
            account: None,
            act: Act::Enter {
                listing: self_listing,
                intent: view::OrderIntent::BuyLong,
                quantity: Q::from_u64(10),
                limit: q(52, 100),
                immediate: false,
                post_only: true,
            },
            deadline_monotonic_ns: 0,
            decision: Some(DecisionRef {
                menu: [1; 32],
                alternative: 0,
                chain: [2; 32],
                cut: 1,
            }),
            guards: vec![self_guard],
            contingent: None,
            semantic: None,
        };
        assert_eq!(
            lone.observed_with_age(&passive_req, late, false),
            Ok(late),
            "lone passive maker self-book guard must stay read-anchored"
        );
        assert_eq!(
            lone.observed_with_age(&passive_req, late, true),
            Ok(1),
            "aged joint order must still age to the book's own stamp"
        );
        let mut auth_req = vec![passive_req];
        let grants = authorize_requests(&mut auth_req, |r| lone.observed_with_age(r, late, false))
            .expect("authorize self-guarded passive order");
        assert_eq!(
            grants[0]["expires_monotonic_ns"],
            u64::MAX
        );

        // Positive + adversarial control for Pareto-minimal conditional replacements:
        // collapsing duplicate guard clocks preserves exact validity and still refuses future books.
        let mut folded_rep = folded.clone();
        let second_ag = Agreement::of(NScoped::of(b"kalshi market", b"KX-GUARD-2"));
        folded_rep.apply(2, view::Stamp { monotonic_ns: 500, wall_ns: 500 }, &view::Event::BookSnapshot {
            origin: "kalshi".into(),
            stream_id: 8,
            listing: second_ag.clone(),
            extent: exact::schema::BookExtent::Full,
            bids: vec![exact::schema::BookLevel { price: q(50, 100), qty: Q::from_u64(10) }],
            asks: vec![exact::schema::BookLevel { price: q(51, 100), qty: Q::from_u64(10) }],
            sequence: Some(1),
        });
        let first_ag = Agreement::of(NScoped::of(b"kalshi market", b"KX-QUIET"));
        let missing_ag = Agreement::of(NScoped::of(b"kalshi market", b"KX-MISSING"));
        let at_rep = 600;
        let laws = vec![
            // Same guard clock (500) with shorter and longer valid_until_ns -> keeps max.
            ConditionalLaw {
                claims: Arc::new(vec![key.clone()]),
                guards: Arc::from([QuoteGuard {
                    source: GuardSource::Book { origin: "kalshi".into(), listing: second_ag.clone() },
                    low: None,
                    high: None,
                }]),
                valid_until_ns: at_rep + 100,
                credal: Arc::new(desk::outcome::credal::CredalSet::vacuous()),
            },
            ConditionalLaw {
                claims: Arc::new(vec![key.clone()]),
                guards: Arc::from([QuoteGuard {
                    source: GuardSource::Book { origin: "kalshi".into(), listing: second_ag.clone() },
                    low: None,
                    high: None,
                }]),
                valid_until_ns: at_rep + 900,
                credal: Arc::new(desk::outcome::credal::CredalSet::vacuous()),
            },
            // Distinct guard clock (1) with even longer valid_until_ns -> retained separately.
            ConditionalLaw {
                claims: Arc::new(vec![key.clone()]),
                guards: Arc::from([QuoteGuard {
                    source: GuardSource::Book { origin: "kalshi".into(), listing: first_ag },
                    low: None,
                    high: None,
                }]),
                valid_until_ns: at_rep + 2_000,
                credal: Arc::new(desk::outcome::credal::CredalSet::vacuous()),
            },
            // Expired and missing-guard laws must be excluded.
            ConditionalLaw {
                claims: Arc::new(vec![key.clone()]),
                guards: Arc::from([QuoteGuard {
                    source: GuardSource::Book { origin: "kalshi".into(), listing: second_ag },
                    low: None,
                    high: None,
                }]),
                valid_until_ns: at_rep,
                credal: Arc::new(desk::outcome::credal::CredalSet::vacuous()),
            },
            ConditionalLaw {
                claims: Arc::new(vec![key.clone()]),
                guards: Arc::from([QuoteGuard {
                    source: GuardSource::Book { origin: "kalshi".into(), listing: missing_ag },
                    low: None,
                    high: None,
                }]),
                valid_until_ns: at_rep + 5_000,
                credal: Arc::new(desk::outcome::credal::CredalSet::vacuous()),
            },
        ];
        let times_rep = InputTimes::at(&folded_rep);
        let (rep_map, rep_keys) = collect_replacements(&laws, &times_rep, at_rep);
        assert!(rep_keys.contains(&key.1));
        assert_eq!(rep_map.get(&("kalshi", &key.1)).map(Vec::len), Some(2));
        let books_rep = BookIndex::at(&folded_rep);
        let obs_keys_rep = std::collections::HashSet::from([("kalshi", &key.1)]);
        let ctx_rep = InputContext {
            books: &books_rep,
            fixings: &fixings,
            dependencies: &dependencies,
            issued: view::Stamp { monotonic_ns: at_rep, wall_ns: at_rep },
            replacements: &rep_map,
            obs_keys: obs_keys_rep,
        };
        let mut with_rep = InputTimes::at(&folded_rep);
        assert_eq!(
            with_rep.require_current(&ctx_rep, &key.0, &key.1, Some(550), &leg, true),
            Ok(())
        );
        // Adversarial: a book timestamp strictly in the future relative to `at_rep`
        // must still be refused even when valid replacements exist.
        let mut future_book = InputTimes::at(&folded_rep);
        assert!(future_book
            .require_current(&ctx_rep, &key.0, &key.1, Some(at_rep + 1), &leg, true)
            .is_err());
    }

    /// An expired input's refusal names its venue, its clock's carrier and how long the clock
    /// was quiet, at the window boundary and far past it, and states a missing clock as such.
    #[test]
    fn an_expired_input_names_its_venue_carrier_and_quiet_time() {
        let why = || "order evidence expired at decision cut".to_owned();
        let window = 2_000_000_000u64;
        assert_eq!(
            input_refusal(why(), "kalshi", "connection", Some(window)),
            "order evidence expired at decision cut at kalshi, connection, quiet under 4 s",
        );
        assert_eq!(
            input_refusal(why(), "polymarket-us", "own stamp", Some(window * 300)),
            "order evidence expired at decision cut at polymarket-us, own stamp, quiet under 1024 s",
        );
        assert_eq!(
            input_refusal(why(), "kalshi", "connection", Some(window - 1)),
            "order evidence expired at decision cut at kalshi, connection, quiet under 2 s",
        );
        assert_eq!(input_refusal(why(), "kalshi", "quote", None), "order evidence expired at decision cut at kalshi, quote, no clock");
        assert_eq!(
            input_refusal(why(), "kalshi", "connection", Some(u64::MAX)),
            "order evidence expired at decision cut at kalshi, connection, quiet under 34359738368 s",
        );
    }

    /// Two books sharing an unsequenced socket (e.g. Polymarket US ws/markets) MUST stand on
    /// their own stamps in `inputs::Index` regardless of visitation order: a quiet sibling must
    /// never expire a fresh book (liveness), and a fresh sibling must never admit a stale book
    /// (soundness). Only a sequenced socket shares `socket_obs` across sibling books.
    #[test]
    fn unsequenced_socket_books_never_share_observed_clock_in_inputs_index() {
        use desk::outcome::menu::MenuDelta;
        use exact::name::Scoped as NScoped;

        let q = |n: u64, d: u64| Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(d).unwrap());
        let mut folded = Folded::default();
        let publish = |f: &mut Folded, cut: u64, ns: u64, origin: &str, reg: &[u8], code: &[u8], stream_id: u64, sequence: Option<u64>| {
            f.apply(cut, view::Stamp { monotonic_ns: ns, wall_ns: ns }, &view::Event::BookSnapshot {
                origin: origin.into(),
                stream_id,
                listing: Agreement::of(NScoped::of(reg, code)),
                extent: exact::schema::BookExtent::Full,
                bids: vec![exact::schema::BookLevel { price: q(50, 100), qty: Q::from_u64(10) }],
                asks: vec![exact::schema::BookLevel { price: q(52, 100), qty: Q::from_u64(10) }],
                sequence,
            });
        };
        let window = 2_000_000_000u64;
        let at = 1 + window * 20;
        let fresh_ns = at - 10;
        let check_window = |obs: u64| -> Result<(), String> {
            if obs + window <= at {
                Err("stale".into())
            } else {
                Ok(())
            }
        };
        // Same unsequenced socket (stream_id = 33, sequence = None): one stale, one fresh.
        publish(&mut folded, 1, 1, "polymarket-us", b"polymarket-us market", b"PMUS-STALE", 33, None);
        publish(&mut folded, 2, fresh_ns, "polymarket-us", b"polymarket-us market", b"PMUS-FRESH", 33, None);
        // Same sequenced socket (stream_id = 7, sequence = Some): one quiet, one busy.
        publish(&mut folded, 3, 1, "kalshi", b"kalshi market", b"KX-QUIET", 7, Some(1));
        publish(&mut folded, 4, fresh_ns, "kalshi", b"kalshi market", b"KX-BUSY", 7, Some(2));

        let books = BookIndex::at(&folded);
        let stale_key: Key = (b"polymarket-us market".to_vec(), b"PMUS-STALE".to_vec());
        let fresh_key: Key = (b"polymarket-us market".to_vec(), b"PMUS-FRESH".to_vec());
        let quiet_key: Key = (b"kalshi market".to_vec(), b"KX-QUIET".to_vec());
        let busy_key: Key = (b"kalshi market".to_vec(), b"KX-BUSY".to_vec());

        // Carrier reflects shared_clock: "own stamp" for unsequenced PMUS, "connection" for sequenced Kalshi.
        assert_eq!(books.clocks.shared_clock(&("polymarket-us".into(), stale_key.clone())), None);
        assert_eq!(books.clocks.shared_clock(&("polymarket-us".into(), fresh_key.clone())), None);
        assert_eq!(books.clocks.shared_clock(&("kalshi".into(), quiet_key.clone())), Some((7, 0)));
        assert_eq!(books.clocks.shared_clock(&("kalshi".into(), busy_key.clone())), Some((7, 0)));

        let mut delta = MenuDelta::default();
        delta.revision = 1;

        // Order 1 (liveness): stale PMUS book visited FIRST must NOT expire fresh PMUS sibling.
        let mut idx_sf = inputs::Index::default();
        idx_sf.begin(|_| None, &delta, at);
        let mut seen_stale = None;
        let stale_res = idx_sf.check(("polymarket-us", &stale_key), &books, true, true, true, |obs| {
            seen_stale = obs;
            check_window(obs.expect("stale obs")).map(|()| 0)
        });
        assert!(stale_res.is_err(), "stale unsequenced PMUS book must expire");
        assert_eq!(seen_stale, Some(1));

        let mut seen_fresh = None;
        let fresh_res = idx_sf.check(("polymarket-us", &fresh_key), &books, true, true, true, |obs| {
            seen_fresh = obs;
            check_window(obs.expect("fresh obs")).map(|()| 1)
        });
        assert_eq!(fresh_res, Ok(1), "fresh unsequenced PMUS book must NOT inherit stale sibling clock");
        assert_eq!(seen_fresh, Some(fresh_ns));

        // Order 2 (soundness): fresh PMUS book visited FIRST must NOT admit stale PMUS sibling.
        let mut idx_fs = inputs::Index::default();
        idx_fs.begin(|_| None, &delta, at);
        let mut seen_fresh_2 = None;
        assert_eq!(
            idx_fs.check(("polymarket-us", &fresh_key), &books, true, true, true, |obs| {
                seen_fresh_2 = obs;
                check_window(obs.expect("fresh obs")).map(|()| 0)
            }),
            Ok(0)
        );
        assert_eq!(seen_fresh_2, Some(fresh_ns));
        let mut seen_stale_2 = None;
        let stale_res_2 = idx_fs.check(("polymarket-us", &stale_key), &books, true, true, true, |obs| {
            seen_stale_2 = obs;
            check_window(obs.expect("stale obs")).map(|()| 1)
        });
        assert!(stale_res_2.is_err(), "stale unsequenced PMUS book must NOT inherit fresh sibling clock");
        assert_eq!(seen_stale_2, Some(1));

        // Sequenced socket: quiet and busy Kalshi siblings DO share one cached socket clock (1 read).
        let mut idx_seq = inputs::Index::default();
        idx_seq.begin(|_| None, &delta, at);
        assert_eq!(
            idx_seq.check(("kalshi", &quiet_key), &books, true, true, true, |obs| {
                assert_eq!(obs, Some(fresh_ns));
                check_window(obs.expect("seq obs")).map(|()| 0)
            }),
            Ok(0)
        );
        assert_eq!(
            idx_seq.check(("kalshi", &busy_key), &books, true, true, true, |obs| {
                assert_eq!(obs, Some(fresh_ns));
                check_window(obs.expect("seq obs")).map(|()| 1)
            }),
            Ok(1)
        );
        assert_eq!(idx_seq.reads, 1, "sequenced siblings share a single socket clock read");
    }

    #[test]
    fn search_lifetime_starts_at_the_read_and_replay_has_no_timer() {
        let mut times = InputTimes::at(&Folded::default());
        let read = Instant::now();
        let issued = 2_000_000_000u64;
        // Without an explicit economic/caller cap (`cap == 0`), never impose the arbitrary 5 s
        // wall-clock kill-switch on Round 1, even when `times.latest` or `cancel` is set.
        assert_eq!(times.search_expiry(Some(read), issued, false, 0).unwrap(), None);
        assert_eq!(times.search_expiry(Some(read), issued, true, 0).unwrap(), None);
        times.latest = Some(issued + 1);
        assert_eq!(times.search_expiry(Some(read), issued, false, 0).unwrap(), None);
        assert_eq!(times.search_expiry(Some(read), issued, true, 0).unwrap(), None);
        // An explicit economic/caller cap (`cap > 0`) still bounds search lifetime exactly.
        assert_eq!(
            times.search_expiry(Some(read), issued, false, issued + 1).unwrap(),
            Some(read + Duration::from_nanos(1))
        );
        assert_eq!(times.search_expiry(Some(read), issued, true, issued).unwrap(), Some(read));
        assert_eq!(times.search_expiry(None, issued, true, issued).unwrap(), None);
    }

    #[test]
    fn authorization_binds_column_zero_payload_and_original_evidence_clock() {
        let listing = Agreement::of(Name::of(b"polymarket-us market", b"pmus-deadline-test"));
        let mut reqs = vec![
            OrderRequest {
                client_order_id: "ioc-1".into(),
                origin: "polymarket-us".into(),
                account: None,
                act: Act::Enter {
                    listing: listing.clone(),
                    intent: OrderIntent::SellLong,
                    quantity: Q::from_u64(10),
                    limit: Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(2).unwrap()),
                    immediate: true,
                    post_only: false,
                },
                deadline_monotonic_ns: 0,
                decision: None,
                guards: Vec::new(),
                contingent: None,
                semantic: None,
            },
            OrderRequest {
                client_order_id: "rest-1".into(),
                origin: "kalshi".into(),
                account: None,
                act: Act::Enter {
                    listing,
                    intent: OrderIntent::BuyLong,
                    quantity: Q::from_u64(10),
                    limit: Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(50).unwrap()),
                    immediate: false,
                    post_only: true,
                },
                deadline_monotonic_ns: 0,
                decision: None,
                guards: Vec::new(),
                contingent: None,
                semantic: None,
            },
        ];
        assert!(authorize_requests(&mut reqs, |_| Ok(1)).is_err());
        for r in &mut reqs {
            r.decision = Some(DecisionRef {
                menu: [1; 32],
                chain: [2; 32],
                cut: 42,
                alternative: 0,
            });
        }
        let mut forged = reqs.clone();
        forged[0].account = Some("other".into());
        let a = authorize_requests(&mut reqs, |_| Ok(1)).unwrap();
        let b = authorize_requests(&mut forged, |_| Ok(1)).unwrap();
        assert_ne!(a[0]["request_sha256"], b[0]["request_sha256"]);
        assert_eq!(a[0]["alternative"], 0);
        assert_eq!(a[0]["expires_monotonic_ns"], u64::MAX);
        assert_eq!(reqs[1].deadline_monotonic_ns, u64::MAX);
        let later = authorize_requests(&mut reqs, |_| Ok(2)).unwrap();
        assert_eq!(later, a);

        // Guarded orders (carrying live `SemanticGuard` or `QuoteGuard` checked in capture) are
        // not artificially truncated to 2s/5s, while still honoring any tighter economic deadline.
        let mut guarded = reqs.clone();
        guarded[0].deadline_monotonic_ns = 0;
        guarded[0].semantic = Some(view::SemanticGuard {
            declarations: Vec::new(),
            open_listings: Vec::new(),
            sources: Vec::new(),
            valid_until_ns: Some(9_000_000_000),
            sem_gens: Vec::new(),
        });
        guarded[1].deadline_monotonic_ns = 12_000_000_000;
        guarded[1].semantic = guarded[0].semantic.clone();
        let g = authorize_requests(&mut guarded, |_| Ok(1)).unwrap();
        assert_eq!(g[0]["expires_monotonic_ns"], u64::MAX);
        assert_eq!(guarded[1].deadline_monotonic_ns, 12_000_000_000);
    }

    #[test]
    fn bleeding_sleeve_halts_via_live_fills_and_settlements_and_replays_identically() {
        use exact::name::Asset;
        use exact::unit::{Denominator, Dimension, UnitSpec};
        use view::{Event, Stamp, Transition};

        let make_outcome = |cut: u64, events: Vec<Event>| intake::FoldOutcome {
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
        };

        let run_trace = || -> Result<(Tally, [u8; 32]), String> {
            let mut tally = Tally::reconstruct(desk::tapes_bodies(Vec::new()))?;
            let mut folded = Folded::default();
            let usd = Asset::of(Name::of(b"asset", b"USD"));
            let receipt = intake::bus::Receipt::OrderOutcome;
            let owner = intake::execution::PolicyOwner { tape: [1; 32], epoch: 0, run: 1 };
            let mut cursor = intake::execution::PolicyCursor::new(owner.clone());
            let began = intake::bus::Receipt::Began {
                run_id: owner.run, monotonic_clock: "test".into(), binary_sha256: [1; 32],
            };
            let first = make_outcome(0, vec![]);
            folded.view.advance(first.cut, first.stamp);
            tally.step(&began, &folded, &first)?;
            // Feed 38 LipQuoting orders that each get filled at $0.50 and settle at $0
            // (`-0.50` unit-notional return each), halting LipQuoting via the mixture test.
            for i in 0..38u64 {
                let listing = Agreement::of(Name::of(
                    b"polymarket-us market",
                    format!("bleed-lip-{i}").as_bytes(),
                ));
                let cid = format!("lip-cid-{i}");
                let oid = format!("lip-oid-{i}");
                let order = SleeveOrderRecord {
                    client_order_id: cid.clone(),
                    sleeve: Sleeve::LipQuoting,
                    account: "acct".into(),
                    origin: "polymarket-us".into(),
                    listing: scoped_key(listing.id()),
                    is_short_leg: false,
                    is_buy: true,
                    complement_scale: Some(1.0),
                    remaining_qty: 10.0,
                    limit: 0.50,
                    predicted_return: 0.05,
                };
                let cut = 1 + i * 5;
                let payload = json!({
                    "cut": cut, "orders": [cid], "order_attribution": [order],
                    "issuance": Issuance { cursor: cursor.clone(), content: [1; 32] },
                    "acts": [{"column": 0, "kind":"PassiveQuote"}],
                    "authorizations": [{"alternative":0, "client_order_id":cid, "pin":[order.origin, order.listing]}]
                }).to_string().into_bytes();
                let digest = tape::blob::sha256_bytes(&payload);
                let policy = intake::bus::Receipt::of(&Record::EconomicDecision {
                    cut: tape::record::Seq(cut),
                    schema: ECONOMIC_INLINE_SCHEMA,
                    payload,
                });
                let publication = make_outcome(cut, vec![]);
                folded.view.record_decision_receipt(cut, cut);
                folded.view.advance(cut, publication.stamp);
                tally.step(&policy, &folded, &publication)?;
                let grant = intake::execution::GrantReady {
                    binding: intake::execution::PolicyBinding::successor(&owner, cursor.policy(), digest)?,
                    seq: cut, through: cut + 1, orders: 1,
                    ready: vec![cid.clone()], failed: BTreeMap::new(),
                };
                cursor.commit(cut, digest, false)?;
                let activation = make_outcome(cut + 1, vec![]);
                folded.view.advance(activation.cut, activation.stamp);
                tally.step(&intake::bus::Receipt::of(&grant.activation()?), &folded, &activation)?;
                assert!(tally.sleeves.pending_orders.is_empty());
                let submitted = Event::OrderSubmitted {
                    origin: "polymarket-us".into(),
                    account: "acct".into(),
                    asset: usd.clone(),
                    client_order_id: cid.clone(),
                    worst_debit: Q::from_u64(5),
                    worst_loss: Q::from_u64(5),
                    order_intent: Some(OrderIntent::BuyLong),
                    listing: Some(listing.clone()),
                    body_sha256: None,
                    body_bytes: 0,
                    governing_term_sources: Vec::new(),
                };
                let intent = make_outcome(cut + 2, vec![submitted]);
                folded.apply(intent.cut, intent.stamp, &intent.events[0]);
                tally.step(&intake::bus::Receipt::OrderIntent, &folded, &intent)?;
                assert_eq!(tally.sleeves.pending_orders.len(), 1);
                let buy_cut = cut + 3;
                let buy_events = vec![
                    Event::OrderState {
                        origin: "polymarket-us".into(),
                        account: "acct".into(),
                        asset: usd.clone(),
                        listing: listing.clone(),
                        order_id: oid.clone(),
                        client_order_id: cid,
                        side: Side::Buy,
                        intent: OrderIntent::BuyLong,
                        limit: Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(2).unwrap()),
                        qty: Q::from_u64(10),
                        filled: Some(Q::from_u64(10)),
                        terminal: true,
                        status: "filled".into(),
                    },
                    Event::Fill {
                        origin: "polymarket-us".into(),
                        account: "acct".into(),
                        asset: usd.clone(),
                        listing: listing.clone(),
                        order_id: oid,
                        trade_id: format!("bleed-fill-{i}"),
                        side: Side::Buy,
                        intent: OrderIntent::BuyLong,
                        price: Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(2).unwrap()),
                        qty: Q::from_u64(10),
                        fee: Q::zero(),
                    },
                ];
                let buy_step = make_outcome(buy_cut, buy_events);
                for ev in &buy_step.events {
                    folded.apply(buy_cut, buy_step.stamp, ev);
                }
                tally.step(&receipt, &folded, &buy_step)?;

                let settle_cut = cut + 4;
                let settle_ev = Event::Determination {
                    listing,
                    value: Q::zero(),
                    unit: UnitSpec::of(Dimension::Ratio, Denominator::One, PosQ::one()),
                    basis: None,
                    label: "no".into(),
                    preliminary: false,
                    stated_underlying: None,
                };
                let settle_step = make_outcome(settle_cut, vec![settle_ev]);
                for ev in &settle_step.events {
                    folded.apply(settle_cut, settle_step.stamp, ev);
                }
                tally.step(&receipt, &folded, &settle_step)?;
            }
            let digest = tally.evidence()?.digest;
            Ok((tally, digest))
        };

        let (t1, d1) = run_trace().expect("run 1");
        let (t2, d2) = run_trace().expect("run 2 (replay)");
        assert_eq!(d1, d2, "replay evidence digest must match byte-for-byte");
        // Sustained losses suspend the exposed hypothesis, not certified surplus.
        assert!(!t1.sleeves.is_active(Sleeve::LipQuoting));
        assert_eq!(t1.sleeves.sleeves[&Sleeve::LipQuoting].trials, 38);
        assert!(t1.sleeves.is_active(Sleeve::CertifiedSurplus));
        assert!(t1.sleeves.open_lots.is_empty());

        // SeedEvidence persists the halted sleeve state across restarts and rejects tampering!
        let path = scratch("sleeve-halt").with_extension("state.json");
        let seed = snapshot_seed_evidence(&t1, [1; 32]);
        save_seed_evidence(&path, &seed).expect("save seed");
        let loaded = load_seed_evidence(&path).expect("load seed");
        let mut t3 = Tally::reconstruct(desk::tapes_bodies(Vec::new())).unwrap();
        apply_seed_evidence(&mut t3, &loaded).expect("apply seed");
        assert!(!t3.sleeves.is_active(Sleeve::LipQuoting));
        assert_eq!(t3.sleeves.sleeves[&Sleeve::LipQuoting].trials, 38);
        assert_eq!(t3.sleeves.digest(), t2.sleeves.digest());
        let mut tampered = loaded;
        tampered
            .sleeves
            .sleeves
            .get_mut(&Sleeve::LipQuoting)
            .unwrap()
            .halted = false;
        assert!(apply_seed_evidence(&mut t3, &tampered).is_err());
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn island_partition_couplings_and_bankroll_projection_isolate_disjoint_venues() {
        use desk::outcome::credal::Law;
        use desk::outcome::Resolution;
        use desk::outcome::joint::LawBook;
        use desk::outcome::world::{BankrollState, PoolAccount};
        use exact::num::{PosMag, Sign};

        let usd = (b"currency".to_vec(), b"USD".to_vec());
        let q = |n: u64, d: u64| Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(d).unwrap());
        let bankroll = BankrollState::new(
            usd.clone(),
            vec![
                PoolAccount {
                    origin: "kalshi".into(),
                    account: "k-acct".into(),
                    asset: usd.clone(),
                    available_cash: q(2000, 100),
                    maintenance_floor: Q::zero(),
                    numeraire_rate: Q::one(),
                },
                PoolAccount {
                    origin: "polymarket-us".into(),
                    account: "p-acct".into(),
                    asset: usd.clone(),
                    available_cash: q(13100, 100),
                    maintenance_floor: Q::zero(),
                    numeraire_rate: Q::one(),
                },
                PoolAccount {
                    origin: "coinbase".into(),
                    account: "c-acct".into(),
                    asset: usd,
                    available_cash: q(21100, 100),
                    maintenance_floor: Q::zero(),
                    numeraire_rate: Q::one(),
                },
            ],
            Vec::new(),
            Vec::new(),
        )
        .expect("bankroll");

        // Bankroll projection isolates each island's pools and remaps working/holding indices.
        let pmus_set: BTreeSet<String> = ["polymarket-us".to_owned()].into_iter().collect();
        let (pmus_bank, _, _) = bankroll.project_origins(&pmus_set);
        assert_eq!(pmus_bank.pools.len(), 1);
        assert_eq!(pmus_bank.pools[0].origin, "polymarket-us");
        let listing = exact::name::Agreement::of(exact::name::Scoped::of(b"pmus", b"MKT-1"));
        let with_working = BankrollState::new(
            bankroll.numeraire.clone(),
            bankroll.pools.clone(),
            Vec::new(),
            vec![
                desk::outcome::world::WorkingOrder {
                    origin: "kalshi".into(),
                    account: "k-acct".into(),
                    client_order_id: "k-w".into(),
                    listing: listing.clone(),
                    intent: view::OrderIntent::BuyLong,
                    limit: q(50, 100),
                    remaining_qty: Q::one(),
                },
                desk::outcome::world::WorkingOrder {
                    origin: "polymarket-us".into(),
                    account: "p-acct".into(),
                    client_order_id: "p-w".into(),
                    listing,
                    intent: view::OrderIntent::BuyLong,
                    limit: q(50, 100),
                    remaining_qty: Q::one(),
                },
            ],
        )
        .expect("bankroll with working");
        let (pmus_w, _, w_map) = with_working.project_origins(&pmus_set);
        assert_eq!(pmus_w.working_orders.len(), 1);
        assert_eq!(pmus_w.working_orders[0].client_order_id, "p-w");
        assert_eq!(w_map.get(&1), Some(&0));
        assert!(!w_map.contains_key(&0));

        // Cross-venue Law::World couples kalshi + polymarket-us while leaving coinbase disjoint.
        let k_key = (b"kalshi".to_vec(), b"KXBTC-YES".to_vec());
        let p_key = (b"pmus".to_vec(), b"PM-BTC-YES".to_vec());
        let cross_law = Law::World {
            at: Arc::from([
                ("kalshi".to_owned(), k_key, Resolution::Determined(Q::one())),
                ("polymarket-us".to_owned(), p_key, Resolution::Determined(Q::one())),
            ]),
            lower: q(40, 100),
            upper: q(60, 100),
        };
        let book = LawBook::new(std::slice::from_ref(&cross_law), &[]);
        let couplings = book.cross_origin_couplings(&BTreeMap::new());
        assert_eq!(couplings, vec![vec!["kalshi".to_owned(), "polymarket-us".to_owned()]]);

        // LawBook::for_origins must exclude foreign-origin Law::World entries from disjoint islands.
        let pmus_only_law = Law::World {
            at: Arc::from([(
                "polymarket-us".to_owned(),
                (b"pmus".to_vec(), b"PM-SOLO".to_vec()),
                Resolution::Determined(Q::one()),
            )]),
            lower: q(50, 100),
            upper: q(60, 100),
        };
        let kalshi_only_law = Law::World {
            at: Arc::from([(
                "kalshi".to_owned(),
                (b"kalshi".to_vec(), b"KX-SOLO".to_vec()),
                Resolution::Determined(Q::one()),
            )]),
            lower: q(40, 100),
            upper: q(50, 100),
        };
        let both_laws = [pmus_only_law, kalshi_only_law];
        let kalshi_book = LawBook::new(&both_laws, &[])
            .for_origins(["kalshi".to_owned()].into_iter().collect());
        assert_eq!(kalshi_book.settlement().count(), 1);
        let coinbase_book = LawBook::new(&both_laws, &[])
            .for_origins(["coinbase".to_owned()].into_iter().collect());
        assert_eq!(coinbase_book.settlement().count(), 0);

        // Union-Find merges kalshi+polymarket-us into one canonical scope key and keeps coinbase separate.
        let names = ["coinbase", "kalshi", "polymarket-us"];
        let mut parent = vec![0usize, 1, 2];
        union_roots(&mut parent, 1, 2);
        let mut groups: BTreeMap<usize, BTreeSet<&str>> = BTreeMap::new();
        for (idx, name) in names.iter().enumerate() {
            groups.entry(find_root(&mut parent, idx)).or_default().insert(*name);
        }
        let keys: BTreeSet<String> = groups
            .values()
            .map(|origins| intake::execution::scope_key_from_origins(origins.iter().copied()))
            .collect();
        assert_eq!(
            keys,
            ["coinbase".to_owned(), "kalshi+polymarket-us".to_owned()]
                .into_iter()
                .collect()
        );
    }

    #[test]
    fn incremental_semantic_ledger_snap_matches_cold_across_declaration_parent_and_source_updates() {
        use view::Event;
        let mut folded = Folded::default();
        let q = |n: u64, d: u64| {
            Q::from_u64_ratio(
                exact::num::Sign::Pos,
                n,
                exact::num::PosMag::from_u64(d).expect("positive denominator"),
            )
        };
        let stamp = |cut: u64| view::Stamp {
            wall_ns: 1_700_000_000_000_000_000 + cut * 1_000_000_000,
            monotonic_ns: 1_000_000_000 + cut * 1_000_000_000,
        };
        let parent = Agreement::of(Name::of(b"kalshi event", b"EV-1"));
        let listing = Agreement::of(Name::of(b"kalshi market", b"MK-1"));
        let src = exact::name::Source::of(Name::of(b"source", b"RULE-1"));
        let param_str = |k: &[u8], v: &[u8]| exact::schema::Param {
            quantity: exact::name::Quantity::of(Name::of(b"parameter", k)),
            value: exact::schema::ParamValue::Inline {
                source: src.clone(),
                text: exact::text::Text::from_bytes(v),
            },
        };
        let parent_param = exact::schema::Param {
            quantity: exact::name::Quantity::of(Name::of(b"parameter", b"parent")),
            value: exact::schema::ParamValue::Agreement {
                agreement: parent.clone(),
            },
        };
        folded.apply(
            1,
            stamp(1),
            &Event::AgreementTerms {
                agreement: parent.clone(),
                params: vec![param_str(b"title", b"v1")],
            },
        );
        folded.apply(
            2,
            stamp(2),
            &Event::ListingDeclared {
                listing: listing.clone(),
                constituting_source: src.clone(),
                params: vec![parent_param.clone(), param_str(b"rules_primary", b"v1")],
                legs: Vec::new(),
            },
        );
        folded.apply(
            3,
            stamp(3),
            &Event::SourceServed {
                source: src.clone(),
                digest: exact::schema::Digest::from_bytes(&[0x11; 32]).expect("32 bytes"),
                version_tag: None,
                published_at: None,
                effective_at: None,
                supersedes: None,
                content_type: None,
                body: None,
                body_len: Some(10),
                body_stored: true,
            },
        );
        folded.apply(
            4,
            stamp(4),
            &Event::BookSnapshot {
                origin: "kalshi".into(),
                stream_id: 1,
                listing: listing.clone(),
                extent: exact::schema::BookExtent::Full,
                bids: vec![exact::schema::BookLevel {
                    price: q(50, 100),
                    qty: Q::from_u64(10),
                }],
                asks: Vec::new(),
                sequence: Some(1),
            },
        );

        let mut folding = Folding::default();
        let snap1 = PricingSnapshot::of_market(&folded).expect("snap1");
        folding.update_semantic_snap(&folded, &snap1, folded.cut_u64(), stamp(4).wall_ns);
        let cold1 = build_semantic_ledger_snap(&folded, &snap1, stamp(4).wall_ns);
        assert_eq!(folding.semantic_snap.declared, cold1.declared);
        assert_eq!(folding.semantic_snap.ancestors, cold1.ancestors);
        assert_eq!(folding.semantic_snap.sources, cold1.sources);
        let ptr_before = Arc::clone(&folding.semantic_snap);

        // Unrelated cut advance with zero declaration/source/term changes preserves Arc::ptr_eq!
        folded.apply(
            5,
            stamp(5),
            &Event::ClockReading {
                authority: exact::name::Party::of(Name::of(b"clock", b"ntp")),
                server_utc: view::terms::utc_from_wall_ns(stamp(5).wall_ns),
                offset_ns: Some(0),
                uncertainty_ns: Some(1_000),
            },
        );
        let snap2 = PricingSnapshot::of_market(&folded).expect("snap2");
        folding.update_semantic_snap(&folded, &snap2, folded.cut_u64(), stamp(5).wall_ns);
        assert!(
            Arc::ptr_eq(&ptr_before, &folding.semantic_snap),
            "unchanged ledger cut must preserve SemanticLedgerSnap Arc without rebuilding"
        );

        // Mutate parent agreement, listing declaration, and source digest: incremental update
        // must match cold rebuild bit-for-bit on all three maps.
        folded.apply(
            6,
            stamp(6),
            &Event::AgreementTerms {
                agreement: parent,
                params: vec![param_str(b"title", b"v2")],
            },
        );
        folded.apply(
            7,
            stamp(7),
            &Event::ListingDeclared {
                listing: listing.clone(),
                constituting_source: src.clone(),
                params: vec![parent_param, param_str(b"rules_primary", b"v2")],
                legs: Vec::new(),
            },
        );
        folded.apply(
            8,
            stamp(8),
            &Event::SourceServed {
                source: src,
                digest: exact::schema::Digest::from_bytes(&[0x22; 32]).expect("32 bytes"),
                version_tag: None,
                published_at: None,
                effective_at: None,
                supersedes: None,
                content_type: None,
                body: None,
                body_len: Some(12),
                body_stored: true,
            },
        );
        let snap3 = PricingSnapshot::of_market(&folded).expect("snap3");
        let mut cache = SemanticSupportCache::default();
        let lowered = LoweredJointRelation::default();
        let held_guards = cache.build(&folding.semantic_snap, &lowered, 1, stamp(5).wall_ns);
        folding.update_semantic_snap(&folded, &snap3, folded.cut_u64(), stamp(8).wall_ns);
        let cold3 = build_semantic_ledger_snap(&folded, &snap3, stamp(8).wall_ns);
        assert_eq!(folding.semantic_snap.declared, cold3.declared);
        assert_eq!(folding.semantic_snap.ancestors, cold3.ancestors);
        assert_eq!(folding.semantic_snap.scheduled_close, cold3.scheduled_close);
        assert_eq!(folding.semantic_snap.term_boundaries, cold3.term_boundaries);
        assert_eq!(folding.semantic_snap.sources, cold3.sources);
        assert_ne!(folding.semantic_snap.declared, cold1.declared);
        assert_ne!(folding.semantic_snap.sources, cold1.sources);

        // Positive CoW witness: updating one listing while an async worker holds `held_guards`
        // shares >= 253 of 256 unaffected shards by pointer identity while keeping old vs new
        // per-leg `SemanticGuard` digests isolated and exact.
        let shared_shards = held_guards
            .ledger
            .declared
            .0
            .iter()
            .zip(&folding.semantic_snap.declared.0)
            .filter(|(a, b)| Arc::ptr_eq(a, b))
            .count();
        assert!(
            shared_shards >= SEMANTIC_SNAP_SHARDS - 3,
            "CoW shards must stay shared across unaffected keys (shared={shared_shards})"
        );
        let listing_key = view::scoped_key(listing.id());
        let g_old = held_guards
            .for_leg("kalshi", &listing_key)
            .expect("active old guard");
        let fresh_guards = cache.build(&folding.semantic_snap, &lowered, 1, stamp(8).wall_ns);
        let g_new = fresh_guards
            .for_leg("kalshi", &listing_key)
            .expect("active new guard");
        assert_eq!(g_old.open_listings, vec![listing_key.clone()]);
        assert_eq!(g_new.open_listings, vec![listing_key.clone()]);
        assert_eq!(g_old.declarations.len(), 2);
        assert_eq!(g_new.declarations.len(), 2);
        assert_ne!(g_old.declarations, g_new.declarations);
        assert!(SemanticGuards::empty().for_leg("kalshi", &listing_key).is_none());

        // Multi-origin witness: adding the same listing on a second origin must index that
        // origin's `ancestors`/`scheduled_close` even though `decl_key` is already in `declared`.
        folded.apply(
            9,
            stamp(9),
            &Event::BookSnapshot {
                origin: "polymarket-us".into(),
                stream_id: 1,
                listing: listing.clone(),
                extent: exact::schema::BookExtent::Full,
                bids: vec![exact::schema::BookLevel {
                    price: q(50, 100),
                    qty: Q::from_u64(5),
                }],
                asks: Vec::new(),
                sequence: Some(1),
            },
        );
        let snap4 = PricingSnapshot::of_market(&folded).expect("snap4");
        folding
            .semantic_dirty_slots
            .extend(folded.market.take_changed_slots());
        folding.update_semantic_snap(&folded, &snap4, folded.cut_u64(), stamp(9).wall_ns);
        let cold4 = build_semantic_ledger_snap(&folded, &snap4, stamp(9).wall_ns);
        assert_eq!(folding.semantic_snap.ancestors, cold4.ancestors);
        let multi_guards = cache.build(&folding.semantic_snap, &lowered, 1, stamp(9).wall_ns);
        let g_pmus = multi_guards
            .for_leg("polymarket-us", &listing_key)
            .expect("second origin guard");
        assert_eq!(g_pmus.declarations, g_new.declarations);
    }
}
