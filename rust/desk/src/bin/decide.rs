//! `decide`: the desk's decision process.
//!
//! `decide live --ring RING --tape TAPE --report FILE`
//! `decide shadow --tape TAPE --report FILE [--from RECORD] [--until RECORD]`
//! `decide replay --tape TAPE`
//!
//! A decision is a pure function of the tape up to its cut: the view there, System One's fold of
//! every event through it, the bus chain through it, and the desk's own decisions recorded before
//! it. At the cut it lowers System One (`reading::semantic::live::SystemOne::lowered`): its
//! certified factors are which joint resolutions claims admit (`Γ`) and which claims one scope
//! holds, and its credal factors are laws of `K` at the counts they rest on. On those it builds
//! every scope's menu of venue-legal acts on the funded pools (`desk::outcome::menu::Scoped`) and
//! the joint factored problem (`desk::outcome::joint`), and decides against holding. Every decision is recorded, holding included, as an `EconomicDecision` on the decision
//! lane; an act sends each of its orders on capture's submission socket, citing the decision by its
//! menu, its column, the chain and the cut.
//!
//! `live` follows capture's ring with its own replica, rebuilding it from the tape after a gap,
//! and decides at each cut it has caught up to. The path from the ring to its view applies each
//! step and nothing else. Everything counted beside the view (System One's fold, the orders
//! markout issues and labels, the fill and reward counts) runs on a thread of its own with its
//! own follower and replica, and hands over evidence when a decision wants it; every decision
//! records the cut its evidence was read at, the stretches the tally did not cover, and a digest
//! of the counts, which `replay` recounts from the tape and holds to the record. `shadow` folds a recorded tape and decides as often
//! as deciding takes, writing what it would have done to the report and sending nothing; with
//! `--from` it decides at no record before that one, and with `--until` it stops there. `replay`
//! re-runs the decision at every recorded decision's cut and holds its bytes to the record's.
//!
//! The rate of capital: a dollar locked forgoes what the bankroll compounds at. Each decision
//! records the bankroll's cash in the numeraire and the time; the rate at a cut is the realized
//! log growth per second since the first recorded decision, at its lower enclosure, and never below
//! zero. Every pool's flows are discounted at no less; a pool whose budget binds at the decision is
//! priced above it by the decision itself (`joint::decide_priced`), so the first decision already
//! weighs five minutes of lock against ninety days.

use desk::markout::{latency::Routes, Fold as Markout};
use desk::outcome::{
    credal::{source_risk, CredalSet},
    fills::Fills,
    joint::{decide_priced_bounded, orders, Decision, Joint, Priced, Source, Tier},
    menu::Scoped,
    observation::Head as ObservationHead,
    reward::Rewards,
    world::BankrollState,
    Leg,
};
use exact::{
    logarithm::log_interval,
    name::{Agreement, Scoped as Name},
    num::{PosMag, PosQ, Sign, Q},
    opt::Opt,
    schema::Side,
};
use intake::{
    bus::{Followed, Follower, Replica},
    order_wire::format_ratio,
    Fold as Intake,
};
use reading::outcome::Compiler;
use reading::semantic::{
    egraph::{LoweredClaim, LoweredJointRelation, LoweredReading},
    live::SystemOne,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, VecDeque},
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
    encoding::Encoded, scoped_key, Act, DecisionRef, Folded, GuardSource, Key,
    OrderRequest, QuoteGuard, View,
};

/// Match `capture`'s multi-threaded allocator so `decide live`'s 3 threads (Ring-Tip, Decider,
/// Tally) free across threads without glibc arena retention (~40% lower RSS on live tapes).
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

const USAGE: &str = "decide live --ring RING --tape TAPE --report FILE [--state FILE]\n\
                     decide shadow --tape TAPE --report FILE [--from RECORD] [--until RECORD] [--state FILE]\n\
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

/// What the desk's earlier decisions say of its capital: each established `(origin, account)`
/// pool's opening total numeraire equity (liquid cash + open-order reserves + held-position
/// principal basis) and the earliest time, so a second venue completing its opening walk,
/// cancelling resting working orders, or unwinding existing inventory back to cash never
/// registers as fake trading profit.
type AccountEquity = BTreeMap<(String, String), Q>;

#[derive(Clone, Default)]
struct Ledger {
    opening: AccountEquity,
    first_ns: Option<Q>,
}

fn account_equity(view: &View, bankroll: &BankrollState) -> AccountEquity {
    let mut eq: BTreeMap<(String, String), Q> = BTreeMap::new();
    let mut pool_rates: BTreeMap<(String, String, Key), Q> = BTreeMap::new();
    for pool in &bankroll.pools {
        pool_rates.insert(
            (pool.origin.clone(), pool.account.clone(), pool.asset.clone()),
            pool.numeraire_rate.clone(),
        );
        let cash = pool.available_cash.mul(&pool.numeraire_rate);
        // A funded account at zero is still present. Its opening capital remains
        // part of the comparison even when the last cent has left this account.
        let entry = eq
            .entry((pool.origin.clone(), pool.account.clone()))
            .or_insert_with(Q::zero);
        *entry = entry.add(&cash);
    }
    for ((origin, account, _), reserve) in view.open_reserves() {
        if !reserve.worst_debit.is_positive() {
            continue;
        }
        let asset_key = scoped_key(reserve.asset.id());
        if let Some(rate) = pool_rates.get(&(origin.clone(), account.clone(), asset_key)) {
            let reserved = reserve.worst_debit.mul(rate);
            if reserved.is_positive() {
                let entry = eq
                    .entry((origin.clone(), account.clone()))
                    .or_insert_with(Q::zero);
                *entry = entry.add(&reserved);
            }
        }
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
            if value.is_positive() {
                if let std::collections::btree_map::Entry::Vacant(e) =
                    self.opening.entry(key.clone())
                {
                    e.insert(value.clone());
                    added = true;
                }
            }
        }
        if added && self.first_ns.is_none() {
            self.first_ns = Some(at_ns.clone());
        }
    }

    /// The nonnegative capital charge per second from the growth of aggregate account equity.
    /// Only a complete comparison to the established accounts can raise the charge.
    fn rate(&self, equity: &AccountEquity, at_ns: &Q) -> Result<Q, String> {
        let Some(first_ns) = &self.first_ns else {
            return Ok(Q::zero());
        };
        let elapsed = at_ns.sub(first_ns);
        if !elapsed.is_positive() {
            return Ok(Q::zero());
        }
        if self.opening.keys().any(|key| !equity.contains_key(key)) {
            return Ok(Q::zero());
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
            return Ok(Q::zero());
        }
        let ratio = total_now.over(Sign::Pos, &positive(&baseline)?);
        if ratio.compare(&Q::one()) != exact::num::Cmp::Greater {
            return Ok(Q::zero());
        }
        // classified(wire_fact): enclosure terms of the realized growth's logarithm
        let Opt::Some { value } = log_interval(&ratio, 32) else {
            return Err("the bankroll's growth has no logarithm".into());
        };
        // classified(wire_fact): nanoseconds in a second
        let ns_per_sec = PosMag::from_u64(1_000_000_000).ok_or("ns")?;
        let seconds = elapsed.over(Sign::Pos, &PosQ::whole(ns_per_sec));
        Ok(value
            .lower
            .max(&Q::zero())
            .over(Sign::Pos, &positive(&seconds)?))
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

/// The exact quantity, limit and direction the optimizer priced.
fn order_entry(leg: &Leg) -> Result<Act, String> {
    let intent = leg.intent()?;
    Ok(Act::Enter {
        listing: Agreement::of(Name::of(&leg.listing.0, &leg.listing.1)),
        intent,
        quantity: leg.quantity.clone(),
        limit: leg.limit.clone(),
        immediate: leg.mode.immediate(),
        post_only: leg.mode.post_only,
    })
}

/// The digest of a cut's joint menu: every scope's menu, in order, at its chain and cut.
fn menu_digest(scoped: &Scoped) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"semarb:joint-menu:v1");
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

/// One batch of live System One events applied lazily at `at_cut` (`at_cut >= to`) so
/// `SystemOne` never blocks the ring-drain hot loop while preserving exact `decide replay` parity.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct S1Batch {
    from: u64,
    to: u64,
    at_cut: u64,
}

/// One lazy chunk of `SystemOne` view-resume listings/determinations drained after a gap at
/// `gap_to`, applied against `view` at `at_cut`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct S1ResumeBatch {
    gap_to: u64,
    count: u64,
    at_cut: u64,
}

/// Persisted empirical `fills` + `rewards` state carried across restarts and releases so a
/// fresh tape starts warm with real observed arrival-fill and retention counts while keeping
/// exact SHA-256 provenance (`evidence.seed`) for deterministic `decide replay`.
#[derive(Clone, Serialize, Deserialize)]
struct SeedFillCount {
    first: u64,
    labels: u64,
    whole: u64,
    paid_labels: u64,
    paid_whole: u64,
    unpaid_labels: u64,
    unpaid_whole: u64,
    least: String,
}

#[derive(Clone, Serialize, Deserialize)]
struct SeedEvidence {
    schema: u32,
    source_cut: u64,
    fills: Vec<(desk::outcome::fills::Kind, SeedFillCount)>,
    rewards: Vec<(desk::outcome::reward::Kind, desk::outcome::reward::Count)>,
    digest: String,
}

fn parse_ratio(s: &str) -> Result<Q, String> {
    let trimmed = s.trim();
    if trimmed == "0" {
        return Ok(Q::zero());
    }
    let (sign, rest) = match trimmed.as_bytes().first() {
        Some(b'-') => (Sign::Neg, &trimmed[1..]),
        Some(_) | None => (Sign::Pos, trimmed),
    };
    let (num_s, den_s) = match rest.split_once('/') {
        Some((n, d)) => (n, d),
        None => (rest, "1"),
    };
    let num: u128 = num_s
        .parse()
        .map_err(|e| format!("invalid rational numerator {s:?}: {e}"))?;
    let den: u128 = den_s
        .parse()
        .map_err(|e| format!("invalid rational denominator {s:?}: {e}"))?;
    let Some(den_pos) = PosMag::from_mag(exact::num::Mag::from_u128(den)) else {
        return Err(format!("zero rational denominator in {s:?}"));
    };
    if num == 0 {
        return Ok(Q::zero());
    }
    Ok(Q::from_ratio(sign, exact::num::Mag::from_u128(num), den_pos))
}

fn seed_digest(
    fills: &[(desk::outcome::fills::Kind, SeedFillCount)],
    rewards: &[(desk::outcome::reward::Kind, desk::outcome::reward::Count)],
) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"semarb:seed-evidence:v1");
    for (k, c) in fills {
        h.update(format!("{k:?}").as_bytes());
        h.update(c.first.to_le_bytes());
        h.update(c.labels.to_le_bytes());
        h.update(c.whole.to_le_bytes());
        h.update(c.paid_labels.to_le_bytes());
        h.update(c.paid_whole.to_le_bytes());
        h.update(c.unpaid_labels.to_le_bytes());
        h.update(c.unpaid_whole.to_le_bytes());
        h.update(c.least.as_bytes());
    }
    for (k, c) in rewards {
        h.update(format!("{k:?}").as_bytes());
        h.update(c.first.to_le_bytes());
        h.update(c.windows.to_le_bytes());
        h.update(c.filled.to_le_bytes());
        h.update(c.retained.to_le_bytes());
    }
    h.finalize().into()
}

fn snapshot_seed_evidence(tally: &Tally) -> SeedEvidence {
    let fills: Vec<(desk::outcome::fills::Kind, SeedFillCount)> = tally
        .fills
        .kinds
        .iter()
        .map(|(k, c)| {
            (
                k.clone(),
                SeedFillCount {
                    first: c.first,
                    labels: c.labels,
                    whole: c.whole,
                    paid_labels: c.paid_labels,
                    paid_whole: c.paid_whole,
                    unpaid_labels: c.unpaid_labels,
                    unpaid_whole: c.unpaid_whole,
                    least: format_ratio(&c.least),
                },
            )
        })
        .collect();
    let rewards: Vec<(desk::outcome::reward::Kind, desk::outcome::reward::Count)> = tally
        .rewards
        .kinds
        .iter()
        .map(|(k, c)| (k.clone(), c.clone()))
        .collect();
    let digest = hex(&seed_digest(&fills, &rewards));
    SeedEvidence {
        schema: 1,
        source_cut: tally.cut,
        fills,
        rewards,
        digest,
    }
}

fn load_seed_evidence(path: &Path) -> Result<SeedEvidence, String> {
    let bytes = std::fs::read(path).map_err(|e| format!("read seed {}: {e}", path.display()))?;
    let seed: SeedEvidence =
        serde_json::from_slice(&bytes).map_err(|e| format!("parse seed {}: {e}", path.display()))?;
    if seed.schema != 1 {
        return Err(format!("unsupported seed schema {}", seed.schema));
    }
    let expected = hex(&seed_digest(&seed.fills, &seed.rewards));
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
    let computed = seed_digest(&seed.fills, &seed.rewards);
    if hex(&computed) != seed.digest {
        return Err("seed evidence digest mismatch".into());
    }
    tally.fills.kinds.clear();
    for (k, c) in &seed.fills {
        tally.fills.kinds.insert(
            k.clone(),
            desk::outcome::fills::Count {
                first: c.first,
                labels: c.labels,
                whole: c.whole,
                paid_labels: c.paid_labels,
                paid_whole: c.paid_whole,
                unpaid_labels: c.unpaid_labels,
                unpaid_whole: c.unpaid_whole,
                least: parse_ratio(&c.least)?,
            },
        );
    }
    tally.rewards.kinds.clear();
    for (k, c) in &seed.rewards {
        tally.rewards.kinds.insert(k.clone(), c.clone());
    }
    tally.seed_digest = Some(computed);
    Ok(computed)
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
    std::fs::write(&tmp, &bytes).map_err(|e| format!("write seed tmp {}: {e}", tmp.display()))?;
    std::fs::rename(&tmp, path)
        .map_err(|e| format!("rename seed {} -> {}: {e}", tmp.display(), path.display()))
}

/// Borrowed view of `Evidence` so `live()` and `shadow()` decide with zero deep-clones of
/// `LoweredJointRelation` (40k+ factors), `Fills`, and `Rewards`.
struct EvidenceRef<'a> {
    cut: u64,
    gaps: &'a [(u64, u64)],
    s1_deferred_mode: bool,
    s1_deferred: &'a [S1Batch],
    s1_resume: &'a [S1ResumeBatch],
    seed_digest: Option<[u8; 32]>,
    lowered: &'a LoweredJointRelation,
    census: Value,
    obs: &'a ObservationHead,
    fills: &'a Fills,
    rewards: &'a Rewards,
    digest: [u8; 32],
}

impl Evidence {
    fn as_ref(&self) -> EvidenceRef<'_> {
        EvidenceRef {
            cut: self.cut,
            gaps: &self.gaps,
            s1_deferred_mode: self.s1_deferred_mode,
            s1_deferred: &self.s1_deferred,
            s1_resume: &self.s1_resume,
            seed_digest: self.seed_digest,
            lowered: &self.lowered,
            census: self.census.clone(),
            obs: &self.obs,
            fills: &self.fills,
            rewards: &self.rewards,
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
    search_budget: Option<Duration>,
    force_budget_hit: bool,
) -> Result<Option<Made>, String> {
    let cut = view.cut_u64();
    if evidence.cut > cut {
        return Err("evidence read past the decision's cut".into());
    }
    let (lowered, fills, rewards) = (evidence.lowered, evidence.fills, evidence.rewards);
    let now = view.current_utc().ok_or("the view has no clock")?;
    let at_ns = now.ticks_ns().to_q();
    let bankroll = BankrollState::from_view(view, compiler, numeraire())?;
    if bankroll.pools.is_empty() {
        return Ok(None);
    }
    let cash = bankroll.total_liquid_numeraire()?.to_q();
    let equity = account_equity(&view.view, &bankroll);
    let rate = ledger.rate(&equity, &at_ns)?;
    let mut rates = BTreeMap::new();
    for pool in &bankroll.pools {
        rates.insert((pool.origin.clone(), pool.asset.clone()), rate.clone());
    }
    let t0 = Instant::now();
    let anchors = rewards.anchors(view);
    let mut scoped = Scoped::from_view(view, compiler, lowered, chain, &bankroll, &anchors)?;
    let t1 = Instant::now();
    let menu = menu_digest(&scoped);
    // `K`: the observation head over published fixing series (CF Benchmarks, etc.), the second
    // source of the desk's risk (`source_risk(1)`).
    let mut obs = evidence.obs.clone();
    let (obs_laws, obs_refused) = obs.laws(lowered, &scoped, &now, kinds, view)?;
    for (reason, n) in obs_refused {
        *scoped.refusals.entry(reason).or_default() += n;
    }
    let obs_law_count = obs_laws.laws.len();
    // `K`: System One's credal factors at their counts, the third source (`source_risk(2)`).
    let (credal, refused) = CredalSet::from_system_one(lowered, &source_risk(2), kinds)?;
    for (reason, n) in refused {
        *scoped.refusals.entry(reason).or_default() += n;
    }
    // The counted fill laws (marginal arrival floors + settlement-conditioned joint `(filled,
    // paid)` adverse-selection laws combining `obs_laws`), the fourth source (`source_risk(3)`).
    let (fill_laws, refused) = fills.laws(view, &scoped, &source_risk(3), &obs_laws)?;
    for (reason, n) in refused {
        *scoped.refusals.entry(reason).or_default() += n;
    }
    let fill_law_count = fill_laws.laws.len();
    let credal = credal.with(obs_laws).with(fill_laws);
    // What venues pay resting quotes at their programs' anchors, the fifth source (`source_risk(4)`).
    let (reward_laws, refused) = rewards.laws(view, &scoped, &source_risk(4))?;
    for (reason, n) in refused {
        *scoped.refusals.entry(reason).or_default() += n;
    }
    for (reason, n) in rewards.refusal_counts() {
        *scoped.refusals.entry(reason).or_default() += n;
    }
    let reward_law_count = reward_laws.laws.len();
    let credal = credal.with(reward_laws);
    let t1b = Instant::now();
    let Priced {
        joint,
        decision,
        rates: priced,
        searches,
    } = decide_priced_bounded(
        &scoped,
        &bankroll,
        &credal,
        &rates,
        search_budget,
        force_budget_hit,
    )?;
    let t2 = Instant::now();
    let t3 = t2;
    let timing = json!({
        "menus": (t1 - t0).as_secs_f64(),
        "credal": (t1b - t1).as_secs_f64(),
        "searches": (t2 - t1b).as_secs_f64(),
        "decide": (t3 - t2).as_secs_f64(),
        "columns": joint.columns.len(),
        "scopes_kept": joint.problem.domain.scopes.len(),
        "menu_stages": scoped.timing,
    });
    let requests = requests(
        &joint,
        &decision,
        &bankroll,
        lowered,
        &obs,
        &now,
        menu,
        chain,
        cut,
        deadline_monotonic_ns,
    )?;
    let mut record = record(&joint, &decision, &scoped, menu, chain, cut, &cash, &at_ns, &rate, &requests);
    record["system_one"] = lowered_summary(&evidence.census, lowered, &credal);
    let mut ev_obj = json!({
        "cut": evidence.cut,
        "gaps": evidence.gaps,
        "counts": hex(&evidence.digest),
        "s1_mode": if evidence.s1_deferred_mode { "deferred" } else { "sync" },
        "s1_deferred": evidence.s1_deferred,
        "s1_resume": evidence.s1_resume,
        "seed": evidence.seed_digest.map(|d| hex(&d)),
    });
    if decision.timed_out {
        ev_obj["search_budget_hit"] = json!(true);
    }
    record["evidence"] = ev_obj;
    // The rate each pool's capital was priced at, where it is not the ledger's.
    let mut capital: BTreeMap<String, String> = BTreeMap::new();
    for ((origin, asset), at) in &priced {
        if at != &rate {
            capital.insert(
                format!("{origin} {}:{}", String::from_utf8_lossy(&asset.0), String::from_utf8_lossy(&asset.1)),
                ratio(at),
            );
        }
    }
    record["capital"] = json!({"searches": searches, "rates_per_second": capital});
    record["observation"] = json!({
        "series": obs.paths.len(),
        "laws": obs_law_count,
    });
    record["fill_laws"] = json!({
        "kinds_counted": fills.kinds.len(),
        "unmeasured_orders": fills.unmeasured,
        "laws": fill_law_count,
    });
    record["rewards"] = json!({
        "programs": rewards.programs(),
        "kinds_counted": rewards.kinds.len(),
        "laws": reward_law_count,
    });
    Ok(Some(Made {
        record,
        requests,
        equity,
        at_ns,
        timing,
    }))
}

fn utc_ms(at: &exact::instant::UtcInstant) -> Option<i64> {
    match at.ticks_ns() {
        exact::num::Int::Zero => Some(0),
        exact::num::Int::Of { sign, mag } => {
            let m = mag.as_mag();
            // classified(wire_fact): i128 holds two 64-bit limbs (limb index 2 must be zero)
            let high_limb = 2usize;
            if m.limb_at(high_limb) != 0 {
                return None;
            }
            // classified(wire_fact): 64-bit limb shift in exact::num::Mag
            let limb_bits = 64u32;
            let raw = u128::from(m.limb_at(0)) | (u128::from(m.limb_at(1)) << limb_bits);
            let Ok(ns) = i128::try_from(raw) else {
                return None;
            };
            let signed = match sign {
                Sign::Pos => ns,
                Sign::Neg => -ns,
            };
            // classified(wire_fact): nanoseconds in a millisecond
            let ns_per_ms = 1_000_000i128;
            let Ok(ms) = i64::try_from(signed.div_euclid(ns_per_ms)) else {
                return None;
            };
            Some(ms)
        }
    }
}

/// Extract simple binary threshold `(strike, yes_above)` from a lowered claim when its compiled
/// program compares the fixing against one fixed threshold slot.
fn binary_fixing_strike(claim: &LoweredClaim) -> Option<(Q, bool)> {
    let strike = claim.fixed.values().next()?.clone();
    let p = claim.programs.first()?;
    let eval = |x: &Q| -> Option<bool> {
        let mut facts = claim.fixed.clone();
        facts.insert(
            reading::semantic::determination::port_name(
                reading::semantic::determination::Port::Stated,
            ),
            x.clone(),
        );
        let mut sum = Q::zero();
        for f in &p.flows {
            if let Ok(Some(v)) = (reading::formula::Statement::Award {
                when: f.when.clone(),
                amount: f.amount.clone(),
            })
            .evaluate(&facts)
            {
                sum = sum.add(&v);
            }
        }
        Some(sum.is_positive())
    };
    let below = eval(&strike.sub(&Q::one()))?;
    let above = eval(&strike.add(&Q::one()))?;
    match (below, above) {
        (false, true) => Some((strike, true)),
        (true, false) => Some((strike, false)),
        (false, false) | (true, true) => None,
    }
}

/// Fast-path cancel guards for one resting order:
/// 1. Own-book adverse-move & retirement/halt guard (`GuardSource::Book`): cancels a resting buy
///    if `best_bid < limit` or a resting sell if `best_ask > limit`, or if the book retires/halts.
/// 2. Upstream fixing stream guard (`GuardSource::Stream`): whenever System One identifies a
///    fixing series and binary threshold for this claim, computes the exact break-even 1 Hz stream
///    crossing `S_break = (n_window * boundary - observed_sum) / n_unobserved` from the live
///    trailing-mean window and guards the adverse side directly on `Event::StreamTick`.
fn quote_guards_for_leg(
    leg: &desk::outcome::Leg,
    lowered: &LoweredJointRelation,
    obs: &ObservationHead,
    now: &exact::instant::UtcInstant,
) -> Vec<QuoteGuard> {
    if leg.mode.immediate() {
        return Vec::new();
    }
    let listing = Agreement::of(Name::of(&leg.listing.0, &leg.listing.1));
    let (low, high) = match leg.side {
        Side::Buy => (Some(leg.limit.clone()), None),
        Side::Sell => (None, Some(leg.limit.clone())),
    };
    let mut guards = vec![QuoteGuard {
        source: GuardSource::Book {
            origin: leg.origin.clone(),
            listing,
        },
        low,
        high,
    }];
    let Some(claim) = lowered
        .claims
        .iter()
        .find(|c| desk::outcome::menu::claim_key(&c.claim) == leg.listing)
    else {
        return guards;
    };
    let (Some(rf), Some((strike, yes_above))) =
        (&claim.observation_term, binary_fixing_strike(claim))
    else {
        return guards;
    };
    let Ok(program) = desk::outcome::observation::Program::of(&rf.fixing) else {
        return guards;
    };
    let series = desk::outcome::observation::Series::of_fixing(&rf.fixing);
    let Some(path) = obs.paths.get(&series) else {
        return guards;
    };
    let Some(at_ms) = utc_ms(now) else {
        return guards;
    };
    let Ok(law) = desk::outcome::observation::Law::at(&program, path, at_ms) else {
        return guards;
    };
    let n_unobserved = law.n_window - law.n_observed;
    if n_unobserved == 0 {
        return guards;
    }
    let (Ok(boundary), Some(nu_mag)) = (
        law.boundary(&strike, true),
        PosMag::from_u64(n_unobserved),
    ) else {
        return guards;
    };
    let mut obs_sum = Q::zero();
    for s in program.window() {
        if s <= at_ms {
            if let Some(v) = path.value(s) {
                obs_sum = obs_sum.add(v);
            }
        }
    }
    let needed = boundary.mul(&Q::from_u64(law.n_window)).sub(&obs_sum);
    let s_break = needed.over(Sign::Pos, &PosQ::whole(nu_mag));
    if s_break.is_positive() {
        let wants_high = (leg.side == Side::Buy) == yes_above;
        let (s_low, s_high) = if wants_high {
            (Some(s_break), None)
        } else {
            (None, Some(s_break))
        };
        guards.push(QuoteGuard {
            source: GuardSource::Stream {
                party: exact::name::Party::of(Name::of(
                    &series.publisher.0,
                    &series.publisher.1,
                )),
                quantity: exact::name::Quantity::of(Name::of(&series.publisher.1, &series.id)),
            },
            low: s_low,
            high: s_high,
        });
    }
    guards
}

#[allow(clippy::too_many_arguments)]
fn requests(
    joint: &Joint,
    decision: &Decision,
    bankroll: &BankrollState,
    lowered: &LoweredJointRelation,
    obs: &ObservationHead,
    now: &exact::instant::UtcInstant,
    menu: [u8; 32],
    chain: [u8; 32],
    cut: u64,
    deadline_monotonic_ns: u64,
) -> Result<Vec<OrderRequest>, String> {
    let (send, cancel) = orders(joint, decision)?;
    let account = |origin: &str, asset: &Key| {
        bankroll
            .pools
            .iter()
            .find(|p| p.origin == origin && &p.asset == asset)
            .map(|p| p.account.clone())
    };
    let id = |column: usize, leg: usize| {
        let mut h = Sha256::new();
        h.update(menu);
        h.update(column.to_le_bytes());
        h.update(leg.to_le_bytes());
        let digest: [u8; 32] = h.finalize().into();
        hex(&digest[..16])
    };
    let mut out = Vec::new();
    for (column, leg_index, leg) in send {
        let guards = quote_guards_for_leg(&leg, lowered, obs, now);
        out.push(OrderRequest {
            client_order_id: id(column, leg_index),
            origin: leg.origin.clone(),
            account: leg.account.clone().or(account(&leg.origin, &leg.funding_asset()?)),
            act: order_entry(&leg)?,
            deadline_monotonic_ns,
            decision: Some(DecisionRef {
                menu,
                alternative: u64::try_from(column).map_err(|_| "column index")?,
                chain,
                cut,
            }),
            guards,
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
        });
    }
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn record(
    joint: &Joint,
    decision: &Decision,
    scoped: &Scoped,
    menu: [u8; 32],
    chain: [u8; 32],
    cut: u64,
    cash: &Q,
    at_ns: &Q,
    rate: &Q,
    requests: &[OrderRequest],
) -> Value {
    let tier = match decision.tier {
        None => Value::Null,
        Some(Tier::CertifiedSurplus) => json!("certified_surplus"),
        Some(Tier::CredalGrowth) => json!("credal_growth"),
    };
    let mut columns = Vec::new();
    for (c, (column, units)) in joint.columns.iter().zip(&decision.units).enumerate() {
        if *units == column.hold {
            continue;
        }
        let source = match &column.source {
            Source::Menu { scope, alternative } => {
                json!({"menu": hex(&scoped.menus[*scope].id), "alternative": alternative})
            }
            Source::Working { scope, order } => json!({"menu": hex(&scoped.menus[*scope].id), "working": order}),
        };
        columns.push(json!({
            "column": c,
            "kind": format!("{:?}", column.kind),
            "source": source,
            "units": ratio(units),
            "hold": ratio(&column.hold),
        }));
    }
    let refusals: BTreeMap<&String, &u64> = decision.refusals.iter().collect();
    json!({
        "cut": cut,
        "chain": hex(&chain),
        "menu": hex(&menu),
        "at_ns": ratio(at_ns),
        "cash": ratio(cash),
        "rate_per_second": ratio(rate),
        "tier": tier,
        "chosen": decision.chosen.as_ref().map(|w| json!({"lower": ratio(&w.lower.lower), "upper": ratio(&w.upper)})),
        "holding": decision.holding.as_ref().map(|w| json!({"lower": ratio(&w.lower.lower), "upper": ratio(&w.upper)})),
        "precision": ratio(&joint.precision),
        "scopes": scoped.menus.len(),
        "columns_total": joint.columns.len(),
        "credal_rows": joint.problem.domain.bounds.len(),
        "generated": decision.generated,
        "rounds": decision.rounds,
        "acts": columns,
        "orders": requests.iter().map(|r| r.client_order_id.clone()).collect::<Vec<_>>(),
        "refusals": refusals,
    })
}

/// What System One stated at the cut, as the decision used it: its claims and readings, its
/// factors in `Γ` and `K`, the laws `K` took from them, its walls, and every observation it
/// lowered to no factor, by why.
fn lowered_summary(census: &Value, lowered: &LoweredJointRelation, credal: &CredalSet) -> Value {
    let rows = |factors: &[reading::semantic::egraph::JointFactor]| -> usize {
        factors
            .iter()
            .map(|f| match &f.allowed {
                reading::semantic::egraph::Allowed::Rows(rows) => rows.len(),
                reading::semantic::egraph::Allowed::Function { .. } => 0,
            })
            .sum()
    };
    let competing = lowered
        .claims
        .iter()
        .filter(|c| matches!(c.reading, reading::semantic::egraph::LoweredReading::Competing { .. }))
        .count();
    let mut unlowered: BTreeMap<String, u64> = BTreeMap::new();
    for (_, why) in &lowered.unlowered {
        *unlowered.entry(format!("{why:?}")).or_default() += 1;
    }
    json!({
        "claims": lowered.claims.len(),
        "competing_readings": competing,
        "factors": lowered.factors.len(),
        "credal_factors": lowered.credal_factors.len(),
        "credal_laws": credal.laws.len(),
        "walls": lowered.walls.len(),
        "credal_walls": lowered.credal_walls.len(),
        "unlowered": unlowered,
        "factor_rows": rows(&lowered.factors),
        "credal_factor_rows": rows(&lowered.credal_factors),
        "census": census,
    })
}

/// What a decision takes from everything but the view at its cut: System One's lowered relation
/// and the counts of fills and rewards, as they stood at `cut` (the next record then), with the
/// stretches of the tape they do not cover. A decision is a pure function of the view at its
/// own cut and of this; this is a pure function of the tape through `cut` and the gaps.
struct Evidence {
    cut: u64,
    /// Stretches of records `[from, to)` the tally did not take: it resumed at `to` from the
    /// view as it stood there.
    gaps: Vec<(u64, u64)>,
    s1_deferred_mode: bool,
    s1_deferred: Vec<S1Batch>,
    s1_resume: Vec<S1ResumeBatch>,
    seed_digest: Option<[u8; 32]>,
    lowered: LoweredJointRelation,
    census: Value,
    obs: ObservationHead,
    fills: Fills,
    rewards: Rewards,
    /// The digest of the counts, which a replay's own count must equal.
    digest: [u8; 32],
}

/// Compact representation of a `SystemOne`-relevant event so `s1_queue` never clones large
/// `ListingDeclared.params` / `AgreementTerms.params` payloads during 69k-listing catalog bursts.
enum S1Item {
    Listing(Agreement),
    Agreement(Agreement),
    Determination(Agreement),
    Source(exact::name::Source, exact::schema::Digest),
    StreamTick(Box<view::Event>),
}

impl S1Item {
    fn from_event(event: &view::Event) -> Option<Self> {
        match event {
            view::Event::ListingDeclared { listing, .. } => Some(Self::Listing(listing.clone())),
            view::Event::AgreementTerms { agreement, .. } => {
                Some(Self::Agreement(agreement.clone()))
            }
            view::Event::Determination { listing, .. }
            | view::Event::SettlementFinalized { listing } => {
                Some(Self::Determination(listing.clone()))
            }
            view::Event::SourceServed { source, digest, .. } => {
                Some(Self::Source(source.clone(), digest.clone()))
            }
            view::Event::StreamTick { .. } => Some(Self::StreamTick(Box::new(event.clone()))),
            view::Event::AccountTerms { .. }
            | view::Event::AccountLifecycle { .. }
            | view::Event::VenueTermDeclared(_)
            | view::Event::BookSnapshot { .. }
            | view::Event::BookUpdates { .. }
            | view::Event::TradePrint { .. }
            | view::Event::RfqSignal { .. }
            | view::Event::OfficialRelease { .. }
            | view::Event::LifecycleSignal { .. }
            | view::Event::ClockReading { .. }
            | view::Event::BalanceAttested { .. }
            | view::Event::PositionAttested { .. }
            | view::Event::CashPosting { .. }
            | view::Event::Fill { .. }
            | view::Event::OrderState { .. }
            | view::Event::AccountSourceServed { .. }
            | view::Event::SourceUnavailable { .. }
            | view::Event::Maintenance { .. }
            | view::Event::WordStated { .. }
            | view::Event::OrderSubmitted { .. }
            | view::Event::OrderDispatched { .. }
            | view::Event::AccountEvidence { .. }
            | view::Event::PositionEvidence { .. }
            | view::Event::ForecastIssued { .. } => None,
        }
    }

    fn into_event(self) -> view::Event {
        match self {
            Self::Listing(listing) => view::Event::ListingDeclared {
                listing,
                constituting_source: exact::name::Source::of(Name::of(b"", b"")),
                params: Vec::new(),
                legs: Vec::new(),
            },
            Self::Agreement(agreement) => view::Event::AgreementTerms {
                agreement,
                params: Vec::new(),
            },
            Self::Determination(listing) => view::Event::SettlementFinalized { listing },
            Self::Source(source, digest) => view::Event::SourceServed {
                source,
                digest,
                version_tag: None,
                published_at: None,
                effective_at: None,
                supersedes: None,
                content_type: None,
                body: None,
                body_len: None,
                body_stored: false,
            },
            Self::StreamTick(ev) => *ev,
        }
    }
}

fn cmp_mag(a: &exact::num::Mag, b: &exact::num::Mag) -> std::cmp::Ordering {
    a.limb_len().cmp(&b.limb_len()).then_with(|| {
        for i in (0..a.limb_len()).rev() {
            let ord = a.limb_at(i).cmp(&b.limb_at(i));
            if ord != std::cmp::Ordering::Equal {
                return ord;
            }
        }
        std::cmp::Ordering::Equal
    })
}

/// Build the exact deterministic sorted queue of `SystemOne::read_view` listings and
/// determinations in ~10 ms without blocking the hot ring loop for minutes during catalog bursts.
fn build_s1_resume_queue(view: &View) -> Result<VecDeque<view::Event>, String> {
    let mut order: Vec<(exact::num::Mag, u8, Agreement)> = Vec::new();
    for l in view.resolved_listings() {
        let Some(first) = l.records.iter().min_by(|a, b| cmp_mag(a, b)).cloned() else {
            return Err("a listing the view holds by no record".into());
        };
        order.push((first, 0, l.agreement));
    }
    for fix in view.payout_fixes().values() {
        order.push((fix.record.clone(), 1, fix.listing.clone()));
    }
    order.sort_by(|a, b| {
        cmp_mag(&a.0, &b.0)
            .then(a.1.cmp(&b.1))
            .then_with(|| a.2.id().registry().cmp(b.2.id().registry()))
            .then_with(|| a.2.id().code().cmp(b.2.id().code()))
    });
    let mut queue = VecDeque::with_capacity(order.len());
    for (_, kind, listing) in order {
        if kind == 0 {
            queue.push_back(view::Event::ListingDeclared {
                listing,
                constituting_source: exact::name::Source::of(Name::of(b"", b"")),
                params: Vec::new(),
                legs: Vec::new(),
            });
        } else {
            queue.push_back(view::Event::SettlementFinalized { listing });
        }
    }
    Ok(queue)
}

/// Everything that is counted beside the view: System One's incremental fold (`ce70fac7`, either
/// synchronous for `shadow` or time-sliced off the ring-drain loop for `live`), the observation
/// head over published fixing series, the markout fold (at measured arrival delays only), the
/// size-octave marginal + settlement-conditioned fill counts, and resting-quote reward counts.
struct Tally {
    one: SystemOne,
    kept: Option<LoweredJointRelation>,
    obs: ObservationHead,
    panel: Markout,
    fills: Fills,
    rewards: Rewards,
    gaps: Vec<(u64, u64)>,
    /// Whether `live()`'s time-sliced deferred `SystemOne` queue is active.
    s1_deferred_mode: bool,
    s1_queue: VecDeque<(u64, Vec<S1Item>)>,
    s1_resume_queue: VecDeque<view::Event>,
    s1_resume_gap: Option<u64>,
    s1_deferred: Vec<S1Batch>,
    s1_resume_log: Vec<S1ResumeBatch>,
    seed_digest: Option<[u8; 32]>,
    /// The next record to take.
    cut: u64,
    /// The tape's blob read, for the governing bodies the view retains by digest.
    bodies: reading::corpus::Bodies,
}

fn clone_reading(r: &LoweredReading) -> LoweredReading {
    match r {
        LoweredReading::Collapsed { program } => LoweredReading::Collapsed {
            program: program.clone(),
        },
        LoweredReading::Competing {
            alternatives,
            witness,
        } => LoweredReading::Competing {
            alternatives: alternatives.clone(),
            witness: Box::new(reading::formula::Difference {
                history: witness.history.clone(),
                left: witness.left.clone(),
                right: witness.right.clone(),
            }),
        },
    }
}

fn clone_lowered(r: &LoweredJointRelation) -> LoweredJointRelation {
    LoweredJointRelation {
        coordinate_classes: r.coordinate_classes.clone(),
        claims: r
            .claims
            .iter()
            .map(|c| LoweredClaim {
                claim: c.claim.clone(),
                clause: c.clause.clone(),
                edge: c.edge.clone(),
                construction: c.construction.clone(),
                basis: c.basis.clone(),
                observation: c.observation.clone(),
                fixed: c.fixed.clone(),
                slots: c.slots,
                programs: c.programs.clone(),
                reading: clone_reading(&c.reading),
                observation_term: c.observation_term.clone(),
            })
            .collect(),
        factors: r.factors.clone(),
        credal_factors: r.credal_factors.clone(),
        walls: r.walls.clone(),
        credal_walls: r.credal_walls.clone(),
        normative_programs: r.normative_programs.clone(),
        unlowered: r.unlowered.clone(),
    }
}

impl Tally {
    fn new(bodies: reading::corpus::Bodies) -> Result<Self, String> {
        Self::with_s1_mode(false, bodies)
    }

    fn new_live(bodies: reading::corpus::Bodies) -> Result<Self, String> {
        Self::with_s1_mode(true, bodies)
    }

    /// System One as this tally folds it: reading the governing bodies the view retains by digest
    /// through the tape's blob read.
    fn system_one(bodies: &reading::corpus::Bodies) -> Result<SystemOne, String> {
        Ok(SystemOne::new(SYSTEM_ONE)?.with_bodies(Arc::clone(bodies)))
    }

    fn with_s1_mode(s1_deferred_mode: bool, bodies: reading::corpus::Bodies) -> Result<Self, String> {
        Ok(Self {
            one: Self::system_one(&bodies)?,
            kept: None,
            obs: ObservationHead::new(&source_risk(1)),
            // Only issue counterfactual orders on routes with a measured delay, at that arrival
            // horizon alone (zero wasted burst work before latency reports arrive).
            panel: Markout::new(vec![1], Routes::default())?
                .with_bodies(Arc::clone(&bodies))
                .fills_alone()
                .one_at_a_time()
                .at_arrival_only(),
            fills: Fills::default(),
            rewards: Rewards::default(),
            gaps: Vec::new(),
            s1_deferred_mode,
            s1_queue: VecDeque::new(),
            s1_resume_queue: VecDeque::new(),
            s1_resume_gap: None,
            s1_deferred: Vec::new(),
            s1_resume_log: Vec::new(),
            seed_digest: None,
            cut: 0,
            bodies,
        })
    }

    /// Take one step synchronously (used by `shadow` and synchronous `replay`).
    fn step(
        &mut self,
        receipt: &intake::bus::Receipt,
        view: &Folded,
        step: &intake::FoldOutcome,
    ) -> Result<(), String> {
        self.one.apply_transition(view, &step.events)?;
        self.step_fast_only(receipt, view, step)
    }

    /// Take one step on the live ring-drain hot loop: runs only µs-scale tallies (`obs`, `routes`,
    /// `markout`, `fills`, `rewards`) with ZERO disk I/O and queues compact `S1Item` keys onto
    /// `s1_queue` so 200k-listing catalog bursts can never wrap the 1 GiB ring.
    fn step_live(
        &mut self,
        receipt: &intake::bus::Receipt,
        view: &Folded,
        step: &intake::FoldOutcome,
    ) -> Result<(), String> {
        let s1_items: Vec<S1Item> = step.events.iter().filter_map(S1Item::from_event).collect();
        if !s1_items.is_empty() {
            self.s1_queue.push_back((step.cut, s1_items));
        }
        self.step_fast_only(receipt, view, step)
    }

    fn step_fast_only(
        &mut self,
        receipt: &intake::bus::Receipt,
        view: &Folded,
        step: &intake::FoldOutcome,
    ) -> Result<(), String> {
        for event in &step.events {
            if let Err(reason) = self.obs.observe(event) {
                return Err(format!("observation head: {reason}"));
            }
        }
        self.panel.routes_mut().observe(receipt, step)?;
        let items = self.panel.step(view, &step.transition)?;
        for item in &items {
            self.fills.observe(item, self.panel.routes_mut());
        }
        self.fills.observe_settlement(view, step);
        self.rewards.observe(view, step);
        self.cut = step.cut.checked_add(1).ok_or("the tape's last record")?;
        Ok(())
    }

    /// Resume synchronously (used by synchronous `replay` and tests).
    fn resume(&mut self, view: &View, to: u64) -> Result<(), String> {
        let mut one = Self::system_one(&self.bodies)?;
        one.read_view(view)?;
        self.one = one;
        self.kept = None;
        self.s1_queue.clear();
        self.s1_resume_queue.clear();
        self.s1_resume_gap = None;
        self.panel.interrupt(to);
        self.fills.interrupt();
        self.rewards.interrupt();
        if to > self.cut {
            self.gaps.push((self.cut, to));
        }
        self.cut = to;
        Ok(())
    }

    /// Non-blocking gap resume for `live()`: queues `view`'s listings and determinations in ~10 ms
    /// so `drain_s1_budget` processes them in 50 ms slices without ever wrapping the ring.
    fn resume_deferred(&mut self, view: &View, to: u64) -> Result<(), String> {
        self.one = Self::system_one(&self.bodies)?;
        self.kept = None;
        self.s1_queue.clear();
        self.s1_resume_queue = build_s1_resume_queue(view)?;
        self.s1_resume_gap = if self.s1_resume_queue.is_empty() {
            None
        } else {
            Some(to)
        };
        self.panel.interrupt(to);
        self.fills.interrupt();
        self.rewards.interrupt();
        if to > self.cut {
            self.gaps.push((self.cut, to));
        }
        self.cut = to;
        Ok(())
    }

    fn has_s1_backlog(&self) -> bool {
        !self.s1_resume_queue.is_empty() || !self.s1_queue.is_empty()
    }

    /// Drain queued `SystemOne` work for at most `budget` against `view` at `view.cut_u64()`,
    /// recording at most one `S1ResumeBatch` and one `S1Batch` for exact `decide replay` parity.
    fn drain_s1_budget(&mut self, view: &View, budget: Duration) -> Result<bool, String> {
        let view_cut = view.cut_u64();
        let deadline = Instant::now() + budget;
        let mut progressed = false;
        if let Some(gap_to) = self.s1_resume_gap {
            let mut taken = 0u64;
            while Instant::now() < deadline {
                let Some(ev) = self.s1_resume_queue.pop_front() else {
                    break;
                };
                self.one.apply_transition(view, std::slice::from_ref(&ev))?;
                taken += 1;
            }
            if taken > 0 {
                self.s1_resume_log.push(S1ResumeBatch {
                    gap_to,
                    count: taken,
                    at_cut: view_cut,
                });
                progressed = true;
            }
            if self.s1_resume_queue.is_empty() {
                self.s1_resume_gap = None;
            } else {
                return Ok(progressed);
            }
        }
        let mut batch: Option<(u64, u64)> = None;
        while Instant::now() < deadline {
            let Some((seq, items)) = self.s1_queue.pop_front() else {
                break;
            };
            let events: Vec<view::Event> = items.into_iter().map(S1Item::into_event).collect();
            self.one.apply_transition(view, &events)?;
            batch = Some(match batch {
                Some((from, _)) => (from, seq),
                None => (seq, seq),
            });
            progressed = true;
        }
        if let Some((from, to)) = batch {
            self.s1_deferred.push(S1Batch {
                from,
                to,
                at_cut: view_cut,
            });
        }
        Ok(progressed)
    }

    /// Apply one exact recorded `S1ResumeBatch` during `decide replay`.
    fn replay_s1_resume(&mut self, view: &View, batch: &S1ResumeBatch) -> Result<(), String> {
        if self.s1_resume_gap != Some(batch.gap_to) {
            return Err(format!(
                "s1 resume batch for gap {} does not match active resume {:?}",
                batch.gap_to, self.s1_resume_gap
            ));
        }
        for _ in 0..batch.count {
            let ev = self
                .s1_resume_queue
                .pop_front()
                .ok_or("s1 resume batch exceeds queued view items")?;
            self.one.apply_transition(view, std::slice::from_ref(&ev))?;
        }
        self.s1_resume_log.push(batch.clone());
        if self.s1_resume_queue.is_empty() {
            self.s1_resume_gap = None;
        }
        Ok(())
    }

    /// Apply one exact recorded `S1Batch` during `decide replay`.
    fn replay_s1_batch(&mut self, view: &View, batch: &S1Batch) -> Result<(), String> {
        while let Some(&(seq, _)) = self.s1_queue.front() {
            if seq > batch.to {
                break;
            }
            let Some((seq, items)) = self.s1_queue.pop_front() else {
                break;
            };
            if seq < batch.from {
                return Err(format!(
                    "s1 deferred batch {}-{} skipped queued cut {seq}",
                    batch.from, batch.to
                ));
            }
            let events: Vec<view::Event> = items.into_iter().map(S1Item::into_event).collect();
            self.one.apply_transition(view, &events)?;
        }
        self.s1_deferred.push(batch.clone());
        Ok(())
    }

    fn refresh_lowered(&mut self) -> Result<(), String> {
        match &mut self.kept {
            Some(kept) => {
                let (scope, changed) = self.one.take_changed()?;
                if !scope.is_empty() {
                    kept.replace(&scope, changed);
                }
                self.one.state_current(kept);
            }
            None => {
                let lowered = self.one.lowered()?;
                self.one.track_changes();
                self.kept = Some(lowered);
            }
        }
        Ok(())
    }

    fn evidence_metadata(&self) -> (Value, [u8; 32]) {
        let census = self.one.census();
        let mut h = Sha256::new();
        h.update(self.obs.digest());
        h.update(self.fills.digest());
        h.update(self.rewards.digest());
        let census_json = json!({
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
        });
        (census_json, h.finalize().into())
    }

    /// Borrow the current evidence with zero cloning of `LoweredJointRelation`, `Fills`, or
    /// `Rewards` (used by inline `live()` and `shadow()`).
    fn borrow_evidence(&mut self) -> Result<EvidenceRef<'_>, String> {
        self.refresh_lowered()?;
        let (census, digest) = self.evidence_metadata();
        let lowered = self.kept.as_ref().ok_or("missing lowered relation")?;
        Ok(EvidenceRef {
            cut: self.cut,
            gaps: &self.gaps,
            s1_deferred_mode: self.s1_deferred_mode,
            s1_deferred: &self.s1_deferred,
            s1_resume: &self.s1_resume_log,
            seed_digest: self.seed_digest,
            lowered,
            census,
            obs: &self.obs,
            fills: &self.fills,
            rewards: &self.rewards,
            digest,
        })
    }

    /// Owned snapshot of evidence (used by `replay()` when a recorded decision cites an earlier cut).
    fn evidence(&mut self) -> Result<Evidence, String> {
        self.refresh_lowered()?;
        let (census, digest) = self.evidence_metadata();
        let lowered = clone_lowered(self.kept.as_ref().ok_or("missing lowered relation")?);
        Ok(Evidence {
            cut: self.cut,
            gaps: self.gaps.clone(),
            s1_deferred_mode: self.s1_deferred_mode,
            s1_deferred: self.s1_deferred.clone(),
            s1_resume: self.s1_resume_log.clone(),
            seed_digest: self.seed_digest,
            lowered,
            census,
            obs: self.obs.snapshot(),
            fills: self.fills.counts(),
            rewards: self.rewards.counts(),
            digest,
        })
    }
}

/// The version System One's statements name in the decider.
const SYSTEM_ONE: &str = "decide";

/// The decision lane's request for one record.
fn lane_request(cut: u64, record: &Value) -> Value {
    json!({
        "kind": "economic_decision",
        "cut": cut,
        "schema": ECONOMIC_INLINE_SCHEMA,
        "decision": record,
        "evidence_seqs": [],
    })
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

fn path(fields: &mut BTreeMap<String, String>, name: &str) -> Result<PathBuf, String> {
    fields
        .remove(name)
        .map(PathBuf::from)
        .ok_or_else(|| format!("missing {name}\n{USAGE}"))
}

/// Open `TapeReader` positioned directly at `target` (using sealed `seq_runs` receipts in `<1 ms`
/// instead of decompressing the entire tape from seq 0 after a gap or restart).
fn open_behind(tape: &Path, target: u64) -> Result<TapeReader, String> {
    if target == 0 {
        TapeReader::open(tape).map_err(|e| format!("open tape: {e}"))
    } else {
        TapeReader::open_at(tape, tape::record::Seq(target))
            .map_err(|e| format!("open tape at {target}: {e}"))
    }
}

fn merge_ops(
    places: &[u32],
    ledger: Vec<view::Op>,
    market: Option<Vec<(u32, view::Op)>>,
) -> Result<Vec<view::Op>, String> {
    let market: Vec<(u32, view::Op)> = market.into_iter().flatten().collect();
    if places.len() != ledger.len() {
        return Err(format!("{} ledger ops and {} places", ledger.len(), places.len()));
    }
    let total = ledger.len() + market.len();
    let mut slots: Vec<Option<view::Op>> = (0..total).map(|_| None).collect();
    for (place, op) in places.iter().copied().zip(ledger).chain(market) {
        let slot = match usize::try_from(place) {
            Ok(index) => slots.get_mut(index),
            Err(_) => None,
        }
        .ok_or_else(|| format!("place {place} past the receipt's {total} ops"))?;
        if slot.replace(op).is_some() {
            return Err(format!("place {place} taken twice"));
        }
    }
    slots
        .into_iter()
        .enumerate()
        .map(|(place, op)| op.ok_or_else(|| format!("no op at place {place}")))
        .collect()
}

/// Advance an existing `Replica` FORWARD from `cur` to `target` across a mid-run ring gap using
/// `ops::LedgerReader::open_from` + `ops::MarketReader::open_from` (skipping straight to the
/// segment containing `cur` in `<1 ms` — NEVER discarding `0..cur` or replaying from seq 0).
fn advance_replica_forward(
    tape: &Path,
    mut replica: Replica,
    target: u64,
    rewards: &mut Rewards,
    obs: &mut ObservationHead,
    routes: &mut Routes,
) -> Result<Replica, String> {
    let cur = replica.next();
    if cur >= target {
        return Ok(replica);
    }
    let blobs = TapeReader::open(tape)
        .map_err(|e| format!("open tape: {e}"))?
        .blob_store();
    if let Ok(found) = intake::ops::Steps::open(tape) {
        if let Some(steps) = found.steps {
            let store_dir = steps.dir().to_path_buf();
            drop(steps);
            if let (Ok(mut ledger), Ok(mut market)) = (
                intake::ops::LedgerReader::open_from(&store_dir, cur),
                intake::ops::MarketReader::open_from(&store_dir, cur),
            ) {
                let mut pending_market: Option<intake::ops::MarketEntry> = None;
                let mut market_done = false;
                while replica.next() < target {
                    let Ok(Some((mut entry, _))) = ledger.next_entry() else {
                        break;
                    };
                    let cut = entry.step.transition.cut;
                    if cut < cur {
                        continue;
                    }
                    if cut >= target {
                        break;
                    }
                    if cut != replica.next() {
                        break;
                    }
                    while pending_market.is_none() && !market_done {
                        match market.next_entry() {
                            Ok(Some((m, _))) if m.cut < cut => continue,
                            Ok(Some((m, _))) => pending_market = Some(m),
                            Ok(None) | Err(_) => market_done = true,
                        }
                    }
                    let market_ops = match pending_market.take() {
                        Some(m) if m.cut == cut => Some(m.ops),
                        Some(m) => {
                            pending_market = Some(m);
                            None
                        }
                        None => None,
                    };
                    let Ok(merged) = merge_ops(
                        &entry.places,
                        std::mem::take(&mut entry.step.transition.ops),
                        market_ops,
                    ) else {
                        break;
                    };
                    entry.step.transition.ops = merged;
                    let Ok(outcome) = replica.apply(&entry.step) else {
                        break;
                    };
                    rewards.observe_declarations(replica.view(), &outcome);
                    for event in &outcome.events {
                        if let Err(reason) = obs.observe(event) {
                            return Err(format!("observation head advance: {reason}"));
                        }
                    }
                    routes.observe(&entry.step.receipt, &outcome)?;
                }
            }
        }
    }
    if replica.next() >= target {
        return Ok(replica);
    }
    let already = replica.next();
    let mut reader = open_behind(tape, already)?;
    let mut fold = Intake::with_blob_store(blobs.clone());
    *fold.folded_mut() = replica.into_folded();
    while let Some(env) = reader.read_next().map_err(|e| format!("read tape: {e}"))? {
        if env.seq.0 < already {
            continue;
        }
        if env.seq.0 >= target {
            break;
        }
        let step = fold.take(&env);
        let receipt = intake::bus::Receipt::of(&env.record);
        rewards.observe_declarations(fold.view(), &step);
        for event in &step.events {
            if let Err(reason) = obs.observe(event) {
                return Err(format!("observation head advance: {reason}"));
            }
        }
        routes.observe(&receipt, &step)?;
    }
    let folded = std::mem::take(fold.folded_mut());
    Ok(Replica::of(folded, Some(blobs), target))
}

fn observe_bus_step_into_routes(
    routes: &mut Routes,
    step: &intake::bus::Step,
) -> Result<(), String> {
    let outcome = intake::FoldOutcome {
        trade: step.trade,
        reportable: step.reportable,
        cut: step.transition.cut,
        stamp: step.transition.stamp,
        transition: step.transition.clone(),
        events: Vec::new(),
        observations: Vec::new(),
        bulletins: step.bulletins.clone(),
        decode_error: step.decode_error.clone(),
        forecast_receipt: None,
        latency: step.latency.clone(),
        routes: step.routes.clone(),
        requests: step.requests.clone(),
        stated_by: step.stated_by.clone(),
        public: step.public,
    };
    routes.observe(&step.receipt, &outcome)
}

/// Rebuild the replica from seq 0 before `target` (cold startup attach past 0) while restoring
/// declared resting-reward rules, programs, observation series paths, and route latencies.
///
/// Fast path: jumps directly to the newest out-of-process full checkpoint at or before `target`
/// (`intake::ops::resume_at`), replays only the binary `ops::Steps` delta `checkpoint_cut..target`,
/// and recovers declarations + `StreamTick` paths + `tcp_rtt` routes from `ops::LedgerReader`
/// (`0..checkpoint_cut`), avoiding millions of rolling market-data records on startup.
fn rebuild_for_tally(
    tape: &Path,
    target: u64,
    rewards: &mut Rewards,
    obs: &mut ObservationHead,
    routes: &mut Routes,
) -> Result<Replica, String> {
    let blobs = TapeReader::open(tape)
        .map_err(|e| format!("open tape: {e}"))?
        .blob_store();
    rewards.reset_declarations();
    *obs = ObservationHead::new(&source_risk(1));
    *routes = Routes::default();
    if target == 0 {
        return Ok(Replica::new(Some(blobs)));
    }
    let mut agreements: BTreeMap<Key, (Agreement, Vec<exact::schema::Param>)> = BTreeMap::new();
    let mut replica = Replica::new(Some(blobs.clone()));
    if let Ok(found) = intake::ops::Steps::open(tape) {
        if let Some(mut steps) = found.steps {
            let store_dir = steps.dir().to_path_buf();
            let resumed = match intake::ops::resume_at(&store_dir, Some(blobs.clone()), target) {
                Ok(Some(resumed)) => match intake::ops::LedgerReader::open(&store_dir) {
                    Ok(mut ledger) => {
                        let mut ledger_ok = true;
                        while let Ok(Some((entry, _))) = ledger.next_entry() {
                            if entry.step.transition.cut >= resumed.cut {
                                break;
                            }
                            for op in &entry.step.transition.ops {
                                if let Some(ev) = op.event() {
                                    rewards.note_declaration_event(ev, &mut agreements);
                                    if let Err(reason) = obs.observe(ev) {
                                        return Err(format!("observation head rebuild: {reason}"));
                                    }
                                }
                            }
                            observe_bus_step_into_routes(routes, &entry.step)?;
                        }
                        if ledger.ended().is_some() {
                            ledger_ok = false;
                        }
                        if ledger_ok {
                            Some(resumed)
                        } else {
                            rewards.reset_declarations();
                            *obs = ObservationHead::new(&source_risk(1));
                            *routes = Routes::default();
                            agreements.clear();
                            None
                        }
                    }
                    Err(_) => None,
                },
                Ok(None) | Err(_) => None,
            };
            if let Some(mut resumed) = resumed {
                let folded = resumed.publisher.folded().clone();
                let ckpt_cut = resumed.cut;
                drop(resumed.publisher);
                replica = Replica::of(folded, Some(blobs.clone()), ckpt_cut);
                while replica.next() < target {
                    match resumed.steps.next_applied(&mut replica) {
                        Ok(Some(applied)) => {
                            for event in &applied.outcome.events {
                                rewards.note_declaration_event(event, &mut agreements);
                                if let Err(reason) = obs.observe(event) {
                                    return Err(format!("observation head rebuild: {reason}"));
                                }
                            }
                            routes.observe(&applied.receipt, &applied.outcome)?;
                        }
                        Ok(None) | Err(_) => break,
                    }
                }
            } else {
                while replica.next() < target {
                    match steps.next_applied(&mut replica) {
                        Ok(Some(applied)) => {
                            for event in &applied.outcome.events {
                                rewards.note_declaration_event(event, &mut agreements);
                                if let Err(reason) = obs.observe(event) {
                                    return Err(format!("observation head rebuild: {reason}"));
                                }
                            }
                            routes.observe(&applied.receipt, &applied.outcome)?;
                        }
                        Ok(None) | Err(_) => break,
                    }
                }
            }
        }
    }
    if replica.next() >= target {
        rewards.resolve_declarations(replica.view(), &agreements);
        return Ok(replica);
    }
    let already = replica.next();
    let mut reader = open_behind(tape, already)?;
    if already == 0 {
        drop(replica);
        let mut fold = Intake::with_blob_store(blobs.clone());
        while let Some(env) = reader.read_next().map_err(|e| format!("read tape: {e}"))? {
            if env.seq.0 >= target {
                break;
            }
            let step = fold.take(&env);
            let receipt = intake::bus::Receipt::of(&env.record);
            for event in &step.events {
                rewards.note_declaration_event(event, &mut agreements);
                if let Err(reason) = obs.observe(event) {
                    return Err(format!("observation head rebuild: {reason}"));
                }
            }
            routes.observe(&receipt, &step)?;
        }
        let folded = std::mem::take(fold.folded_mut());
        rewards.resolve_declarations(&folded.view, &agreements);
        return Ok(Replica::of(folded, Some(blobs), target));
    }
    let mut fold = Intake::with_blob_store(blobs.clone());
    *fold.folded_mut() = replica.into_folded();
    while let Some(env) = reader.read_next().map_err(|e| format!("read tape: {e}"))? {
        if env.seq.0 < already {
            continue;
        }
        if env.seq.0 >= target {
            break;
        }
        let step = fold.take(&env);
        let receipt = intake::bus::Receipt::of(&env.record);
        for event in &step.events {
            rewards.note_declaration_event(event, &mut agreements);
            if let Err(reason) = obs.observe(event) {
                return Err(format!("observation head rebuild: {reason}"));
            }
        }
        routes.observe(&receipt, &step)?;
    }
    let folded = std::mem::take(fold.folded_mut());
    rewards.resolve_declarations(&folded.view, &agreements);
    Ok(Replica::of(folded, Some(blobs), target))
}

/// Lightweight decision/order submission payload handed off to the async submitter thread so
/// IPC/socket writes and JSONL flushing never stall ring draining, without cloning `Folded`.
struct SubmitJob {
    cut: u64,
    made: Result<Made, String>,
    seed: Option<SeedEvidence>,
    timeout: Duration,
}

struct SubmitterSlot {
    pending: Option<SubmitJob>,
    idle: bool,
    recorded_ledger: Option<(AccountEquity, Q)>,
    stopped: Option<String>,
}

fn submitter_loop(
    tape: PathBuf,
    report: PathBuf,
    state_path: Option<PathBuf>,
    slot: Arc<(Mutex<SubmitterSlot>, Condvar)>,
) -> Result<(), String> {
    let decisions = Submitter::decisions(&tape);
    let orders = Submitter::new(&tape);
    let mut out = BufWriter::new(
        File::options()
            .append(true)
            .create(true)
            .open(&report)
            .map_err(|e| format!("{}: {e}", report.display()))?,
    );
    loop {
        let job = {
            let (lock, cvar) = &*slot;
            let mut guard = lock.lock().map_err(|_| "the submitter lock is poisoned")?;
            while guard.pending.is_none() && guard.stopped.is_none() {
                guard = cvar.wait(guard).map_err(|_| "the submitter lock is poisoned")?;
            }
            if guard.stopped.is_some() {
                return Ok(());
            }
            guard.idle = false;
            guard.pending.take().ok_or("missing submitter job")?
        };
        let mut recorded_ledger = None;
        match job.made {
            Ok(made) => {
                let request = lane_request(job.cut, &made.record);
                let recorded = decisions
                    .send_within(request.to_string().as_bytes(), job.timeout)
                    .map_err(|e| e.to_string());
                let mut sent = Vec::new();
                if recorded.is_ok() {
                    for r in &made.requests {
                        let mut bytes = Vec::new();
                        r.encode(&mut bytes);
                        sent.push(json!({
                            "id": r.client_order_id,
                            "reply": orders.send_within(&bytes, job.timeout).map_err(|e| e.to_string()),
                        }));
                    }
                    recorded_ledger = Some((made.equity, made.at_ns));
                }
                let line = json!({
                    "decision": made.record,
                    "recorded": recorded,
                    "sent": sent,
                    "timing": made.timing,
                });
                writeln!(out, "{line}").map_err(|e| e.to_string())?;
            }
            Err(reason) => {
                writeln!(out, "{}", json!({"cut": job.cut, "error": reason}))
                    .map_err(|e| e.to_string())?;
            }
        }
        out.flush().map_err(|e| e.to_string())?;
        if let (Some(path), Some(seed)) = (&state_path, &job.seed) {
            if let Err(err) = save_seed_evidence(path, seed) {
                eprintln!("decide live: warning saving seed state: {err}");
            }
        }
        let (lock, _) = &*slot;
        let mut guard = lock.lock().map_err(|_| "the submitter lock is poisoned")?;
        if let Some(noted) = recorded_ledger {
            guard.recorded_ledger = Some(noted);
        }
        guard.idle = true;
    }
}

/// Recover from a ring gap without ever discarding an already-folded prefix when no newer full
/// checkpoint sits ahead of it:
/// - Cold attach (`cur == 0`): uses `ops::resume_at` checkpoint + `ops::LedgerReader` (`rebuild_for_tally`).
/// - Mid-run gap (`cur > 0`): advances the existing `Folded` state FORWARD across only `cur..target`
///   via `ops::LedgerReader::open_from(cur)` + `ops::MarketReader::open_from(cur)` (taking seconds
///   instead of minutes of seq-0 replay!).
fn recover_live_gap(
    tape: &Path,
    blobs: &tape::blob::BlobStore,
    follower: &mut Follower,
    tally: &mut Tally,
) -> Result<(), String> {
    let cur = follower.view().cut_u64();
    let target = follower.resumes_at();
    let replica = if cur == 0 {
        follower.resume(Replica::new(None));
        rebuild_for_tally(
            tape,
            target,
            &mut tally.rewards,
            &mut tally.obs,
            tally.panel.routes_mut(),
        )?
    } else {
        let existing = follower.folded().clone();
        follower.resume(Replica::new(None));
        advance_replica_forward(
            tape,
            Replica::of(existing, Some(blobs.clone()), cur),
            target,
            &mut tally.rewards,
            &mut tally.obs,
            tally.panel.routes_mut(),
        )?
    };
    follower.resume(replica);
    tally.resume_deferred(follower.view(), target)?;
    Ok(())
}

/// Stamp every emitted order's monotonic deadline AFTER `decide_at` returns (`#2979` / `#3001`)
/// using the current post-compute monotonic clock plus a stated per-order-kind validity window
/// (`2 s` IOC / cancel, `5 s` guarded resting quote) so orders are never born expired.
fn stamp_post_compute_deadlines(requests: &mut [OrderRequest]) -> Result<(), String> {
    // classified(measured_machine): 2s IOC/cancel and 5s guarded resting post-compute wire validity windows
    let ioc_valid_ns = 2_000_000_000u64;
    // classified(measured_machine): 5s post-compute wire validity window for guarded resting quotes
    let rest_valid_ns = 5_000_000_000u64;
    let post_now = tape::clock::now().monotonic_ns;
    for req in requests {
        let window = match &req.act {
            Act::Enter {
                immediate: false, ..
            } => rest_valid_ns,
            Act::Enter {
                immediate: true, ..
            }
            | Act::Cancel { .. } => ioc_valid_ns,
        };
        req.deadline_monotonic_ns = post_now
            .checked_add(window)
            .ok_or("post-compute deadline overflow")?;
    }
    Ok(())
}

/// Live desk decision loop: holds strictly ONE `Folded` replica (1× memory instead of 3×),
/// drains capture's ring purely in RAM with ZERO disk I/O (reading `Routes` straight from
/// `Applied.outcome.routes`), time-slices `SystemOne` in `50 ms` slices off the ring drain,
/// recovers mid-run gaps incrementally forward (`cur..target`), and offloads decision/order IPC
/// + JSONL flushing to a lightweight async submitter thread.
fn live(mut fields: BTreeMap<String, String>) -> Result<(), String> {
    let ring = path(&mut fields, "--ring")?;
    let tape = path(&mut fields, "--tape")?;
    let report = path(&mut fields, "--report")?;
    let state_path = match fields.remove("--state") {
        Some(p) => PathBuf::from(p),
        None => report.with_extension("state.json"),
    };
    if !fields.is_empty() {
        return Err(format!("unknown arguments {:?}\n{USAGE}", fields.keys()));
    }
    let blobs = TapeReader::open(&tape)
        .map_err(|e| format!("open tape: {e}"))?
        .blob_store();
    let mut follower = Follower::attach(&ring, Replica::new(Some(blobs.clone())))
        .map_err(|e| format!("ring: {e}"))?;
    let mut tally = Tally::new_live(desk::tape_bodies(blobs.clone()))?;
    if state_path.exists() {
        match load_seed_evidence(&state_path).and_then(|seed| {
            let fills_n = seed.fills.len();
            let rew_n = seed.rewards.len();
            apply_seed_evidence(&mut tally, &seed).map(|d| (d, fills_n, rew_n))
        }) {
            Ok((d, fills_n, rew_n)) => {
                eprintln!(
                    "decide live: warm-loaded empirical seed {} from {} (fills={fills_n}, rewards={rew_n})",
                    hex(&d),
                    state_path.display()
                );
            }
            Err(err) => {
                eprintln!(
                    "decide live: ignoring unreadable seed {}: {err}",
                    state_path.display()
                );
            }
        }
    }
    if follower.resumes_at() > 0 {
        recover_live_gap(&tape, &blobs, &mut follower, &mut tally)?;
    }
    let slot = Arc::new((
        Mutex::new(SubmitterSlot {
            pending: None,
            idle: true,
            recorded_ledger: None,
            stopped: None,
        }),
        Condvar::new(),
    ));
    {
        let (tape, report, state_out, slot) = (
            tape.clone(),
            report.clone(),
            Some(state_path.clone()),
            slot.clone(),
        );
        std::thread::Builder::new()
            .name("submitter".into())
            .spawn(move || {
                if let Err(reason) = submitter_loop(tape, report, state_out, slot.clone()) {
                    let (lock, cvar) = &*slot;
                    if let Ok(mut guard) = lock.lock() {
                        guard.stopped = Some(reason);
                    }
                    cvar.notify_all();
                }
            })
            .map_err(|e| format!("the submitter's thread: {e}"))?;
    }
    let mut compiler = Compiler::default().with_bodies(Some(desk::tape_bodies(blobs.clone())));
    let mut ledger = Ledger::default();
    let mut kinds: BTreeMap<String, u64> = BTreeMap::new();
    let mut chain: Option<[u8; 32]> = None;
    let mut moved = false;
    // classified(measured_machine): 50 ms SystemOne slice keeps ring drain >400x inside 20s 1 GiB ring capacity
    let s1_slice = Duration::from_millis(50);
    let mut last_decided_cut = 0u64;
    loop {
        loop {
            match follower.poll().map_err(|s| format!("ring stopped: {s:?}"))? {
                Followed::Step(applied) => {
                    tally.step_live(&applied.receipt, follower.folded(), &applied.outcome)?;
                    chain = Some(applied.chain);
                    moved = true;
                }
                Followed::Gap { .. } => {
                    recover_live_gap(&tape, &blobs, &mut follower, &mut tally)?;
                    chain = None;
                    moved = false;
                }
                Followed::Level => break,
            }
        }
        // Drain up to 50 ms of queued System One work only at a strictly newer view cut than the
        // last emitted decision, guaranteeing monotonic exact replay parity with zero ring stalls.
        if follower.view().cut_u64() > last_decided_cut && tally.has_s1_backlog() {
            tally.drain_s1_budget(follower.view(), s1_slice)?;
        }
        let (lock, cvar) = &*slot;
        let submitter_idle = {
            let mut guard = lock.lock().map_err(|_| "the submitter lock is poisoned")?;
            if let Some(reason) = &guard.stopped {
                return Err(format!("the submitter stopped: {reason}"));
            }
            if let Some((equity, at_ns)) = guard.recorded_ledger.take() {
                ledger.note(&equity, &at_ns);
            }
            guard.idle && guard.pending.is_none()
        };
        if submitter_idle && moved {
            if let Some(at_chain) = chain {
                let started = Instant::now();
                let cut = follower.view().cut_u64();
                // Hard 5-second wall-clock bound on any single live search (`#3001`): when hit,
                // decide records a clean hold (`evidence.search_budget_hit: true`) and immediately
                // re-decides on fresh ring evidence instead of one solve owning the process.
                // classified(measured_machine): 5s hard wall-clock live search bound preventing single-solve stall
                let live_search_budget = Some(Duration::from_secs(5));
                let result = tally.borrow_evidence().and_then(|evidence| {
                    decide_at(
                        follower.folded(),
                        &mut compiler,
                        evidence,
                        &mut kinds,
                        at_chain,
                        &ledger,
                        0,
                        live_search_budget,
                        false,
                    )
                });
                let took = started.elapsed().max(Duration::from_secs(1));
                let seed_out = if !tally.fills.kinds.is_empty() || !tally.rewards.kinds.is_empty() {
                    Some(snapshot_seed_evidence(&tally))
                } else {
                    None
                };
                match result {
                    Ok(None) => {}
                    Ok(Some(mut made)) => {
                        // Stamp post-compute monotonic order deadlines AFTER `decide_at` returns
                        // so orders are never born expired when a solve with new columns takes
                        // longer than the prior empty cycle (`#2979` / `#3001`).
                        stamp_post_compute_deadlines(&mut made.requests)?;
                        last_decided_cut = cut;
                        let mut guard =
                            lock.lock().map_err(|_| "the submitter lock is poisoned")?;
                        guard.pending = Some(SubmitJob {
                            cut,
                            made: Ok(made),
                            seed: seed_out,
                            timeout: took,
                        });
                        cvar.notify_one();
                    }
                    Err(reason) => {
                        let mut guard =
                            lock.lock().map_err(|_| "the submitter lock is poisoned")?;
                        guard.pending = Some(SubmitJob {
                            cut,
                            made: Err(reason),
                            seed: seed_out,
                            timeout: took,
                        });
                        cvar.notify_one();
                    }
                }
                moved = false;
            }
        }
        if tally.has_s1_backlog() && follower.view().cut_u64() > last_decided_cut {
            continue;
        }
        match follower.wait().map_err(|s| format!("ring stopped: {s:?}"))? {
            Followed::Step(applied) => {
                tally.step_live(&applied.receipt, follower.folded(), &applied.outcome)?;
                chain = Some(applied.chain);
                moved = true;
            }
            Followed::Gap { .. } => {
                recover_live_gap(&tape, &blobs, &mut follower, &mut tally)?;
                chain = None;
                moved = false;
            }
            Followed::Level => {}
        }
    }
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
    let state_path = fields.remove("--state").map(PathBuf::from);
    if !fields.is_empty() {
        return Err(format!("unknown arguments {:?}\n{USAGE}", fields.keys()));
    }
    let mut reader = TapeReader::open(&tape).map_err(|e| format!("open tape: {e}"))?;
    let mut fold = Intake::with_blob_store(reader.blob_store());
    let mut out = BufWriter::new(File::create(&report).map_err(|e| format!("{}: {e}", report.display()))?);
    let mut compiler = Compiler::default().with_bodies(Some(desk::tape_bodies(reader.blob_store())));
    let mut ledger = Ledger::default();
    let mut kinds: BTreeMap<String, u64> = BTreeMap::new();
    let mut tally = Tally::new(desk::tape_bodies(reader.blob_store()))?;
    if let Some(p) = &state_path {
        if p.exists() {
            let seed = load_seed_evidence(p)?;
            apply_seed_evidence(&mut tally, &seed)?;
        }
    }
    // The next decision is due once the tape's clock has passed the last one's time plus what it
    // took to make: as often as deciding allows, as it would have run live.
    let mut due_ns = Q::zero();
    let mut decided = 0u64;
    let mut unfunded = 0u64;
    let began = Instant::now();
    // Seconds spent in the view's fold and in the tally beside it.
    let mut spent = [Duration::ZERO; 2];
    while let Some(env) = reader.read_next().map_err(|e| format!("read tape: {e}"))? {
        let t0 = Instant::now();
        let step = fold.take(&env);
        let t1 = Instant::now();
        let receipt = intake::bus::Receipt::of(&env.record);
        tally.step(&receipt, fold.folded(), &step)?;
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
        if until.is_some_and(|last| env.seq.0 > last) {
            break;
        }
        if from.is_some_and(|first| env.seq.0 < first) {
            continue;
        }
        let view = fold.folded();
        let Some(now) = view.current_utc() else {
            continue;
        };
        let at = now.ticks_ns().to_q();
        if at.compare(&due_ns) == exact::num::Cmp::Less {
            continue;
        }
        let started = Instant::now();
        let chain: [u8; 32] = Sha256::digest(env.seq.0.to_le_bytes()).into();
        let made = match tally.borrow_evidence() {
            Ok(evidence) => {
                decide_at(view, &mut compiler, evidence, &mut kinds, chain, &ledger, 0, None, false)
            }
            Err(reason) => Err(reason),
        };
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
        let took = Q::from_u64(
            u64::try_from(started.elapsed().as_nanos()).map_err(|_| "decision time overflow")?,
        );
        due_ns = at.add(&took);
    }
    eprintln!("decide shadow: {decided} decisions, {unfunded} cuts with no funded pool");
    Ok(())
}

/// The evidence a recorded decision cites: the cut it was read at, the tally's gaps then,
/// deferred System One schedules, and the digest of its counts.
struct Cited {
    at: u64,
    gaps: Vec<(u64, u64)>,
    s1_deferred: Vec<S1Batch>,
    s1_resume: Vec<S1ResumeBatch>,
    counts: String,
    search_budget_hit: bool,
}

fn replay(mut fields: BTreeMap<String, String>) -> Result<(), String> {
    let tape = path(&mut fields, "--tape")?;
    let state_path = fields.remove("--state").map(PathBuf::from);
    if !fields.is_empty() {
        return Err(format!("unknown arguments {:?}\n{USAGE}", fields.keys()));
    }
    // Every recorded decision: its cut and its bytes.
    let mut recorded: BTreeMap<u64, Vec<u8>> = BTreeMap::new();
    let mut reader = TapeReader::open(&tape).map_err(|e| format!("open tape: {e}"))?;
    while let Some(env) = reader.read_next().map_err(|e| format!("read tape: {e}"))? {
        if let Record::EconomicDecision { cut, schema, payload } = &env.record {
            if *schema == ECONOMIC_INLINE_SCHEMA {
                recorded.insert(cut.0, payload.clone());
            }
        }
    }
    // The evidence each cites: the cut it was read at, the gaps and deferred S1 schedules of the
    // tally that read it, and the digest of its counts. Each list only grows monotonically.
    let mut cited: BTreeMap<u64, Cited> = BTreeMap::new();
    let mut gaps: Vec<(u64, u64)> = Vec::new();
    let mut s1_deferred_mode = false;
    let mut all_s1_deferred: Vec<S1Batch> = Vec::new();
    let mut all_s1_resume: Vec<S1ResumeBatch> = Vec::new();
    let mut cited_seed: Option<Option<String>> = None;
    for (cut, bytes) in &recorded {
        let record: Value = serde_json::from_slice(bytes).map_err(|e| format!("decision at {cut}: {e}"))?;
        let evidence = record.get("evidence").ok_or_else(|| format!("the decision at {cut} cites no evidence"))?;
        let at = evidence.get("cut").and_then(Value::as_u64).ok_or("evidence without its cut")?;
        let stated_seed = evidence.get("seed").and_then(Value::as_str).map(str::to_owned);
        match &cited_seed {
            None => cited_seed = Some(stated_seed),
            Some(prev) if *prev != stated_seed => {
                return Err(format!("the decision at {cut} changed evidence seed mid-tape"));
            }
            Some(_) => {}
        }
        let stated: Vec<(u64, u64)> = serde_json::from_value(
            evidence.get("gaps").cloned().ok_or("evidence without its gaps")?,
        )
        .map_err(|e| format!("evidence gaps at {cut}: {e}"))?;
        let counts = evidence.get("counts").and_then(Value::as_str).ok_or("evidence without its counts")?;
        let mode = match evidence.get("s1_mode").and_then(Value::as_str) {
            Some("deferred") => true,
            Some("sync") | None => false,
            Some(other) => return Err(format!("unknown evidence s1_mode {other:?} at {cut}")),
        };
        if !cited.is_empty() && mode != s1_deferred_mode {
            return Err(format!("the decision at {cut} changed s1_mode mid-tape"));
        }
        s1_deferred_mode = mode;
        let stated_deferred: Vec<S1Batch> = match evidence.get("s1_deferred") {
            Some(v) => serde_json::from_value(v.clone())
                .map_err(|e| format!("evidence s1_deferred at {cut}: {e}"))?,
            None => Vec::new(),
        };
        let stated_resume: Vec<S1ResumeBatch> = match evidence.get("s1_resume") {
            Some(v) => serde_json::from_value(v.clone())
                .map_err(|e| format!("evidence s1_resume at {cut}: {e}"))?,
            None => Vec::new(),
        };
        if stated.len() < gaps.len() || stated[..gaps.len()] != gaps[..] {
            return Err(format!("the decision at {cut} states gaps its predecessors' do not begin"));
        }
        if stated_deferred.len() < all_s1_deferred.len()
            || stated_deferred[..all_s1_deferred.len()] != all_s1_deferred[..]
        {
            return Err(format!(
                "the decision at {cut} states s1_deferred its predecessors' do not begin"
            ));
        }
        if stated_resume.len() < all_s1_resume.len()
            || stated_resume[..all_s1_resume.len()] != all_s1_resume[..]
        {
            return Err(format!(
                "the decision at {cut} states s1_resume its predecessors' do not begin"
            ));
        }
        gaps = stated.clone();
        all_s1_deferred = stated_deferred.clone();
        all_s1_resume = stated_resume.clone();
        let search_budget_hit = evidence
            .get("search_budget_hit")
            .and_then(Value::as_bool)
            .is_some_and(|v| v);
        cited.insert(
            *cut,
            Cited {
                at,
                gaps: stated,
                s1_deferred: stated_deferred,
                s1_resume: stated_resume,
                counts: counts.to_owned(),
                search_budget_hit,
            },
        );
    }
    let mut resume_at_cut: BTreeMap<u64, Vec<S1ResumeBatch>> = BTreeMap::new();
    for batch in &all_s1_resume {
        resume_at_cut.entry(batch.at_cut).or_default().push(batch.clone());
    }
    let mut defer_at_cut: BTreeMap<u64, Vec<S1Batch>> = BTreeMap::new();
    for batch in &all_s1_deferred {
        defer_at_cut.entry(batch.at_cut).or_default().push(batch.clone());
    }
    let wanted: std::collections::BTreeSet<u64> = cited.values().map(|c| c.at).collect();
    let mut read: BTreeMap<u64, Evidence> = BTreeMap::new();
    let mut reader = TapeReader::open(&tape).map_err(|e| format!("open tape: {e}"))?;
    let mut fold = Intake::with_blob_store(reader.blob_store());
    let mut compiler = Compiler::default().with_bodies(Some(desk::tape_bodies(reader.blob_store())));
    let mut ledger = Ledger::default();
    let mut kinds: BTreeMap<String, u64> = BTreeMap::new();
    let mut tally = Tally::with_s1_mode(s1_deferred_mode, desk::tape_bodies(reader.blob_store()))?;
    if let Some(Some(expected_seed)) = &cited_seed {
        let seed_file = state_path
            .as_ref()
            .ok_or("recorded decision cites an empirical seed; supply --state FILE")?;
        let seed = load_seed_evidence(seed_file)?;
        if seed.digest != *expected_seed {
            return Err(format!(
                "seed {} does not match recorded evidence.seed {}",
                seed.digest, expected_seed
            ));
        }
        apply_seed_evidence(&mut tally, &seed)?;
    }
    let mut gap_agreements: BTreeMap<Key, (Agreement, Vec<exact::schema::Param>)> = BTreeMap::new();
    let mut checked = 0u64;
    let mut pending = recorded.iter().peekable();
    // The chain a decision cites is the bus's through its cut; replay holds the rest of the
    // payload to the record and the chain to what was recorded.
    while let Some(env) = reader.read_next().map_err(|e| format!("read tape: {e}"))? {
        let seq = env.seq.0;
        // The tally as the recorded one ran: resumed from the view where a gap of its ended.
        if let Some(&(from, _)) = gaps.iter().find(|(_, to)| *to == seq) {
            if from == 0 {
                tally.rewards.resolve_declarations(fold.view(), &gap_agreements);
            }
            if s1_deferred_mode {
                tally.resume_deferred(fold.view(), seq)?;
            } else {
                tally.resume(fold.view(), seq)?;
            }
        }
        if s1_deferred_mode {
            if let Some(batches) = resume_at_cut.remove(&seq) {
                for batch in &batches {
                    tally.replay_s1_resume(fold.view(), batch)?;
                }
            }
            if let Some(batches) = defer_at_cut.remove(&seq) {
                for batch in &batches {
                    tally.replay_s1_batch(fold.view(), batch)?;
                }
            }
        }
        if wanted.contains(&seq) {
            read.insert(seq, tally.evidence()?);
        }
        while let Some((cut, bytes)) = pending.peek() {
            if **cut != seq {
                break;
            }
            let recorded: Value =
                serde_json::from_slice(bytes).map_err(|e| format!("decision at {cut}: {e}"))?;
            let chain = chain_of(&recorded)?;
            let Cited {
                at,
                gaps: stated,
                s1_deferred: stated_deferred,
                s1_resume: stated_resume,
                counts,
                search_budget_hit,
            } = cited.get(*cut).ok_or("a decision without its evidence")?;
            let evidence = read
                .get(at)
                .ok_or_else(|| format!("the evidence the decision at {cut} cites was never read"))?;
            if evidence.gaps != *stated
                || evidence.s1_deferred != *stated_deferred
                || evidence.s1_resume != *stated_resume
                || hex(&evidence.digest) != *counts
            {
                return Err(format!("the evidence the decision at {cut} cites is not the tape's count"));
            }
            let made = decide_at(
                fold.folded(),
                &mut compiler,
                evidence.as_ref(),
                &mut kinds,
                chain,
                &ledger,
                0,
                None,
                *search_budget_hit,
            )?
                .ok_or_else(|| format!("a decision was recorded at cut {cut} with no funded pool"))?;
            if made.record != recorded {
                return Err(format!("the decision recorded at cut {cut} differs from its replay"));
            }
            ledger.note(&made.equity, &made.at_ns);
            checked += 1;
            pending.next();
        }
        let step = fold.take(&env);
        let receipt = intake::bus::Receipt::of(&env.record);
        if gaps.iter().any(|(from, _)| *from == 0) {
            for event in &step.events {
                tally.rewards.note_declaration_event(event, &mut gap_agreements);
            }
        }
        if let Some(&(from, _)) = gaps.iter().find(|(from, to)| *from <= seq && seq < *to) {
            if from > 0 {
                tally.rewards.observe_declarations(fold.view(), &step);
            }
            for event in &step.events {
                if let Err(reason) = tally.obs.observe(event) {
                    return Err(format!("observation head replay gap: {reason}"));
                }
            }
            tally.panel.routes_mut().observe(&receipt, &step)?;
        } else if s1_deferred_mode {
            tally.step_live(&receipt, fold.folded(), &step)?;
        } else {
            tally.step(&receipt, fold.folded(), &step)?;
        }
    }
    if pending.peek().is_some() {
        return Err("a recorded decision's cut lies past the tape".into());
    }
    println!("{}", json!({"replayed": checked}));
    Ok(())
}

fn chain_of(record: &Value) -> Result<[u8; 32], String> {
    let text = record
        .get("chain")
        .and_then(Value::as_str)
        .ok_or("a decision record without its chain")?;
    if text.len() != 64 {
        return Err("a chain is 32 bytes".into());
    }
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = u8::from_str_radix(&text[2 * i..2 * i + 2], 16).map_err(|e| e.to_string())?;
    }
    Ok(out)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = match args.split_first() {
        Some((mode, rest)) => match options(rest) {
            Ok(fields) => match mode.as_str() {
                "live" => live(fields),
                "shadow" => shadow(fields),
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
            eprintln!("decide: {reason}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use view::OrderIntent;
    use super::*;
    use intake::bus::Publisher;
    use tape::{
        clock,
        record::{Direction, Record},
        store::{TapeConfig, TapeWriter},
    };

    fn scratch(label: &str) -> PathBuf {
        PathBuf::from("/tmp").join(format!(
            "sa-decide-test-{label}-{}-{}",
            std::process::id(),
            clock::now().monotonic_ns % 1_000_000
        ))
    }

    fn write_recorded_tape_and_decision(
        dir: &Path,
        gap_mode: Option<bool>,
        tamper_digest: bool,
        deferred_s1: bool,
    ) -> Result<u64, String> {
        let _ = std::fs::remove_dir_all(dir);
        let ring = dir.with_extension("ring");
        let _ = std::fs::remove_file(&ring);
        let writer = TapeWriter::open(dir, TapeConfig::unbounded())
            .map_err(|e| format!("open tape writer: {e}"))?;
        let blobs = writer.blob_store();
        let mut publisher = Publisher::new(Intake::with_blob_store(blobs.clone()));
        publisher
            .ring(&ring, 128 << 20, 1, 0)
            .map_err(|e| format!("ring: {e}"))?;
        let mut append_and_publish = |record: Record| -> Result<u64, String> {
            let env = writer
                .append(record)
                .map_err(|e| format!("append: {e}"))?;
            let seq = env.seq.0;
            publisher
                .take(&env)
                .map_err(|e| format!("publish: {e}"))?;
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
        let sources_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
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

        let gap_before = gap_mode.map(|include_inc| if include_inc { inc_seq + 1 } else { inc_seq });

        // Build live view + tally (either straight from 0, or resuming past a gap skipping declarations).
        let mut follower =
            Follower::attach(&ring, Replica::new(Some(blobs.clone()))).map_err(|e| format!("attach: {e}"))?;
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
        let mut tally = Tally::with_s1_mode(deferred_s1, desk::tape_bodies(blobs.clone()))?;
        if let Some(target) = gap_before {
            let replica = rebuild_for_tally(
                dir,
                target,
                &mut tally.rewards,
                &mut tally.obs,
                tally.panel.routes_mut(),
            )?;
            let mut f = Follower::attach(&ring, replica).map_err(|e| format!("attach gap: {e}"))?;
            if deferred_s1 {
                tally.resume_deferred(f.view(), target)?;
            } else {
                tally.resume(f.view(), target)?;
            }
            while let Followed::Step(applied) = f.poll().map_err(|s| format!("poll gap: {s:?}"))? {
                if deferred_s1 {
                    tally.step_live(&applied.receipt, f.folded(), &applied.outcome)?;
                } else {
                    tally.step(&applied.receipt, f.folded(), &applied.outcome)?;
                }
            }
            if deferred_s1 {
                tally.drain_s1_budget(f.view(), Duration::from_secs(5))?;
            }
        } else {
            let mut f = Follower::attach(&ring, Replica::new(Some(blobs.clone())))
                .map_err(|e| format!("attach straight: {e}"))?;
            assert_eq!(f.resumes_at(), 0, "straight test ring must not wrap");
            while let Followed::Step(applied) = f.poll().map_err(|s| format!("poll straight: {s:?}"))? {
                if deferred_s1 {
                    tally.step_live(&applied.receipt, f.folded(), &applied.outcome)?;
                } else {
                    tally.step(&applied.receipt, f.folded(), &applied.outcome)?;
                }
            }
            if deferred_s1 {
                tally.drain_s1_budget(f.view(), Duration::from_secs(5))?;
            }
        }

        let mut evidence = tally.evidence()?;
        // Real PMUS fixture has 8 periods across 4 markets: 7 resolve immediately (2 explicit-end,
        // 3 daily_event recurring Eastern-day pools, 1 early, 1 day_of); 1 live waits on market close.
        assert_eq!(
            evidence.rewards.programs(),
            7,
            "7 of 8 real PMUS fixture programs must resolve (refusals: {:?})",
            evidence.rewards.refusal_counts()
        );
        if tamper_digest {
            evidence.digest[0] ^= 0xff;
        }
        let mut compiler = Compiler::default().with_bodies(Some(desk::tape_bodies(blobs.clone())));
        let mut kinds = BTreeMap::new();
        let ledger = Ledger::default();
        let cut = follower.view().cut_u64();
        let made = decide_at(
            follower.folded(),
            &mut compiler,
            evidence.as_ref(),
            &mut kinds,
            chain,
            &ledger,
            0,
            None,
            false,
        )?
        .ok_or_else(|| {
            let bankroll = BankrollState::from_view(follower.folded(), &mut compiler, numeraire());
            let diag: Vec<String> = follower
                .view()
                .accounts()
                .values()
                .map(|l| {
                    let f = match follower.view().check_funded(&l.origin, &l.account, &l.asset, &Q::zero()) {
                        exact::funding::Funded::Admits { .. } => "Admits",
                        exact::funding::Funded::Short { .. } => "Short",
                        exact::funding::Funded::Invalid { reason } => match reason {
                            exact::funding::FundingInvalid::ConservationRefused => "ConservationRefused",
                            exact::funding::FundingInvalid::BalanceMissing => "BalanceMissing",
                            exact::funding::FundingInvalid::ReserveMissing => "ReserveMissing",
                            exact::funding::FundingInvalid::ReserveNegative => "ReserveNegative",
                            exact::funding::FundingInvalid::DebitMissing => "DebitMissing",
                            exact::funding::FundingInvalid::DebitNegative => "DebitNegative",
                        },
                    };
                    let cov = follower.view().keeper_coverage(&l.origin, &l.account, &l.asset);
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
        let payload = serde_json::to_vec(&made.record).map_err(|e| e.to_string())?;
        writer
            .append(Record::EconomicDecision {
                cut: tape::record::Seq(cut),
                schema: ECONOMIC_INLINE_SCHEMA,
                payload,
            })
            .map_err(|e| format!("append decision: {e}"))?;
        writer.flush().map_err(|e| format!("flush decision: {e}"))?;
        let _ = std::fs::remove_file(&ring);
        Ok(cut)
    }

    #[test]
    fn live_tally_evidence_and_gap_rebuilds_replay_byte_identical_and_reject_tampering() {
        let d_straight = scratch("straight");
        write_recorded_tape_and_decision(&d_straight, None, false, false).expect("write straight");
        let mut args = BTreeMap::new();
        args.insert("--tape".into(), d_straight.display().to_string());
        replay(args).expect("straight replay must pass");
        let _ = std::fs::remove_dir_all(&d_straight);

        // Live time-sliced deferred System One mode (straight burst + mid-tape deferred resume):
        // ring-drain never blocks on System One and replay matches bit-for-bit.
        let d_def = scratch("deferred-straight");
        write_recorded_tape_and_decision(&d_def, None, false, true).expect("write deferred straight");
        let mut args = BTreeMap::new();
        args.insert("--tape".into(), d_def.display().to_string());
        replay(args).expect("deferred straight replay must pass");
        let _ = std::fs::remove_dir_all(&d_def);

        let d_def_gap = scratch("deferred-gap");
        write_recorded_tape_and_decision(&d_def_gap, Some(true), false, true)
            .expect("write deferred gap");
        let mut args = BTreeMap::new();
        args.insert("--tape".into(), d_def_gap.display().to_string());
        replay(args).expect("deferred gap replay must pass");
        let _ = std::fs::remove_dir_all(&d_def_gap);

        // Mid-tape gap skipping declarations up to `inc_seq`: rebuild_for_tally recovers
        // RestingReward rules and step reads the PMUS fixture, matching the exact decision & digest.
        let d_gap = scratch("gap");
        write_recorded_tape_and_decision(&d_gap, Some(false), false, false).expect("write gap");
        let mut args = BTreeMap::new();
        args.insert("--tape".into(), d_gap.display().to_string());
        replay(args).expect("gap replay must pass");
        let _ = std::fs::remove_dir_all(&d_gap);

        // Mid-tape gap skipping BOTH declarations AND the incentive record itself:
        // rebuild_for_tally recovers all 7 programs during 0..target and replay matches identically.
        let d_gap_all = scratch("gap-all");
        write_recorded_tape_and_decision(&d_gap_all, Some(true), false, false)
            .expect("write gap all");
        let mut args = BTreeMap::new();
        args.insert("--tape".into(), d_gap_all.display().to_string());
        replay(args).expect("gap-all replay must pass");
        let _ = std::fs::remove_dir_all(&d_gap_all);

        // Adversarial control: tampering with the evidence count digest must fail replay.
        let d_tamper = scratch("tamper");
        let cut = write_recorded_tape_and_decision(&d_tamper, Some(false), true, true)
            .expect("write tamper");
        let mut args = BTreeMap::new();
        args.insert("--tape".into(), d_tamper.display().to_string());
        let err = replay(args).expect_err("tampered evidence digest must fail replay");
        assert_eq!(
            err,
            format!("the evidence the decision at {cut} cites is not the tape's count"),
            "unexpected error: {err}"
        );
        let _ = std::fs::remove_dir_all(&d_tamper);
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
        assert!(ledger.rate(&eq0, &t0).unwrap().is_zero());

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
            ledger.rate(&eq1, &t1).unwrap().is_zero(),
            "second venue establishing must never create fake trading growth"
        );
        ledger.note(&eq1, &t1);
        assert!(ledger.rate(&eq1, &t1).unwrap().is_zero());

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
            ledger.rate(&eq_cancel, &t1b).unwrap().is_zero(),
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
        assert!(ledger.rate(&eq2, &t2).unwrap().is_positive());
    }

    #[test]
    fn established_capital_stays_in_the_denominator_when_an_account_empties() {
        use desk::outcome::world::PoolAccount;
        let pool = |account: &str, amount| PoolAccount {
            origin: "kalshi".into(),
            account: account.into(),
            asset: numeraire(),
            available_cash: Q::from_u64(amount),
            numeraire_rate: Q::one(),
            maintenance_floor: Q::zero(),
        };
        let equity = |a, b| {
            let state = BankrollState::new(
                numeraire(),
                vec![pool("a", a), pool("b", b)],
                vec![],
                vec![],
            )
            .unwrap();
            account_equity(&View::default(), &state)
        };
        let mut ledger = Ledger::default();
        ledger.note(&equity(100, 100), &Q::zero());
        let later = Q::from_u64(3_600_000_000_000);
        let rate = |eq: AccountEquity| ledger.rate(&eq, &later).unwrap();
        // Consolidating cash creates no growth. A loss cannot become a gain merely
        // because the losing account reached zero.
        assert!(rate(equity(200, 0)).is_zero());
        assert!(rate(equity(110, 0)).is_zero());
        assert!(rate(equity(110, 1)).is_zero());
        // Given the same opening balances, every split of $210 earns the same rate.
        let growth = rate(equity(100, 110));
        assert!(growth.is_positive());
        for a in 0..=210 {
            assert!(rate(equity(a, 210 - a)) == growth);
        }
        // A missing account is not a confirmed zero. Until its balance is available
        // the incomplete comparison cannot raise the capital charge.
        let mut incomplete = equity(210, 0);
        incomplete.remove(&("kalshi".into(), "b".into()));
        assert!(rate(incomplete).is_zero());
        assert!(rate(equity(210, 0)) == growth);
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
            taker_fee: exact::fees::FeeSchedule::Zero,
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
            quotation_multiplier: None,
        };
        (
            Arc::new(desk::markout::cash::Venue::Claim(terms)),
            Arc::new(settlement),
        )
    }

    fn dispatched_intent(leg: &Leg) -> OrderIntent {
        let mut bytes = Vec::new();
        order_entry(leg).unwrap().encode(&mut bytes);
        let Act::Enter {
            intent,
            quantity,
            limit,
            ..
        } = view::encoding::decode_all::<Act>(&bytes).unwrap()
        else {
            panic!("expected a venue order")
        };
        assert!(quantity == leg.quantity && limit == leg.limit);
        assert!(intent.yes_side() == leg.side);
        intent
    }

    #[test]
    fn dispatch_preserves_all_four_binary_intents_and_the_yes_limit() {
        use desk::outcome::{Course, Order};
        use exact::schema::BookLevel;
        use intake::admission::LimitMode;

        // Independent YES and NO quotes on a recorded ETH book. Zero fees here isolate
        // principal: YES costs 37¢ and sells for 36¢, NO costs 64¢ and sells for 63¢.
        let rows: Vec<Value> =
            serde_json::from_str(include_str!("../outcome/eth_leg.json")).unwrap();
        let book: Value = serde_json::from_str(rows[0]["body"].as_str().unwrap()).unwrap();
        let market = &book["markets"][0];
        let price =
            |field: &str| intake::forecast::number(market[field].as_str().unwrap()).unwrap();
        let listing = (
            b"kalshi market".to_vec(),
            market["ticker"].as_str().unwrap().as_bytes().to_vec(),
        );
        let (venue, settlement) =
            test_binary_venue_and_settlement("kalshi", &listing, true, PosQ::one());
        let ask = price("yes_ask_dollars");
        let bid = price("yes_bid_dollars");
        let open = |side, limit: &Q| {
            Leg::claim(
                Order {
                    origin: "kalshi".into(),
                    listing: listing.clone(),
                    side,
                    mode: LimitMode::IOC,
                    limit: limit.clone(),
                    quantity: Q::one(),
                    closing: false,
                },
                venue.clone(),
                settlement.clone(),
            )
            .unwrap()
        };
        let yes = open(Side::Buy, &ask);
        let no = open(Side::Sell, &bid);
        let sell_yes = yes.close_leg(&Q::one(), &bid, LimitMode::IOC).unwrap();
        let sell_no = no.close_leg(&Q::one(), &ask, LimitMode::IOC).unwrap();
        for (leg, expected, principal) in [
            (yes, OrderIntent::BuyLong, ask.neg()),
            (sell_yes, OrderIntent::SellLong, bid),
            (no, OrderIntent::BuyShort, price("no_ask_dollars").neg()),
            (sell_no, OrderIntent::SellShort, price("no_bid_dollars")),
        ] {
            let intent = dispatched_intent(&leg);
            assert_eq!(intent, expected);
            let filled = leg
                .cash(&Course {
                    slices: &[BookLevel {
                        price: leg.limit.clone(),
                        qty: Q::one(),
                    }],
                    role: view::TermRole::Taker,
                    unit: None,
                })
                .unwrap();
            assert!(filled.postings[0].amount == principal);
            assert_eq!(intent.is_buy(), principal.is_negative());
        }
    }

    #[test]
    fn delivery_dispatches_two_way_asset_orders_and_a_transfer_is_not_an_order() {
        use desk::{markout::cash::Venue, outcome::Order};
        use exact::name::Asset;
        use intake::admission::LimitMode;

        let listing = (b"coinbase product".to_vec(), b"BTC-USD".to_vec());
        let (venue, _) = test_binary_venue_and_settlement("coinbase", &listing, true, PosQ::one());
        let mut terms = venue.terms().clone();
        terms.is_binary = false;
        terms.full_payout = None;
        let usd = Asset::of(Name::of(b"asset", b"USD"));
        let exchange = view::AssetExchange {
            base: Asset::of(Name::of(b"asset", b"BTC")),
            quote: usd.clone(),
            units: Q::one(),
            fee_asset: usd.clone(),
        };
        let buy = Leg::delivery(
            Order {
                origin: "coinbase".into(),
                listing,
                side: Side::Buy,
                mode: LimitMode::IOC,
                limit: Q::one(),
                quantity: Q::one(),
                closing: false,
            },
            Arc::new(Venue::Delivery(terms, exchange)),
        )
        .unwrap();
        let sell = buy.close_leg(&Q::one(), &Q::one(), LimitMode::IOC).unwrap();
        assert_eq!(dispatched_intent(&buy), OrderIntent::BuyLong);
        assert_eq!(dispatched_intent(&sell), OrderIntent::SellLong);
        assert!(buy.funding_asset().unwrap() == buy.asset().unwrap());
        assert!(sell.funding_asset().unwrap() != sell.asset().unwrap());
        let transfer = Leg::transfer(
            "coinbase".into(),
            "kalshi".into(),
            (b"rail".to_vec(), b"USD".to_vec()),
            scoped_key(usd.id()),
            Q::one(),
            Q::zero(),
            reading::outcome::Schedule::default(),
        )
        .unwrap();
        assert!(order_entry(&transfer).is_err());
    }

    #[test]
    fn quote_guards_emit_own_book_and_exact_fixing_stream_break_even_for_resting_orders() {
        use desk::outcome::{Leg, Order};
        use exact::{
            amount::ScalarExpr as E,
            instant::{Precision, UtcInstant},
            name::{Asset, Clock, Party, Quantity, Scoped},
            num::{Int, Mag},
            schema::ParamValue,
            unit::{Denominator, Dimension, UnitSpec},
        };
        use intake::admission::LimitMode;
        use reading::formula::{Bindings, Clock as FClock, Flow, FlowKey as FKey, Graph};
        use reading::semantic::{
            determination::{port_name, Port},
            egraph::{ClaimKey, ClauseId, CoordSpan, LoweredReading},
            model::ByteSpan,
            observed::ReadFixing,
        };
        use view::terms::{Fixing, Operator, PublishedSeries};
        use view::Event;

        let q = |n: u64, d: u64| Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(d).unwrap());
        let usd = UnitSpec::of(
            Dimension::Asset {
                asset: Asset::of(Scoped::of(b"asset", b"USD")),
            },
            Denominator::One,
            PosQ::one(),
        );
        let inst = |ms: i64| {
            UtcInstant::on(
                Clock::of(Scoped::of(b"clock", b"cfbenchmarks")),
                Int::of(
                    Sign::Pos,
                    Mag::from_u128(u128::from(ms.unsigned_abs()) * 1_000_000),
                ),
                Precision::of(PosMag::from_u64(1_000_000).unwrap()),
            )
        };
        let mut obs = ObservationHead::new(&source_risk(1));
        let spot_50k = Q::from_u64(50_000);
        // Feed 119 seconds (t = 1_000..=119_000 ms) so variance + 59 observed window seconds exist.
        // At now = 119_000 ms for a 60s window ending at 121_000 ms ([61_000, 120_000]), 59 seconds
        // (61_000..=119_000) are observed at 50_000 and 1 second (120_000) is unpublished.
        for s in 1..=119i64 {
            let v = if s == 10 {
                Q::from_u64(50_010)
            } else {
                spot_50k.clone()
            };
            obs.observe(&Event::StreamTick {
                party: Party::of(Scoped::of(b"publisher", b"cf benchmarks")),
                quantity: Quantity::of(Scoped::of(b"cf benchmarks", b"BRTI")),
                stream_label: "BRTI".into(),
                value: v,
                unit: usd.clone(),
                valid_at: Some(inst(s * 1000)),
            })
            .unwrap();
        }
        let p_key = |n: &[u8]| (b"parameter".to_vec(), n.to_vec());
        let name_val = |code: &[u8]| ParamValue::Quantity {
            quantity: Quantity::of(Scoped::of(b"observation value", code)),
        };
        let fixing = Fixing {
            series: PublishedSeries {
                publisher: (b"publisher".to_vec(), b"cf benchmarks".to_vec()),
                id: "BRTI".into(),
            },
            operators: vec![
                Operator {
                    op: (b"operator".to_vec(), b"trailing_mean".to_vec()),
                    params: [
                        (p_key(b"end"), ParamValue::Instant { value: inst(121_000) }),
                        (p_key(b"seconds"), ParamValue::Scalar { value: Q::from_u64(60) }),
                        (p_key(b"interval"), name_val(b"start_closed_end_open")),
                    ]
                    .into_iter()
                    .collect(),
                },
                Operator {
                    op: (b"operator".to_vec(), b"round".to_vec()),
                    params: [
                        (p_key(b"places"), ParamValue::Scalar { value: Q::from_u64(2) }),
                        (p_key(b"mode"), name_val(b"nearest")),
                    ]
                    .into_iter()
                    .collect(),
                },
            ],
        };
        let graph = Graph {
            requirements: Vec::new(),
            flows: vec![Flow {
                key: FKey {
                    obligation: "pay".into(),
                    asset: (b"asset".to_vec(), b"USD".to_vec()),
                    observation: FClock::Event("close".into()),
                    due: FClock::Event("settle".into()),
                },
                when: E::IfLe {
                    a: Box::new(E::Input {
                        name: port_name(Port::Slot(0)),
                    }),
                    b: Box::new(E::Input {
                        name: port_name(Port::Stated),
                    }),
                    when_le: Box::new(E::Const { value: Q::one() }),
                    otherwise: Box::new(E::Const { value: Q::zero() }),
                },
                amount: E::Const { value: Q::one() },
                evidence: Vec::new(),
            }],
        };
        let mut fixed = Bindings::new();
        fixed.insert(port_name(Port::Slot(0)), spot_50k);
        let span = CoordSpan::new("test".into(), ByteSpan { start: 0, end: 1 }).unwrap();
        let lowered = LoweredJointRelation {
            coordinate_classes: BTreeMap::new(),
            claims: vec![LoweredClaim {
                claim: ClaimKey {
                    registry: "kalshi market".into(),
                    code: "KXBTCD-TEST".into(),
                },
                clause: ClauseId::new("test".into(), ByteSpan { start: 0, end: 1 }).unwrap(),
                edge: "e".into(),
                construction: None,
                basis: None,
                observation: span,
                fixed,
                slots: 1,
                programs: vec![graph.clone()],
                reading: LoweredReading::Collapsed { program: graph },
                observation_term: Some(ReadFixing {
                    fixing,
                    basis: None,
                }),
            }],
            factors: Vec::new(),
            credal_factors: Vec::new(),
            walls: Vec::new(),
            credal_walls: Vec::new(),
            normative_programs: Vec::new(),
            unlowered: Vec::new(),
        };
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
        let now = inst(119_000);
        // 1. Immediate take gets zero guards.
        let ioc = make_leg(Side::Buy, LimitMode::IOC, q(55, 100));
        assert!(quote_guards_for_leg(&ioc, &lowered, &obs, &now).is_empty());

        // 2. Resting buy at 0.45 gets BOTH own-book guard (low=0.45) AND exact BRTI stream guard
        //    (low = 60 * 49999.995 - 59 * 50000 = 49999.70).
        let resting_buy = make_leg(Side::Buy, LimitMode::POST_ONLY, q(45, 100));
        let guards = quote_guards_for_leg(&resting_buy, &lowered, &obs, &now);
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
        use desk::outcome::world::{BankrollState, ClaimEntry, HeldClaim, PoolAccount, WorldDomain};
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
            domain,
            inventory: Arc::new(view::liquidity::LiquidityInventory::default()),
            reserved_uses: Arc::new(Vec::new()),
            alternatives: vec![Alternative::hold(), unwind_alt],
            holdings: vec![0],
            working: Vec::new(),
            now: now.clone(),
        };
        let scoped = Scoped {
            cut: 1,
            chain: [0u8; 32],
            menus: vec![menu],
            refusals: BTreeMap::new(),
            timing: BTreeMap::new(),
        };
        // Populate `Fills` with BOTH 1-lot trials (`min_size_tier = 1`) AND 100-lot trials
        // (`min_size_tier = 3`): the 25-lot PMUS unwind must clear tier 3 cleanly and win.
        let mut fills = Fills::default();
        fills.kinds.insert(
            FillKind {
                origin: "polymarket-us".into(),
                buy: false,
                immediate: true,
                post_only: false,
                through: Some("0".into()),
                spread: Some("1/50".into()),
                min_size_tier: 1,
            },
            FillCount {
                first: 0,
                labels: 100,
                whole: 99,
                paid_labels: 0,
                paid_whole: 0,
                unpaid_labels: 0,
                unpaid_whole: 0,
                least: Q::one(),
            },
        );
        fills.kinds.insert(
            FillKind {
                origin: "polymarket-us".into(),
                buy: false,
                immediate: true,
                post_only: false,
                through: Some("0".into()),
                spread: Some("1/50".into()),
                min_size_tier: 3,
            },
            FillCount {
                first: 1,
                labels: 100,
                whole: 99,
                paid_labels: 0,
                paid_whole: 0,
                unpaid_labels: 0,
                unpaid_whole: 0,
                least: Q::from_u64(100),
            },
        );
        let mut folded = Folded::default();
        let listing_ag = Agreement::of(NScoped::of(b"polymarket-us market", b"pmus-test-mkt"));
        let book_event = view::Event::BookSnapshot {
            origin: "polymarket-us".into(),
            stream_id: 1,
            listing: listing_ag,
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

        let (fill_laws, refusals) = fills
            .laws(&folded, &scoped, &source_risk(3), &CredalSet { laws: Vec::new() })
            .expect("fills.laws");
        assert!(
            !fill_laws.laws.is_empty(),
            "25-lot unwind must get a fill law from k=5 despite 1-lot trials (refusals: {refusals:?})"
        );
        let mut rates = BTreeMap::new();
        rates.insert(("polymarket-us".into(), usd), Q::zero());
        let priced =
            desk::outcome::joint::decide_priced(&scoped, &bankroll, &fill_laws, &rates)
                .expect("decide_priced");
        let lowered = LoweredJointRelation {
            coordinate_classes: BTreeMap::new(),
            claims: Vec::new(),
            factors: Vec::new(),
            credal_factors: Vec::new(),
            walls: Vec::new(),
            credal_walls: Vec::new(),
            normative_programs: Vec::new(),
            unlowered: Vec::new(),
        };
        let obs = ObservationHead::new(&source_risk(1));
        let reqs = requests(
            &priced.joint,
            &priced.decision,
            &bankroll,
            &lowered,
            &obs,
            &now,
            [0u8; 32],
            [0u8; 32],
            1,
            0,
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
        assert!(reqs[0].guards.is_empty(), "IOC unwind must emit no resting guards");
    }

    #[test]
    fn seed_evidence_persists_warm_loads_and_rejects_tamper() {
        use desk::outcome::fills::{Count as FillCount, Kind as FillKind};
        use desk::outcome::reward::{Count as RewCount, Kind as RewKind};

        let mut t1 = Tally::new_live(desk::tape_bodies(tape::blob::BlobStore::new(std::env::temp_dir().join("decide-seed-test-blobs")))).unwrap();
        let fk = FillKind {
            origin: "polymarket-us".into(),
            buy: false,
            immediate: true,
            post_only: false,
            through: Some("0".into()),
            spread: Some("1/50".into()),
            min_size_tier: 2,
        };
        t1.fills.kinds.insert(
            fk.clone(),
            FillCount {
                first: 0,
                labels: 80,
                whole: 78,
                paid_labels: 10,
                paid_whole: 9,
                unpaid_labels: 12,
                unpaid_whole: 11,
                least: Q::from_u64_ratio(Sign::Pos, 25, PosMag::from_u64(2).unwrap()),
            },
        );
        let rk = RewKind {
            origin: "kalshi".into(),
            buy: true,
            octave: 6,
            tail_price: true,
            spread_tier: Some(0),
        };
        t1.rewards.kinds.insert(
            rk.clone(),
            RewCount {
                first: 0,
                windows: 120,
                filled: 1,
                retained: 65_000 * 119,
            },
        );
        t1.cut = 42_000;

        let path = scratch("seed").with_extension("state.json");
        let seed = snapshot_seed_evidence(&t1);
        save_seed_evidence(&path, &seed).expect("save seed");
        let loaded = load_seed_evidence(&path).expect("load seed");
        assert_eq!(loaded.digest, seed.digest);

        let mut t2 = Tally::new_live(desk::tape_bodies(tape::blob::BlobStore::new(std::env::temp_dir().join("decide-seed-test-blobs")))).unwrap();
        let d = apply_seed_evidence(&mut t2, &loaded).expect("apply seed");
        assert_eq!(hex(&d), seed.digest);
        assert_eq!(t2.fills.kinds.get(&fk).unwrap().labels, 80);
        assert!(
            t2.fills.kinds.get(&fk).unwrap().least
                == Q::from_u64_ratio(Sign::Pos, 25, PosMag::from_u64(2).unwrap())
        );
        assert_eq!(t2.rewards.kinds.get(&rk).unwrap().windows, 120);

        // Adversarial control: tampering with persisted counts must fail digest verification.
        let mut tampered = loaded;
        tampered.rewards[0].1.filled = 99;
        assert!(apply_seed_evidence(&mut t2, &tampered).is_err());
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn post_compute_order_deadlines_never_expire_after_slow_decision() {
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
            },
        ];
        let before = tape::clock::now().monotonic_ns;
        stamp_post_compute_deadlines(&mut reqs).expect("stamp deadlines");
        assert!(
            reqs[0].deadline_monotonic_ns >= before + 2_000_000_000,
            "IOC deadline must sit >=2s after post-compute clock"
        );
        assert!(
            reqs[1].deadline_monotonic_ns >= before + 5_000_000_000,
            "resting quote deadline must sit >=5s after post-compute clock"
        );
        assert!(reqs[1].deadline_monotonic_ns > reqs[0].deadline_monotonic_ns);
    }
}
