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
    joint::{decide_priced, orders, Decision, Joint, Priced, Source, Tier},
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
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs::File,
    io::{BufWriter, Write},
    path::{Path, PathBuf},
    process::ExitCode,
    sync::{
        atomic::{AtomicBool, Ordering},
        Arc, Condvar, Mutex,
    },
    time::{Duration, Instant},
};
use tape::{
    record::{Record, ECONOMIC_INLINE_SCHEMA},
    store::TapeReader,
    submission::Submitter,
};
use view::{encoding::Encoded, scoped_key, Act, DecisionRef, Folded, Key, OrderIntent, OrderRequest, View};

/// Match `capture`'s multi-threaded allocator so `decide live`'s 3 threads (Ring-Tip, Decider,
/// Tally) free across threads without glibc arena retention (~40% lower RSS on live tapes).
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

const USAGE: &str = "decide live --ring RING --tape TAPE --report FILE\n\
                     decide shadow --tape TAPE --report FILE [--from RECORD] [--until RECORD]\n\
                     decide replay --tape TAPE";

/// The numeraire the bankroll is counted in.
fn numeraire() -> Key {
    // classified(owner_directive): the desk's bankroll is counted in US dollars
    scoped_key(exact::name::Asset::of(Name::of(b"asset", b"USD")).id())
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// What the desk's earlier decisions say of its capital: the cash and time of the first and of
/// the latest, from which the rate a locked dollar forgoes is measured.
#[derive(Clone, Default)]
struct Ledger {
    first: Option<(Q, Q)>,
}

impl Ledger {
    /// Note a decision's cash and time (nanoseconds of the UTC clock).
    fn note(&mut self, cash: &Q, at_ns: &Q) {
        if self.first.is_none() && cash.is_positive() {
            self.first = Some((cash.clone(), at_ns.clone()));
        }
    }

    /// The realized log growth per second from the first decision to `cash` at `at_ns`, at its
    /// lower enclosure; zero before any, and never below zero.
    fn rate(&self, cash: &Q, at_ns: &Q) -> Result<Q, String> {
        let Some((first_cash, first_ns)) = &self.first else {
            return Ok(Q::zero());
        };
        let elapsed = at_ns.sub(first_ns);
        if !elapsed.is_positive() || !cash.is_positive() {
            return Ok(Q::zero());
        }
        let ratio = cash.over(Sign::Pos, &positive(first_cash)?);
        // classified(wire_fact): enclosure terms of the realized growth's logarithm
        let Opt::Some { value } = log_interval(&ratio, 32) else {
            return Err("the bankroll's growth has no logarithm".into());
        };
        let seconds = elapsed.over(Sign::Pos, &PosQ::whole(PosMag::from_u64(1_000_000_000).ok_or("ns")?));
        Ok(value.lower.max(&Q::zero()).over(Sign::Pos, &positive(&seconds)?))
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

/// The intent of an order by its side and whether it closes a held claim.
fn intent(leg: &Leg) -> OrderIntent {
    match (leg.side, leg.closing) {
        (Side::Buy, false) => OrderIntent::BuyLong,
        (Side::Sell, true) => OrderIntent::SellLong,
        (Side::Sell, false) => OrderIntent::SellShort,
        (Side::Buy, true) => OrderIntent::BuyShort,
    }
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
    cash: Q,
    at_ns: Q,
    /// Seconds each stage took: no fact of the tape, so never in the record.
    timing: Value,
}

fn ratio(q: &Q) -> String {
    format_ratio(q)
}

/// The decision at the view's cut: a pure function of the view, the chain and the ledger. `None`
/// where no pool is funded: there is nothing to decide with.
#[allow(clippy::too_many_arguments)]
fn decide_at(
    view: &Folded,
    compiler: &mut Compiler,
    evidence: &Evidence,
    kinds: &mut BTreeMap<String, u64>,
    chain: [u8; 32],
    ledger: &Ledger,
    deadline_monotonic_ns: u64,
) -> Result<Option<Made>, String> {
    let cut = view.cut_u64();
    if evidence.cut > cut {
        return Err("evidence read past the decision's cut".into());
    }
    let (lowered, fills, rewards) = (&evidence.lowered, &evidence.fills, &evidence.rewards);
    let now = view.current_utc().ok_or("the view has no clock")?;
    let at_ns = now.ticks_ns().to_q();
    let bankroll = BankrollState::from_view(view, compiler, numeraire())?;
    if bankroll.pools.is_empty() {
        return Ok(None);
    }
    let cash = bankroll.total_liquid_numeraire()?.to_q();
    let rate = ledger.rate(&cash, &at_ns)?;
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
    let (obs_laws, obs_refused) = obs.laws(lowered, &scoped, &now, kinds)?;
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
    } = decide_priced(&scoped, &bankroll, &credal, &rates)?;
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
    let requests = requests(&joint, &decision, &bankroll, menu, chain, cut, deadline_monotonic_ns)?;
    let mut record = record(&joint, &decision, &scoped, menu, chain, cut, &cash, &at_ns, &rate, &requests);
    record["system_one"] = lowered_summary(&evidence.census, lowered, &credal);
    record["evidence"] = json!({
        "cut": evidence.cut,
        "gaps": evidence.gaps,
        "counts": hex(&evidence.digest),
    });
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
        cash,
        at_ns,
        timing,
    }))
}

#[allow(clippy::too_many_arguments)]
fn requests(
    joint: &Joint,
    decision: &Decision,
    bankroll: &BankrollState,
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
        out.push(OrderRequest {
            client_order_id: id(column, leg_index),
            origin: leg.origin.clone(),
            account: account(&leg.origin, &leg.asset()?),
            act: Act::Enter {
                listing: Agreement::of(Name::of(&leg.listing.0, &leg.listing.1)),
                intent: intent(&leg),
                quantity: leg.quantity.clone(),
                limit: leg.limit.clone(),
                immediate: leg.mode.immediate(),
                post_only: leg.mode.post_only,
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
    lowered: LoweredJointRelation,
    census: Value,
    obs: ObservationHead,
    fills: Fills,
    rewards: Rewards,
    /// The digest of the counts, which a replay's own count must equal.
    digest: [u8; 32],
}

/// Everything that is counted beside the view, off the path that follows the ring: System One's
/// incremental fold (`ce70fac7`), the observation head over published fixing series, the markout
/// fold (at measured arrival delays only), the marginal + settlement-conditioned fill counts, and
/// the counts of what a resting quote retains of its reward at each program's anchor.
struct Tally {
    one: SystemOne,
    kept: Option<LoweredJointRelation>,
    obs: ObservationHead,
    panel: Markout,
    fills: Fills,
    rewards: Rewards,
    gaps: Vec<(u64, u64)>,
    /// The next record to take.
    cut: u64,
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
    fn new() -> Result<Self, String> {
        Ok(Self {
            one: SystemOne::new(SYSTEM_ONE)?,
            kept: None,
            obs: ObservationHead::new(&source_risk(1)),
            // Only issue counterfactual orders on routes with a measured delay, at that arrival
            // horizon alone (zero wasted burst work before latency reports arrive).
            panel: Markout::new(vec![1], Routes::default())?
                .fills_alone()
                .one_at_a_time()
                .at_arrival_only(),
            fills: Fills::default(),
            rewards: Rewards::default(),
            gaps: Vec::new(),
            cut: 0,
        })
    }

    /// Take one step, after the view has taken it.
    fn step(
        &mut self,
        env: &tape::record::Envelope,
        view: &Folded,
        step: &intake::FoldOutcome,
    ) -> Result<(), String> {
        self.one.apply_transition(view, &step.events)?;
        for event in &step.events {
            if let Err(reason) = self.obs.observe(event) {
                return Err(format!("observation head: {reason}"));
            }
        }
        self.panel.routes_mut().observe(env, step)?;
        let items = self.panel.step(view, &step.transition)?;
        for item in &items {
            self.fills.observe(item, self.panel.routes_mut());
        }
        self.fills.observe_settlement(view, step);
        self.rewards.observe(view, step);
        self.cut = step.cut.checked_add(1).ok_or("the tape's last record")?;
        Ok(())
    }

    /// Resume at record `to` from `view` as it stands there, the records since the last one
    /// taken not having been: System One is read from the view (every listing and determination
    /// it holds, in the order of the records that established them), the counts stand, and the
    /// orders and quotes followed across the gap are let go.
    fn resume(&mut self, view: &View, to: u64) -> Result<(), String> {
        let mut one = SystemOne::new(SYSTEM_ONE)?;
        one.read_view(view)?;
        self.one = one;
        self.kept = None;
        self.panel.interrupt(to);
        self.fills.interrupt();
        self.rewards.interrupt();
        if to > self.cut {
            self.gaps.push((self.cut, to));
        }
        self.cut = to;
        Ok(())
    }

    fn evidence(&mut self) -> Result<Evidence, String> {
        let lowered = match &mut self.kept {
            Some(kept) => {
                let (scope, changed) = self.one.take_changed()?;
                if !scope.is_empty() {
                    kept.replace(&scope, changed);
                }
                self.one.state_current(kept);
                clone_lowered(kept)
            }
            None => {
                let lowered = self.one.lowered()?;
                self.one.track_changes();
                let copy = clone_lowered(&lowered);
                self.kept = Some(lowered);
                copy
            }
        };
        let census = self.one.census();
        let obs = self.obs.snapshot();
        let fills = self.fills.counts();
        let rewards = self.rewards.counts();
        let mut h = Sha256::new();
        h.update(obs.digest());
        h.update(fills.digest());
        h.update(rewards.digest());
        Ok(Evidence {
            cut: self.cut,
            gaps: self.gaps.clone(),
            lowered,
            census: json!({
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
            }),
            obs,
            fills,
            rewards,
            digest: h.finalize().into(),
        })
    }
}

/// What the tally's thread and the ring's follower share: the latest evidence, whether a
/// fresher one is wanted, and why the tally stopped if it has.
struct Shared {
    latest: Mutex<Option<Arc<Evidence>>>,
    wanted: AtomicBool,
    stopped: Mutex<Option<String>>,
}

/// The tally's own thread: its own follower and replica on the ring, so nothing it does is on
/// the path that keeps the decider's view at the ring's tip. It takes every step it can; where
/// the ring passes it, it resumes from the tape at the ring's cut and states the gap. Whenever
/// evidence is wanted it reads it at the step it has reached.
fn tally(ring: &Path, tape: &Path, shared: &Shared) -> Result<(), String> {
    let blobs = TapeReader::open(tape).map_err(|e| format!("open tape: {e}"))?.blob_store();
    let mut follower =
        Follower::attach(ring, Replica::new(Some(blobs))).map_err(|e| format!("ring: {e}"))?;
    let mut tally = Tally::new()?;
    if follower.resumes_at() > 0 {
        let replica = rebuild_for_tally(tape, follower.resumes_at(), &mut tally.rewards, &mut tally.obs)?;
        follower.resume(replica);
        tally.resume(follower.view(), follower.resumes_at())?;
    }
    let mut behind = TapeReader::open(tape).map_err(|e| format!("open tape: {e}"))?;
    let mut level = false;
    loop {
        let followed = if level {
            follower.wait().map_err(|s| format!("ring stopped: {s:?}"))?
        } else {
            follower.poll().map_err(|s| format!("ring stopped: {s:?}"))?
        };
        level = false;
        match followed {
            Followed::Step(applied) => {
                let env = record_at(&mut behind, applied.outcome.cut)?;
                tally.step(&env, follower.folded(), &applied.outcome)?;
            }
            Followed::Gap { .. } => {
                let replica = rebuild_for_tally(tape, follower.resumes_at(), &mut tally.rewards, &mut tally.obs)?;
                follower.resume(replica);
                tally.resume(follower.view(), follower.resumes_at())?;
            }
            Followed::Level => level = true,
        }
        if shared.wanted.swap(false, Ordering::AcqRel) {
            let evidence = Arc::new(tally.evidence()?);
            *shared.latest.lock().map_err(|_| "the evidence lock is poisoned")? = Some(evidence);
        }
    }
}

/// The tape's record at `seq`, read behind the ring: the publisher writes a record before it
/// publishes its step, so the record is there or about to be.
fn record_at(reader: &mut TapeReader, seq: u64) -> Result<tape::record::Envelope, String> {
    loop {
        match reader.read_next().map_err(|e| format!("read tape: {e}"))? {
            Some(env) if env.seq.0 == seq => return Ok(env),
            Some(env) if env.seq.0 > seq => {
                return Err(format!("the tape is past record {seq} the ring published"))
            }
            Some(_) => {}
            None => std::thread::yield_now(),
        }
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

/// The view, from the tape, as it stands strictly before `target`, as a replica the ring can
/// continue.
fn rebuild(tape: &Path, target: u64) -> Result<Replica, String> {
    let mut reader = TapeReader::open(tape).map_err(|e| format!("open tape: {e}"))?;
    let blobs = reader.blob_store();
    if target == 0 {
        return Ok(Replica::new(Some(blobs)));
    }
    let mut fold = Intake::with_blob_store(blobs.clone());
    while let Some(env) = reader.read_next().map_err(|e| format!("read tape: {e}"))? {
        if env.seq.0 >= target {
            break;
        }
        fold.take(&env);
    }
    let folded = std::mem::take(fold.folded_mut());
    Ok(Replica::of(folded, Some(blobs), target))
}

/// Rebuild the replica before `target` while also restoring declared resting-reward rules,
/// programs, and published observation series paths (leaving empirical fill/retention counts intact
/// across the gap).
fn rebuild_for_tally(
    tape: &Path,
    target: u64,
    rewards: &mut Rewards,
    obs: &mut ObservationHead,
) -> Result<Replica, String> {
    let mut reader = TapeReader::open(tape).map_err(|e| format!("open tape: {e}"))?;
    let blobs = reader.blob_store();
    rewards.reset_declarations();
    *obs = ObservationHead::new(&source_risk(1));
    if target == 0 {
        return Ok(Replica::new(Some(blobs)));
    }
    let mut fold = Intake::with_blob_store(blobs.clone());
    while let Some(env) = reader.read_next().map_err(|e| format!("read tape: {e}"))? {
        if env.seq.0 >= target {
            break;
        }
        let step = fold.take(&env);
        rewards.observe_declarations(fold.view(), &step);
        for event in &step.events {
            if let Err(reason) = obs.observe(event) {
                return Err(format!("observation head rebuild: {reason}"));
            }
        }
    }
    let folded = std::mem::take(fold.folded_mut());
    Ok(Replica::of(folded, Some(blobs), target))
}

/// Work slot handed from the ring-tip hot thread to the strategic decider thread so full-universe
/// portfolio solves never block ring reads.
struct DeciderSlot {
    /// Latest snapshot awaiting a strategic solve; `None` when the decider is idle.
    pending: Option<(Folded, [u8; 32], Arc<Evidence>)>,
    /// True while the decider thread is ready for the next snapshot.
    idle: bool,
    /// Set if either thread exits so the other terminates cleanly.
    stopped: Option<String>,
}

fn decider_loop(
    tape: PathBuf,
    report: PathBuf,
    shared: Arc<Shared>,
    slot: Arc<(Mutex<DeciderSlot>, Condvar)>,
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
    let mut compiler = Compiler::default();
    let mut ledger = Ledger::default();
    let mut kinds: BTreeMap<String, u64> = BTreeMap::new();
    // How long one decision took: no order outlives the time to make the next.
    let mut took = Duration::from_secs(1);
    loop {
        let (folded, at_chain, evidence) = {
            let (lock, cvar) = &*slot;
            let mut guard = lock.lock().map_err(|_| "the decider lock is poisoned")?;
            while guard.pending.is_none() && guard.stopped.is_none() {
                guard = cvar.wait(guard).map_err(|_| "the decider lock is poisoned")?;
            }
            if guard.stopped.is_some() {
                return Ok(());
            }
            guard.idle = false;
            guard.pending.take().ok_or("missing decider work")?
        };
        let started = Instant::now();
        let deadline = tape::clock::now()
            .monotonic_ns
            .checked_add(u64::try_from(took.as_nanos()).map_err(|_| "decision time overflow")?)
            .ok_or("the deadline does not fit the clock")?;
        match decide_at(
            &folded,
            &mut compiler,
            &evidence,
            &mut kinds,
            at_chain,
            &ledger,
            deadline,
        ) {
            Ok(None) => {}
            Ok(Some(made)) => {
                let request = lane_request(folded.view.cut_u64(), &made.record);
                let recorded = decisions
                    .send_within(request.to_string().as_bytes(), took)
                    .map_err(|e| e.to_string());
                let mut sent = Vec::new();
                if recorded.is_ok() {
                    for r in &made.requests {
                        let mut bytes = Vec::new();
                        r.encode(&mut bytes);
                        sent.push(json!({
                            "id": r.client_order_id,
                            "reply": orders.send_within(&bytes, took).map_err(|e| e.to_string()),
                        }));
                    }
                    ledger.note(&made.cash, &made.at_ns);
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
                writeln!(out, "{}", json!({"cut": folded.view.cut_u64(), "error": reason}))
                    .map_err(|e| e.to_string())?;
            }
        }
        out.flush().map_err(|e| e.to_string())?;
        took = started.elapsed();
        // The next decision takes evidence read from here on.
        shared.wanted.store(true, Ordering::Release);
        let (lock, _) = &*slot;
        let mut guard = lock.lock().map_err(|_| "the decider lock is poisoned")?;
        guard.idle = true;
    }
}

fn live(mut fields: BTreeMap<String, String>) -> Result<(), String> {
    let ring = path(&mut fields, "--ring")?;
    let tape = path(&mut fields, "--tape")?;
    let report = path(&mut fields, "--report")?;
    if !fields.is_empty() {
        return Err(format!("unknown arguments {:?}\n{USAGE}", fields.keys()));
    }
    let blobs = TapeReader::open(&tape).map_err(|e| format!("open tape: {e}"))?.blob_store();
    let mut follower =
        Follower::attach(&ring, Replica::new(Some(blobs))).map_err(|e| format!("ring: {e}"))?;
    if follower.resumes_at() > 0 {
        let replica = rebuild(&tape, follower.resumes_at())?;
        follower.resume(replica);
    }
    let shared = Arc::new(Shared {
        latest: Mutex::new(None),
        wanted: AtomicBool::new(true),
        stopped: Mutex::new(None),
    });
    {
        let (ring, tape, shared) = (ring.clone(), tape.clone(), shared.clone());
        std::thread::Builder::new()
            .name("tally".into())
            .spawn(move || {
                if let Err(reason) = tally(&ring, &tape, &shared) {
                    if let Ok(mut stopped) = shared.stopped.lock() {
                        *stopped = Some(reason);
                    }
                }
            })
            .map_err(|e| format!("the tally's thread: {e}"))?;
    }
    let slot = Arc::new((
        Mutex::new(DeciderSlot {
            pending: None,
            idle: true,
            stopped: None,
        }),
        Condvar::new(),
    ));
    {
        let (tape, report, shared, slot) = (tape.clone(), report.clone(), shared.clone(), slot.clone());
        std::thread::Builder::new()
            .name("decider".into())
            .spawn(move || {
                if let Err(reason) = decider_loop(tape, report, shared, slot.clone()) {
                    let (lock, cvar) = &*slot;
                    if let Ok(mut guard) = lock.lock() {
                        guard.stopped = Some(reason);
                    }
                    cvar.notify_all();
                }
            })
            .map_err(|e| format!("the decider's thread: {e}"))?;
    }
    let mut chain: Option<[u8; 32]> = None;
    let mut moved = false;
    loop {
        // Hot ring-tip loop: strictly drains capture's ring and never blocks on strategic solves
        // or order I/O. Hands off a snapshot only when the decider thread is idle.
        loop {
            match follower.poll().map_err(|s| format!("ring stopped: {s:?}"))? {
                Followed::Step(applied) => {
                    chain = Some(applied.chain);
                    moved = true;
                }
                Followed::Gap { .. } => {
                    let replica = rebuild(&tape, follower.resumes_at())?;
                    follower.resume(replica);
                    chain = None;
                    moved = false;
                }
                Followed::Level => break,
            }
        }
        if let Some(reason) = shared.stopped.lock().map_err(|_| "the evidence lock is poisoned")?.clone() {
            return Err(format!("the tally stopped: {reason}"));
        }
        let (lock, cvar) = &*slot;
        let decider_idle = {
            let guard = lock.lock().map_err(|_| "the decider lock is poisoned")?;
            if let Some(reason) = &guard.stopped {
                return Err(format!("the decider stopped: {reason}"));
            }
            guard.idle && guard.pending.is_none()
        };
        if decider_idle && moved {
            let evidence = shared.latest.lock().map_err(|_| "the evidence lock is poisoned")?.clone();
            if let (Some(at_chain), Some(evidence)) = (chain, evidence) {
                if evidence.cut <= follower.view().cut_u64() {
                    let snapshot = follower.folded().clone();
                    {
                        let mut guard = lock.lock().map_err(|_| "the decider lock is poisoned")?;
                        guard.pending = Some((snapshot, at_chain, evidence));
                    }
                    cvar.notify_one();
                    moved = false;
                }
            }
        }
        match follower.wait().map_err(|s| format!("ring stopped: {s:?}"))? {
            Followed::Step(applied) => {
                chain = Some(applied.chain);
                moved = true;
            }
            Followed::Gap { .. } => {
                let replica = rebuild(&tape, follower.resumes_at())?;
                follower.resume(replica);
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
    if !fields.is_empty() {
        return Err(format!("unknown arguments {:?}\n{USAGE}", fields.keys()));
    }
    let mut reader = TapeReader::open(&tape).map_err(|e| format!("open tape: {e}"))?;
    let mut fold = Intake::with_blob_store(reader.blob_store());
    let mut out = BufWriter::new(File::create(&report).map_err(|e| format!("{}: {e}", report.display()))?);
    let mut compiler = Compiler::default();
    let mut ledger = Ledger::default();
    let mut kinds: BTreeMap<String, u64> = BTreeMap::new();
    let mut tally = Tally::new()?;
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
        tally.step(&env, fold.folded(), &step)?;
        spent[0] += t1 - t0;
        spent[1] += t1.elapsed();
        // Progress at each power-of-two record, as a line of its own on standard error.
        if env.seq.0.is_power_of_two() {
            eprintln!(
                "decide shadow: record {} folded in {:.0} s (view {:.0}, tally {:.0}), {decided} decisions",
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
        let made = match tally.evidence() {
            Ok(evidence) => decide_at(view, &mut compiler, &evidence, &mut kinds, chain, &ledger, 0),
            Err(reason) => Err(reason),
        };
        let line = match made {
            Ok(None) => {
                unfunded += 1;
                None
            }
            Ok(Some(made)) => {
                ledger.note(&made.cash, &made.at_ns);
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

/// The evidence a recorded decision cites: the cut it was read at, the tally's gaps then, and
/// the digest of its counts.
struct Cited {
    at: u64,
    gaps: Vec<(u64, u64)>,
    counts: String,
}

fn replay(mut fields: BTreeMap<String, String>) -> Result<(), String> {
    let tape = path(&mut fields, "--tape")?;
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
    // The evidence each cites: the cut it was read at, the gaps of the tally that read it, and
    // the digest of its counts. The tally's gaps only grow, so the last decision's are all of
    // them, and each decision's are those that end at or before its evidence's cut.
    let mut cited: BTreeMap<u64, Cited> = BTreeMap::new();
    let mut gaps: Vec<(u64, u64)> = Vec::new();
    for (cut, bytes) in &recorded {
        let record: Value = serde_json::from_slice(bytes).map_err(|e| format!("decision at {cut}: {e}"))?;
        let evidence = record.get("evidence").ok_or_else(|| format!("the decision at {cut} cites no evidence"))?;
        let at = evidence.get("cut").and_then(Value::as_u64).ok_or("evidence without its cut")?;
        let stated: Vec<(u64, u64)> = serde_json::from_value(
            evidence.get("gaps").cloned().ok_or("evidence without its gaps")?,
        )
        .map_err(|e| format!("evidence gaps at {cut}: {e}"))?;
        let counts = evidence.get("counts").and_then(Value::as_str).ok_or("evidence without its counts")?;
        if stated.len() < gaps.len() || stated[..gaps.len()] != gaps[..] {
            return Err(format!("the decision at {cut} states gaps its predecessors' do not begin"));
        }
        gaps = stated.clone();
        cited.insert(*cut, Cited { at, gaps: stated, counts: counts.to_owned() });
    }
    let wanted: std::collections::BTreeSet<u64> = cited.values().map(|c| c.at).collect();
    let mut read: BTreeMap<u64, Evidence> = BTreeMap::new();
    let mut reader = TapeReader::open(&tape).map_err(|e| format!("open tape: {e}"))?;
    let mut fold = Intake::with_blob_store(reader.blob_store());
    let mut compiler = Compiler::default();
    let mut ledger = Ledger::default();
    let mut kinds: BTreeMap<String, u64> = BTreeMap::new();
    let mut tally = Tally::new()?;
    let mut checked = 0u64;
    let mut pending = recorded.iter().peekable();
    // The chain a decision cites is the bus's through its cut; replay holds the rest of the
    // payload to the record and the chain to what was recorded.
    while let Some(env) = reader.read_next().map_err(|e| format!("read tape: {e}"))? {
        let seq = env.seq.0;
        // The tally as the recorded one ran: resumed from the view where a gap of its ended.
        if gaps.iter().any(|(_, to)| *to == seq) {
            tally.resume(fold.view(), seq)?;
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
            let Cited { at, gaps: stated, counts } = cited.get(*cut).ok_or("a decision without its evidence")?;
            let evidence = read.get(at).ok_or_else(|| format!("the evidence the decision at {cut} cites was never read"))?;
            if evidence.gaps != *stated || hex(&evidence.digest) != *counts {
                return Err(format!("the evidence the decision at {cut} cites is not the tape's count"));
            }
            let made = decide_at(fold.folded(), &mut compiler, evidence, &mut kinds, chain, &ledger, 0)?
                .ok_or_else(|| format!("a decision was recorded at cut {cut} with no funded pool"))?;
            if made.record != recorded {
                return Err(format!("the decision recorded at cut {cut} differs from its replay"));
            }
            ledger.note(&made.cash, &made.at_ns);
            checked += 1;
            pending.next();
        }
        let step = fold.take(&env);
        if gaps.iter().any(|(from, to)| *from <= seq && seq < *to) {
            tally.rewards.observe_declarations(fold.view(), &step);
            for event in &step.events {
                if let Err(reason) = tally.obs.observe(event) {
                    return Err(format!("observation head replay gap: {reason}"));
                }
            }
        } else {
            tally.step(&env, fold.folded(), &step)?;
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
            payload: br#"{"balances":[{"currency":"USD","currentBalance":"155.45","buyingPower":"155.45"}]}"#.to_vec(),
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
        let mut tally = Tally::new()?;
        if let Some(target) = gap_before {
            let replica = rebuild_for_tally(dir, target, &mut tally.rewards, &mut tally.obs)?;
            let mut f = Follower::attach(&ring, replica).map_err(|e| format!("attach gap: {e}"))?;
            tally.resume(f.view(), target)?;
            let mut behind = TapeReader::open(dir).map_err(|e| format!("behind: {e}"))?;
            while let Followed::Step(applied) = f.poll().map_err(|s| format!("poll gap: {s:?}"))? {
                let env = record_at(&mut behind, applied.outcome.cut)?;
                tally.step(&env, f.folded(), &applied.outcome)?;
            }
        } else {
            let mut behind = TapeReader::open(dir).map_err(|e| format!("behind: {e}"))?;
            let mut f = Follower::attach(&ring, Replica::new(Some(blobs)))
                .map_err(|e| format!("attach straight: {e}"))?;
            assert_eq!(f.resumes_at(), 0, "straight test ring must not wrap");
            while let Followed::Step(applied) = f.poll().map_err(|s| format!("poll straight: {s:?}"))? {
                let env = record_at(&mut behind, applied.outcome.cut)?;
                tally.step(&env, f.folded(), &applied.outcome)?;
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
        let mut compiler = Compiler::default();
        let mut kinds = BTreeMap::new();
        let ledger = Ledger::default();
        let cut = follower.view().cut_u64();
        let made = decide_at(
            follower.folded(),
            &mut compiler,
            &evidence,
            &mut kinds,
            chain,
            &ledger,
            0,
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
        write_recorded_tape_and_decision(&d_straight, None, false).expect("write straight");
        let mut args = BTreeMap::new();
        args.insert("--tape".into(), d_straight.display().to_string());
        replay(args).expect("straight replay must pass");
        let _ = std::fs::remove_dir_all(&d_straight);

        // Mid-tape gap skipping declarations up to `inc_seq`: rebuild_for_tally recovers
        // RestingReward rules and step reads the PMUS fixture, matching the exact decision & digest.
        let d_gap = scratch("gap");
        write_recorded_tape_and_decision(&d_gap, Some(false), false).expect("write gap");
        let mut args = BTreeMap::new();
        args.insert("--tape".into(), d_gap.display().to_string());
        replay(args).expect("gap replay must pass");
        let _ = std::fs::remove_dir_all(&d_gap);

        // Mid-tape gap skipping BOTH declarations AND the incentive record itself:
        // rebuild_for_tally recovers all 7 programs during 0..target and replay matches identically.
        let d_gap_all = scratch("gap-all");
        write_recorded_tape_and_decision(&d_gap_all, Some(true), false).expect("write gap all");
        let mut args = BTreeMap::new();
        args.insert("--tape".into(), d_gap_all.display().to_string());
        replay(args).expect("gap-all replay must pass");
        let _ = std::fs::remove_dir_all(&d_gap_all);

        // Adversarial control: tampering with the evidence count digest must fail replay.
        let d_tamper = scratch("tamper");
        let cut = write_recorded_tape_and_decision(&d_tamper, Some(false), true).expect("write tamper");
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
}
