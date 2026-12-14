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
//! and decides at each cut it has caught up to. `shadow` folds a recorded tape and decides as often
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
    reward::Rewards,
    joint::{decide_priced, orders, Decision, Joint, Priced, Source, Tier},
    menu::Scoped,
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
use reading::semantic::{egraph::LoweredJointRelation, live::SystemOne};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs::File,
    io::{BufWriter, Write},
    path::{Path, PathBuf},
    process::ExitCode,
    time::{Duration, Instant},
};
use tape::{
    record::{Record, ECONOMIC_INLINE_SCHEMA},
    store::TapeReader,
    submission::Submitter,
};
use view::{encoding::Encoded, scoped_key, Act, DecisionRef, Folded, Key, OrderIntent, OrderRequest, View};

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
    one: &SystemOne,
    kinds: &mut BTreeMap<String, u64>,
    fills: &Fills,
    rewards: &mut Rewards,
    chain: [u8; 32],
    ledger: &Ledger,
    deadline_monotonic_ns: u64,
) -> Result<Option<Made>, String> {
    let cut = view.cut_u64();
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
    let lowered = one.lowered()?;
    let mut scoped = Scoped::from_view(view, compiler, &lowered, chain, &bankroll)?;
    let t1 = Instant::now();
    let menu = menu_digest(&scoped);
    // `K`: System One's credal factors at their counts, the third source of the desk's risk.
    let (credal, refused) = CredalSet::from_system_one(&lowered, &source_risk(2), kinds)?;
    for (reason, n) in refused {
        *scoped.refusals.entry(reason).or_default() += n;
    }
    // The counted fill laws of the menus' immediate orders, the fourth source.
    let (fill_laws, refused) = fills.laws(view, &scoped, &source_risk(3))?;
    for (reason, n) in refused {
        *scoped.refusals.entry(reason).or_default() += n;
    }
    let fill_law_count = fill_laws.laws.len();
    let credal = credal.with(fill_laws);
    // What venues pay resting quotes on the markets their programs name, the fifth source.
    let (reward_laws, refused) = rewards.laws(view, &scoped, &source_risk(4))?;
    for (reason, n) in refused {
        *scoped.refusals.entry(reason).or_default() += n;
    }
    for (reason, n) in &rewards.refusals {
        *scoped.refusals.entry(reason.clone()).or_default() += n;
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
    record["system_one"] = lowered_summary(one, &lowered, &credal);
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
fn lowered_summary(one: &SystemOne, lowered: &LoweredJointRelation, credal: &CredalSet) -> Value {
    let census = one.census();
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
        "census": {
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
        },
    })
}

/// Fold a step's events into System One, after the view has taken them.
fn fold_one(one: &mut SystemOne, view: &View, events: &[view::Event]) -> Result<(), String> {
    for event in events {
        one.apply(view, event)?;
    }
    Ok(())
}

/// System One as it stands for `view`: every listing and determination it holds, read in the
/// order of the records that established them.
fn read_one(view: &View) -> Result<SystemOne, String> {
    let mut one = SystemOne::new(SYSTEM_ONE)?;
    one.read_view(view)?;
    Ok(one)
}

/// The counted fills: the markout fold that issues and labels orders on every book, and the
/// counts of whole fills at arrival per kind of order.
struct Counted {
    panel: Markout,
    fills: Fills,
    rewards: Rewards,
}

impl Counted {
    fn new() -> Result<Self, String> {
        Ok(Self {
            // The least delay is registered, so every order has a label at once; the delay the
            // counts are read at is each order's measured arrival.
            panel: Markout::new(vec![1], Routes::default())?.fills_alone(),
            fills: Fills::default(),
            rewards: Rewards::default(),
        })
    }

    /// Take one step, after the view has taken it.
    fn step(
        &mut self,
        env: &tape::record::Envelope,
        view: &Folded,
        step: &intake::FoldOutcome,
    ) -> Result<(), String> {
        self.panel.routes_mut().observe(env, step)?;
        let items = self.panel.step(view, &step.transition)?;
        for item in &items {
            self.fills.observe(item, self.panel.routes_mut());
        }
        self.rewards.observe(view, step);
        Ok(())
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
    let mut one = read_one(follower.view())?;
    let mut kinds: BTreeMap<String, u64> = BTreeMap::new();
    let mut counted = Counted::new()?;
    let mut behind = TapeReader::open(&tape).map_err(|e| format!("open tape: {e}"))?;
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
    let mut chain: Option<[u8; 32]> = None;
    // How long one decision took: no order outlives the time to make the next.
    let mut took = Duration::from_secs(1);
    loop {
        // Catch up with everything published, then decide on where that leaves the view.
        let mut moved = false;
        loop {
            match follower.poll().map_err(|s| format!("ring stopped: {s:?}"))? {
                Followed::Step(applied) => {
                    fold_one(&mut one, follower.view(), &applied.outcome.events)?;
                    let env = record_at(&mut behind, applied.outcome.cut)?;
                    counted.step(&env, follower.folded(), &applied.outcome)?;
                    chain = Some(applied.chain);
                    moved = true;
                }
                Followed::Gap { .. } => {
                    let replica = rebuild(&tape, follower.resumes_at())?;
                    follower.resume(replica);
                    one = read_one(follower.view())?;
                    // The counts stand; the orders awaiting a label across the gap get none.
                    counted.panel.interrupt(follower.resumes_at());
                    counted.fills.interrupt();
                    counted.rewards.interrupt();
                    chain = None;
                }
                Followed::Level => break,
            }
        }
        let Some(at_chain) = chain else {
            // Nothing applied since the last rebuild: wait for the next step.
            if let Followed::Step(applied) = follower.wait().map_err(|s| format!("ring stopped: {s:?}"))? {
                fold_one(&mut one, follower.view(), &applied.outcome.events)?;
                let env = record_at(&mut behind, applied.outcome.cut)?;
                counted.step(&env, follower.folded(), &applied.outcome)?;
                chain = Some(applied.chain);
            }
            continue;
        };
        if !moved {
            if let Followed::Step(applied) = follower.wait().map_err(|s| format!("ring stopped: {s:?}"))? {
                fold_one(&mut one, follower.view(), &applied.outcome.events)?;
                let env = record_at(&mut behind, applied.outcome.cut)?;
                counted.step(&env, follower.folded(), &applied.outcome)?;
                chain = Some(applied.chain);
            }
            continue;
        }
        let started = Instant::now();
        let deadline = tape::clock::now()
            .monotonic_ns
            .checked_add(u64::try_from(took.as_nanos()).map_err(|_| "decision time overflow")?)
            .ok_or("the deadline does not fit the clock")?;
        match decide_at(
            follower.folded(),
            &mut compiler,
            &one,
            &mut kinds,
            &counted.fills, &mut counted.rewards,
            at_chain,
            &ledger,
            deadline,
        ) {
            Ok(None) => {}
            Ok(Some(made)) => {
                let request = lane_request(follower.view().cut_u64(), &made.record);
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
                writeln!(out, "{}", json!({"cut": follower.view().cut_u64(), "error": reason}))
                    .map_err(|e| e.to_string())?;
            }
        }
        out.flush().map_err(|e| e.to_string())?;
        took = started.elapsed();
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
    let mut one = SystemOne::new(SYSTEM_ONE)?;
    let mut kinds: BTreeMap<String, u64> = BTreeMap::new();
    let mut counted = Counted::new()?;
    // The next decision is due once the tape's clock has passed the last one's time plus what it
    // took to make: as often as deciding allows, as it would have run live.
    let mut due_ns = Q::zero();
    let mut decided = 0u64;
    let mut unfunded = 0u64;
    let began = Instant::now();
    while let Some(env) = reader.read_next().map_err(|e| format!("read tape: {e}"))? {
        let step = fold.take(&env);
        fold_one(&mut one, fold.view(), &step.events)?;
        counted.step(&env, fold.folded(), &step)?;
        // Progress at each power-of-two record, as a line of its own on standard error.
        if env.seq.0.is_power_of_two() {
            eprintln!(
                "decide shadow: record {} folded in {:.0} s, {decided} decisions",
                env.seq.0,
                began.elapsed().as_secs_f64()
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
        let line = match decide_at(view, &mut compiler, &one, &mut kinds, &counted.fills, &mut counted.rewards, chain, &ledger, 0) {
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
    let mut reader = TapeReader::open(&tape).map_err(|e| format!("open tape: {e}"))?;
    let mut fold = Intake::with_blob_store(reader.blob_store());
    let mut compiler = Compiler::default();
    let mut ledger = Ledger::default();
    let mut one = SystemOne::new(SYSTEM_ONE)?;
    let mut kinds: BTreeMap<String, u64> = BTreeMap::new();
    let mut counted = Counted::new()?;
    let mut checked = 0u64;
    let mut pending = recorded.iter().peekable();
    // The chain a decision cites is the bus's through its cut; replay holds the rest of the
    // payload to the record and the chain to what was recorded.
    while let Some(env) = reader.read_next().map_err(|e| format!("read tape: {e}"))? {
        while let Some((cut, bytes)) = pending.peek() {
            if **cut != env.seq.0 {
                break;
            }
            let recorded: Value =
                serde_json::from_slice(bytes).map_err(|e| format!("decision at {cut}: {e}"))?;
            let chain = chain_of(&recorded)?;
            let made = decide_at(fold.folded(), &mut compiler, &one, &mut kinds, &counted.fills, &mut counted.rewards, chain, &ledger, 0)?
                .ok_or_else(|| format!("a decision was recorded at cut {cut} with no funded pool"))?;
            if made.record != recorded {
                return Err(format!("the decision recorded at cut {cut} differs from its replay"));
            }
            ledger.note(&made.cash, &made.at_ns);
            checked += 1;
            pending.next();
        }
        let step = fold.take(&env);
        fold_one(&mut one, fold.view(), &step.events)?;
        counted.step(&env, fold.folded(), &step)?;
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
