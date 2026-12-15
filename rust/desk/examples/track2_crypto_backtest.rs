//! Track 2 crypto fair-value backtest on one or more sequential recorded multi-venue tapes.
//!
//! `track2_crypto_backtest [--max-records N] TAPE1 [TAPE2 ...]` folds each tape through
//! `intake::Fold`, steps `reading::semantic::live::SystemOne` (`apply_transition` + incremental
//! `track_changes`/`take_changed`) and `desk::outcome::observation::Head`, and compares each
//! fixing claim's calibrated `K` interval `[p_lo, p_hi]` AND raw uncalibrated model midpoint
//! `p_mid` against recorded Kalshi (7%·p·(1-p) ceil to cent) and PMUS (2.1%·p·(1-p)) L2/top
//! books and $0 maker quotes. Reports per `(origin, time-to-expiry)` bucket:
//! - calibrated `K` taker & maker after-fee positive-edge signals, trades/day, mean edge, realized P&L;
//! - raw model midpoint taker & maker after-fee signals, trades/day, mean edge, realized P&L.
use desk::outcome::{
    credal::source_risk,
    observation::{q_f64, Head, Program},
};
use exact::num::Q;
use intake::Fold as Intake;
use reading::semantic::{
    egraph::{ClaimKey, LoweredClaim},
    live::SystemOne,
};
use std::collections::{btree_map::Entry, BTreeMap};
use tape::store::TapeReader;
use view::{scoped_key, Event, Key};

const NS_PER_SECOND: f64 = 1_000_000_000.0;
const BUCKETS: [(&str, f64); 6] = [
    ("0-15s", 15.0),
    ("15-60s", 60.0),
    ("1-5m", 300.0),
    ("5-15m", 900.0),
    ("15-60m", 3600.0),
    (">60m", f64::INFINITY),
];

fn bucket_idx(secs: f64) -> usize {
    for (i, (_, upper)) in BUCKETS.iter().enumerate() {
        if secs <= *upper {
            return i;
        }
    }
    BUCKETS.len() - 1
}

#[derive(Default)]
struct BucketStats {
    signals: u64,
    edge_sum: f64,
    settled: u64,
    realized_pnl: f64,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Mode {
    CalibratedTaker,
    CalibratedMaker,
    ModelMidTaker,
    ModelMidMaker,
}

struct TradeSignal {
    bucket: usize,
    buy_yes: bool,
    price: f64,
    fee: f64,
    mode: Mode,
}

fn to_f64(n: u64) -> f64 {
    q_f64(&Q::from_u64(n))
}

fn taker_fee(origin: &str, price: f64) -> f64 {
    let p = price.clamp(0.0, 1.0);
    if origin == "kalshi" {
        (0.07 * p * (1.0 - p) * 100.0).ceil() / 100.0
    } else if origin == "polymarket-us" {
        0.021 * p * (1.0 - p)
    } else {
        0.0
    }
}

/// Extract simple binary threshold `(strike, yes_above)` from a lowered claim's compiled program
/// when it compares the observation against a single fixed threshold.
fn claim_strike(claim: &LoweredClaim) -> Option<(Q, bool)> {
    // Use the observation head's general region evaluator via a quick 1-claim check? Here we read
    // the strike slot directly if `claim.fixed` carries one scalar slot, and verify orientation
    // using `Program::evaluate` at `strike - 1` and `strike + 1`.
    let strike = claim.fixed.values().next()?.clone();
    let one_below = strike.sub(&Q::one());
    let one_above = strike.add(&Q::one());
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
    match (eval(&one_below)?, eval(&one_above)?) {
        (false, true) => Some((strike, true)),
        (true, false) => Some((strike, false)),
        (false, false) | (true, true) => None,
    }
}

fn main() -> Result<(), String> {
    let mut tapes: Vec<String> = Vec::new();
    let mut max_records: Option<u64> = None;
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        if arg == "--max-records" {
            let val = args.next().ok_or("--max-records requires a number")?;
            max_records = Some(val.parse().map_err(|_| "--max-records must be u64")?);
        } else {
            tapes.push(arg);
        }
    }
    if tapes.is_empty() {
        return Err("usage: track2_crypto_backtest [--max-records N] TAPE1 [TAPE2 ...]".into());
    }
    // One System One folds every tape, so it reads a retained body from whichever tape's blob
    // store holds it.
    let mut stores = Vec::with_capacity(tapes.len());
    for tape in &tapes {
        stores.push(TapeReader::open(std::path::Path::new(tape)).map_err(|e| e.to_string())?.blob_store());
    }
    let mut one = SystemOne::new("track2")?.with_bodies(desk::tapes_bodies(stores));
    one.track_changes();
    let mut head = Head::new(&source_risk(1));
    let mut first_wall: Option<u64> = None;
    let mut last_wall: u64 = 0;

    // Deduplicate: at most one signal per `(mode, origin, listing, bucket)`.
    let mut seen: BTreeMap<(Mode, String, Key, usize), TradeSignal> = BTreeMap::new();
    let mut stats: BTreeMap<(Mode, String, usize), BucketStats> = BTreeMap::new();
    let mut settled_awards: BTreeMap<Key, bool> = BTreeMap::new();
    let mut fixings_checked: u64 = 0;
    let mut last_eval_sec: u64 = 0;
    let mut cached_claims: BTreeMap<ClaimKey, LoweredClaim> = BTreeMap::new();
    let mut total_records: u64 = 0;

    for tape in &tapes {
        let mut reader = TapeReader::open(std::path::Path::new(tape)).map_err(|e| e.to_string())?;
        let mut fold = Intake::with_blob_store(reader.blob_store());
        while let Some(env) = reader.read_next().map_err(|e| e.to_string())? {
            let tape_records = env.seq.0;
            total_records += 1;
            if let Some(limit) = max_records {
                if total_records > limit {
                    break;
                }
            }
            if total_records.is_multiple_of(250_000) {
                eprintln!(
                    "track2: total={} ({tape} seq={}) claims={} checked={} sigs={} settled={}",
                    total_records,
                    tape_records,
                    cached_claims.len(),
                    fixings_checked,
                    seen.len(),
                    settled_awards.len()
                );
            }
            if env.stamp.wall_ns > 0 {
                first_wall.get_or_insert(env.stamp.wall_ns);
                last_wall = env.stamp.wall_ns;
            }
            let step = fold.take(&env);
            one.apply_transition(fold.view(), &step.events)?;
            let mut had_tick = false;
            for ev in &step.events {
                if matches!(ev, Event::StreamTick { .. }) {
                    let _ = head.observe(ev);
                    had_tick = true;
                }
                if let Event::Determination { listing, .. }
                | Event::SettlementFinalized { listing, .. } = ev
                {
                    if let Some(fix) = fold.view().payout_fix(listing) {
                        if !fix.preliminary && !fix.disputed {
                            settled_awards.insert(scoped_key(listing.id()), fix.value.is_positive());
                        }
                    }
                }
            }
            let now_sec = env.stamp.wall_ns / 1_000_000_000;
            // Evaluate once every 5 tape seconds when ticks arrive (fast, zero burst overhead).
            if !had_tick || now_sec < last_eval_sec + 5 {
                continue;
            }
            last_eval_sec = now_sec;
            let Some(now) = fold.view().current_utc() else {
                continue;
            };
            // Incrementally absorb changed claims without re-lowering the entire universe.
            if let Ok((_, changed)) = one.take_changed() {
                for c in changed.claims {
                    if c.observation_term.is_some() && !c.programs.is_empty() {
                        cached_claims.insert(c.claim.clone(), c);
                    }
                }
            }
            if cached_claims.is_empty() {
                continue;
            }
            for claim in cached_claims.values() {
                let Some(rf) = &claim.observation_term else {
                    continue;
                };
                let Some((strike, yes_above)) = claim_strike(claim) else {
                    continue;
                };
                let Ok(prog) = Program::of(&rf.fixing) else {
                    continue;
                };
                let Ok(now_ms) = i64::try_from(env.stamp.wall_ns / 1_000_000) else {
                    continue;
                };
                let diff_ms = prog.end_ms - now_ms;
                if diff_ms <= 0 {
                    continue;
                }
                let secs_left = to_f64(diff_ms.unsigned_abs()) / 1000.0;
                let Ok(cal) = head.law(&rf.fixing, &now) else {
                    continue;
                };
                let Ok((below_lo, below_hi)) = cal.below(&strike, true) else {
                    continue;
                };
                let Ok(boundary) = cal.law.boundary(&strike, true) else {
                    continue;
                };
                let (m_lo, m_hi) = cal.law.band(q_f64(&boundary));
                let m_below = 0.5 * (m_lo + m_hi);
                let (p_lo, p_hi, p_mid) = if yes_above {
                    (1.0 - q_f64(&below_hi), 1.0 - q_f64(&below_lo), 1.0 - m_below)
                } else {
                    (q_f64(&below_lo), q_f64(&below_hi), m_below)
                };
                fixings_checked += 1;
                let ClaimKey { registry, code } = &claim.claim;
                let ag = exact::name::Agreement::of(exact::name::Scoped::of(
                    registry.as_bytes(),
                    code.as_bytes(),
                ));
                let key = scoped_key(ag.id());
                let b = bucket_idx(secs_left);
                for origin in ["kalshi", "polymarket-us"] {
                    let (bid, ask) = if let Some(book) = fold.folded().market.book(origin, &ag) {
                        (
                            book.bids.first().map(|l| q_f64(&l.price)),
                            book.asks.first().map(|l| q_f64(&l.price)),
                        )
                    } else if let Some(top) = fold.folded().market.top(origin, &ag) {
                        (
                            top.bids.first().map(|l| q_f64(&l.price)),
                            top.asks.first().map(|l| q_f64(&l.price)),
                        )
                    } else {
                        continue;
                    };
                    let mut record_sig = |mode: Mode, buy_yes: bool, price: f64, fee: f64, edge: f64| {
                        if edge <= 0.0 {
                            return;
                        }
                        let k = (mode, origin.to_owned(), key.clone(), b);
                        if let Entry::Vacant(entry) = seen.entry(k) {
                            entry.insert(TradeSignal {
                                bucket: b,
                                buy_yes,
                                price,
                                fee,
                                mode,
                            });
                            let s = stats.entry((mode, origin.to_owned(), b)).or_default();
                            s.signals += 1;
                            s.edge_sum += edge;
                        }
                    };
                    if let Some(a) = ask {
                        let fee = taker_fee(origin, a);
                        record_sig(Mode::CalibratedTaker, true, a, fee, p_lo - a - fee);
                        record_sig(Mode::ModelMidTaker, true, a, fee, p_mid - a - fee);
                        record_sig(Mode::CalibratedMaker, false, a, 0.0, a - p_hi);
                        record_sig(Mode::ModelMidMaker, false, a, 0.0, a - p_mid);
                    }
                    if let Some(bd) = bid {
                        let fee = taker_fee(origin, bd);
                        let no_price = 1.0 - bd;
                        record_sig(Mode::CalibratedTaker, false, bd, fee, (1.0 - p_hi) - no_price - fee);
                        record_sig(Mode::ModelMidTaker, false, bd, fee, (1.0 - p_mid) - no_price - fee);
                        record_sig(Mode::CalibratedMaker, true, bd, 0.0, p_lo - bd);
                        record_sig(Mode::ModelMidMaker, true, bd, 0.0, p_mid - bd);
                    }
                }
            }
        }
        if let Some(limit) = max_records {
            if total_records > limit {
                break;
            }
        }
    }

    // Grade all signals against actual recorded settlements.
    for ((_, origin, key, _), sig) in seen {
        let Some(&yes_won) = settled_awards.get(&key) else {
            continue;
        };
        let pnl = if sig.buy_yes {
            (if yes_won { 1.0 } else { 0.0 }) - sig.price - sig.fee
        } else {
            sig.price - (if yes_won { 1.0 } else { 0.0 }) - sig.fee
        };
        let s = stats.entry((sig.mode, origin, sig.bucket)).or_default();
        s.settled += 1;
        s.realized_pnl += pnl;
    }

    let span_hours = match first_wall {
        Some(f) if last_wall > f => to_f64(last_wall - f) / (NS_PER_SECOND * 3600.0),
        Some(_) | None => 0.0,
    };
    println!(
        "Track 2 Crypto Backtest: records={total_records} span_h={span_hours:.3} fixings_checked={fixings_checked} active_fixing_claims={} settled_markets={}",
        cached_claims.len(),
        settled_awards.len()
    );
    for (label, mode) in [
        ("CALIBRATED K TAKER (after fee)", Mode::CalibratedTaker),
        ("CALIBRATED K MAKER ($0 fee)", Mode::CalibratedMaker),
        ("RAW MODEL MID TAKER (after fee)", Mode::ModelMidTaker),
        ("RAW MODEL MID MAKER ($0 fee)", Mode::ModelMidMaker),
    ] {
        println!("\n=== {label} ===");
        println!("origin | horizon | signals | trades/day | mean_edge | settled | mean_realized_pnl | total_pnl");
        for ((m, origin, b), s) in &stats {
            if *m != mode {
                continue;
            }
            let tpd = if span_hours > 0.0 {
                to_f64(s.signals) * 24.0 / span_hours
            } else {
                0.0
            };
            let mean_e = if s.signals > 0 { s.edge_sum / to_f64(s.signals) } else { 0.0 };
            let mean_p = if s.settled > 0 { s.realized_pnl / to_f64(s.settled) } else { 0.0 };
            println!(
                "{origin} | {} | {} | {:.1} | {:.4} | {} | {:.4} | {:.4}",
                BUCKETS[*b].0, s.signals, tpd, mean_e, s.settled, mean_p, s.realized_pnl
            );
        }
    }
    Ok(())
}
