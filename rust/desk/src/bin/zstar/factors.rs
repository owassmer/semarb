//! Read-only prequential replay. An exposure predicts the first subsequent
//! *market* print for that exact combination during the follow-up interval.
//! One outstanding trial per parent, not per request: ten RFQs and a print
//! do not give ten independent executions. A deletion is not a fill label.
use super::{resident_mib, ReceiptWindow};
use intake::Fold;
use latent::factor::{Binding, Error, Filter, Integration, Price, Scores, Source, Window};
use serde::Deserialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::Path;
use tape::record::{Record, Seq};
use tape::store::TapeReader;
use view::{scoped_key, Event, Key, RfqAction};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Driver {
    origin: String,
    listing: (String, String),
    publisher: (String, String),
    quantity: (String, String),
    stream: String,
    increasing: bool,
    fixing: Option<Observation>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Observation {
    rule_sha256: [u8; 32],
    available_ns: u64,
    samples_ns: Vec<u64>,
    lower: Option<f64>,
    upper: Option<f64>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Plan {
    channels: BTreeSet<(String, String)>,
    drivers: Vec<Driver>,
    observation_delay_ns: u64,
    start_cut: u64,
    exposure_seconds: u64,
    follow_seconds: u64,
    max_rss_mib: u64,
    bucket_ns: u64,
    lookback_ns: u64,
    max_age_ns: u64,
    pairs: usize,
    seed: u64,
}

pub(super) fn score(s: Scores) -> Value {
    json!({"n":s.labels,"sse":s.squared_error,"baseline_sse":s.baseline_squared_error,"last_label":s.last_label})
}

type Parent = (String, Key);
struct Pending {
    at: u64,
    price: Price,
}
#[derive(Default)]
struct Report {
    requests: u64,
    duplicates: u64,
    legs: u64,
    fixed: u64,
    priced: u64,
    shared: u64,
    waiting: u64,
    expired: u64,
    matched: u64,
    prints: u64,
    repeated_prints: u64,
    unnamed_prints: u64,
    no_touch: u64,
    excluded: u64,
    noncausal: u64,
    unknown_clock: u64,
    before_delay: u64,
    with_driver: u64,
    unavailable: BTreeMap<Error, u64>,
}

fn io(e: std::io::Error) -> String {
    e.to_string()
}
fn factor(e: Error) -> String {
    format!("{e:?}")
}

fn timing(mut ns: Vec<u64>) -> Value {
    if ns.is_empty() {
        return Value::Null;
    }
    ns.sort_unstable();
    let at = |p: usize| ns[(p * ns.len()).div_ceil(1000) - 1];
    json!({"n":ns.len(),"p50":at(500),"p99":at(990),"p999":at(999),"max":ns.last()})
}

pub(super) fn run(args: &[String]) -> Result<(), String> {
    let [tape, plan_path, output] = args else {
        return Err(super::USAGE.into());
    };
    let plan_bytes = std::fs::read(plan_path).map_err(io)?;
    let p: Plan = serde_json::from_slice(&plan_bytes).map_err(|e| e.to_string())?;
    let seconds = |n: u64| {
        n.checked_mul(1_000_000_000)
            .filter(|v| *v > 0)
            .ok_or("invalid duration")
    };
    let follow = seconds(p.follow_seconds)?;
    let duration = seconds(p.exposure_seconds)?;
    if p.channels.is_empty() || p.pairs < 2 || p.max_rss_mib == 0 {
        return Err("invalid projection plan".into());
    }
    let mut window = ReceiptWindow {
        next_cut: p.start_cut,
        ..ReceiptWindow::new(Some(duration.checked_add(follow).ok_or("window overflow")?))
    };
    let mut reader = TapeReader::open_at_run(Path::new(tape), Seq(p.start_cut)).map_err(io)?;
    let mut fold = Fold::with_blob_store(reader.blob_store());
    let mut model = Filter::new(Window {
        bucket_ns: p.bucket_ns,
        lookback_ns: p.lookback_ns,
        max_age_ns: p.max_age_ns,
    })
    .map_err(factor)?;
    if p.observation_delay_ns >= follow {
        return Err("delay exceeds follow-up".into());
    }
    let scoped = |(reg, id): (String, String)| (reg.into_bytes(), id.into_bytes());
    let mut targets = latent::factor::ProjectionBook::default();
    for d in p.drivers {
        let source = Source {
            publisher: scoped(d.publisher),
            quantity: scoped(d.quantity),
            stream: d.stream,
        };
        let listing = scoped(d.listing);
        if let Some(f) = d.fixing {
            if f.rule_sha256 == [0; 32] {
                return Err("missing source rule digest".into());
            }
            targets
                .bind(
                    d.origin.clone(),
                    listing.clone(),
                    latent::factor::Fixing {
                        measurement: source.clone(),
                        sample_ns: f.samples_ns,
                    },
                    latent::factor::surface::Region {
                        lower: f.lower,
                        upper: f.upper,
                        inside: d.increasing,
                    },
                    f.available_ns,
                )
                .map_err(factor)?;
        }
        model
            .bind(Binding {
                origin: d.origin,
                listing,
                increasing: d.increasing,
                source,
            })
            .map_err(factor)?;
    }
    let integration = Integration {
        pairs: p.pairs,
        seed: p.seed,
    };
    let output = Path::new(output);
    std::fs::create_dir(output).map_err(io)?;
    std::fs::write(output.join("plan.json"), &plan_bytes).map_err(io)?;
    let mut log = BufWriter::new(File::create(output.join("observations.jsonl")).map_err(io)?);
    let mut source_log = BufWriter::new(File::create(output.join("source.jsonl")).map_err(io)?);
    let mut measured = 0u64;
    let mut source_errors = BTreeMap::<String, u64>::new();
    let mut pending = BTreeMap::<Parent, Pending>::new();
    let mut deadlines = VecDeque::<(u64, Parent)>::new();
    let mut seen = BTreeSet::new();
    let mut trades = BTreeSet::new();
    let mut channels = BTreeSet::new();
    let mut report = Report::default();
    let mut pricing_ns = Vec::new();
    let mut shared_ns = Vec::new();
    let mut peak = resident_mib();
    let mut issue_end = None;
    let mut invalidations = BTreeSet::new();
    while let Some(env) = reader.read_next().map_err(io)? {
        let inside = window.contains(&env)?;
        if window.run.is_none() {
            return Err("not at a capture run boundary".into());
        }
        let now = env.stamp.monotonic_ns;
        let end = *issue_end.get_or_insert(
            window
                .start
                .ok_or("no start")?
                .checked_add(duration)
                .ok_or("time overflow")?,
        );
        let seq = env.seq.0;
        if seq.is_multiple_of(10_000) {
            peak = peak.max(resident_mib());
            if peak.is_some_and(|m| m > p.max_rss_mib) {
                return Err(format!("memory budget at {seq}: {peak:?} MiB"));
            }
            if seq.is_multiple_of(500_000) {
                eprintln!(
                    "factors seq={seq} books={} requests={} priced={} matched={} peak={peak:?}",
                    model.tracked(),
                    report.requests,
                    report.priced,
                    report.matched
                );
            }
        }
        while deadlines.front().is_some_and(|(t, _)| *t <= now) {
            let (deadline, k) = deadlines.pop_front().ok_or("empty deadline queue")?;
            if pending
                .get(&k)
                .is_some_and(|s| s.at.checked_add(follow) == Some(deadline))
            {
                pending.remove(&k);
                report.expired += 1;
            }
        }
        if !inside {
            break;
        }
        if let Record::Frame {
            origin, channel, ..
        } = &env.record
        {
            let channel_key = (origin.clone(), channel.clone());
            if p.channels.contains(&channel_key) {
                channels.insert(channel_key);
            } else if !(origin == "capture" && channel == "stream/closed") {
                report.excluded += 1;
                continue;
            }
        }
        // Keep only market evidence needed for this query. A closed market
        // that never had depth need not trigger a universe-wide eviction.
        let out = fold.take_projected(&env, |ev| {
            if let Event::BookSnapshot {
                listing,
                extent: exact::schema::BookExtent::Full,
                ..
            } = ev
            {
                invalidations.insert(scoped_key(listing.id()));
                return true;
            }
            if let Event::LifecycleSignal { target, .. } = ev {
                return invalidations.contains(&scoped_key(target.id()));
            }
            matches!(
                ev,
                Event::BookUpdates { .. }
                    | Event::Maintenance { .. }
                    | Event::Determination { .. }
                    | Event::SettlementFinalized { .. }
            )
        });
        if let Some(e) = out.decode_error {
            return Err(format!("{seq}: {e:?}"));
        }
        let v = fold.view();
        for event in &out.events {
            if let Event::TradePrint {
                origin,
                listing,
                trade_id,
                price,
                qty,
                ..
            } = event
            {
                if trade_id.is_empty() {
                    report.unnamed_prints += 1;
                    continue;
                }
                if !trades.insert((origin.clone(), trade_id.clone())) {
                    report.repeated_prints += 1;
                    continue;
                }
                report.prints += 1;
                let key = (origin.clone(), scoped_key(listing.id()));
                if let Some(t) = pending.get(&key) {
                    if seq <= t.price.issued_seq
                        || now <= t.at
                        || out.stamp.wall_ns <= t.price.issued_at.wall_ns
                    {
                        pending.remove(&key);
                        report.noncausal += 1;
                    } else if now - t.at <= p.observation_delay_ns {
                        // No looking past an early print to select a more convenient price.
                        pending.remove(&key);
                        report.before_delay += 1;
                    } else {
                        let t = pending.remove(&key).ok_or("missing print exposure")?;
                        let trial = t.price.issued_seq;
                        match model.observe_print(
                            t.price,
                            out.stamp,
                            seq,
                            event,
                            p.observation_delay_ns,
                        ) {
                            Ok(()) => (),
                            Err(Error::MissingClock) => {
                                report.unknown_clock += 1;
                                continue;
                            }
                            Err(Error::Chronology) => {
                                report.noncausal += 1;
                                continue;
                            }
                            Err(e) => return Err(factor(e)),
                        }
                        writeln!(log,"{}",json!({"print":seq,"trial":trial,"origin":origin,"parent":key.1,"trade_id":trade_id,"price":proposer::q_to_ratio_string(price),"qty":proposer::q_to_ratio_string(qty),"lag_ns":now-t.at})).map_err(io)?;
                        report.matched += 1;
                    }
                }
            }
            if matches!(
                event,
                Event::TradePrint { .. }
                    | Event::BookUpdates { .. }
                    | Event::BookSnapshot { .. }
                    | Event::LifecycleSignal { .. }
                    | Event::StreamTick { .. }
            ) {
                match model.observe(v, out.stamp, seq, event) {
                    Err(Error::InvalidTouch) => report.no_touch += 1,
                    Err(e) => return Err(format!("{seq} observation: {e:?}")),
                    Ok(()) => (),
                }
            }
            let Event::RfqSignal {
                origin,
                listing,
                action: RfqAction::Created,
                rfq_id,
                details,
                ..
            } = event
            else {
                continue;
            };
            if now >= end {
                continue;
            }
            if rfq_id.is_empty() {
                return Err("empty request id".into());
            }
            if !seen.insert((origin.clone(), rfq_id.clone())) {
                report.duplicates += 1;
                continue;
            }
            report.requests += 1;
            let Some(d) = details else {
                if !targets.is_empty() {
                    *source_errors
                        .entry(factor(Error::MissingSelection))
                        .or_default() += 1;
                }
                *report
                    .unavailable
                    .entry(Error::MissingSelection)
                    .or_default() += 1;
                continue;
            };
            report.legs += u64::try_from(d.legs.len()).map_err(|_| "leg count")?;
            let parent = (origin.clone(), scoped_key(listing.id()));
            let stamp = v.last_stamp().ok_or("missing clock")?;
            // Ask both questions, regardless of the answer to either. This
            // avoids selecting source forecasts by a successful book read.
            let source = if targets.is_empty() {
                None
            } else {
                Some(model.price_from_sources(v, origin, listing, d, &targets, integration))
            };
            let start = std::time::Instant::now();
            let book_result = model.price(v, origin, listing, d, stamp, integration);
            let elapsed = u64::try_from(start.elapsed().as_nanos()).map_err(|_| "elapsed ns")?;
            if let Some(result) = source {
                match result {
                    Err(e) => *source_errors.entry(factor(e)).or_default() += 1,
                    Ok(q) => {
                        let legs = d
                            .legs
                            .iter()
                            .map(|l| {
                                json!([
                                    l.market_id,
                                    l.side.map(|s| s == exact::schema::Side::Buy),
                                    l.yes_settlement_value
                                        .as_ref()
                                        .map(proposer::q_to_ratio_string)
                                ])
                            })
                            .collect::<Vec<_>>();
                        let book = match &book_result {
                            Ok(p) => {
                                json!({"midpoints":p.independent_midpoints,"joint":p.law.probability})
                            }
                            Err(e) => json!({"refused":factor(*e)}),
                        };
                        writeln!(source_log,"{}",json!({"request":seq,"wall_ns":stamp.wall_ns,"parent":parent.1,"legs":legs,"misses":d.allowed_leg_misses,"sources":q.source_seqs,"fixings":q.fixings,"probability":q.probability,"uncoupled":q.uncoupled,"se":q.integration_se,"book":book})).map_err(io)?;
                        measured += 1;
                    }
                }
            }
            let price = match book_result {
                Ok(price) => price,
                Err(e) => {
                    *report.unavailable.entry(e).or_default() += 1;
                    continue;
                }
            };
            pricing_ns.push(elapsed);
            if price.law.shared_factors > 0 {
                shared_ns.push(elapsed);
            }
            report.priced += 1;
            report.with_driver += u64::from(!price.source_seqs.is_empty());
            report.fixed += u64::try_from(price.fixed).map_err(|_| "fixed count")?;
            report.shared += u64::from(price.law.shared_factors > 0);
            if pending.contains_key(&parent) {
                report.waiting += 1;
                continue;
            }
            let at = stamp.monotonic_ns;
            let legs: Vec<_> = d
                .legs
                .iter()
                .map(|l| {
                    json!([
                        l.market_id,
                        l.side.map(|s| s == exact::schema::Side::Buy),
                        l.yes_settlement_value
                            .as_ref()
                            .map(proposer::q_to_ratio_string)
                    ])
                })
                .collect();
            let trace = json!({
                "request":seq, "rfq":rfq_id, "origin":origin, "parent":parent.1,
                "legs":legs, "misses":price.misses, "books":price.book_seqs,
                "sources":price.source_seqs, "oldest_ns":price.oldest_book_ns,
                "wall_ns":stamp.wall_ns, "mono_ns":stamp.monotonic_ns,
                "midpoints":price.independent_midpoints, "joint":price.law.probability,
                "independent":price.law.independent, "estimate_se":price.law.integration_se,
                "factors":price.law.shared_factors, "print_mean":price.expected_print,
                "target_cost":d.target_cost.as_ref().map(proposer::q_to_ratio_string)
            });
            writeln!(log, "{trace}").map_err(io)?;
            deadlines.push_back((
                at.checked_add(follow).ok_or("expiry overflow")?,
                parent.clone(),
            ));
            pending.insert(parent, Pending { at, price });
        }
    }
    window.finish()?;
    if !p.channels.is_subset(&channels) || !pending.is_empty() {
        return Err(format!(
            "incomplete projection: observed={channels:?} pending={}",
            pending.len()
        ));
    }
    log.flush().map_err(io)?;
    source_log.flush().map_err(io)?;
    if !targets.is_empty() && measured + source_errors.values().sum::<u64>() != report.requests {
        return Err("source population discrepancy".into());
    }
    let rejected: BTreeMap<_, _> = report
        .unavailable
        .iter()
        .map(|(k, n)| (format!("{k:?}"), n))
        .collect();
    if report.priced + rejected.values().copied().sum::<u64>() != report.requests
        || report.matched
            + report.waiting
            + report.expired
            + report.before_delay
            + report.noncausal
            + report.unknown_clock
            != report.priced
    {
        return Err("request reconciliation".into());
    }
    let heads = model.parameters().scores();
    let saved = model
        .parameters()
        .values()
        .map(f64::to_bits)
        .collect::<Vec<_>>();
    let restored = Filter::warm(
        Window {
            bucket_ns: p.bucket_ns,
            lookback_ns: p.lookback_ns,
            max_age_ns: p.max_age_ns,
        },
        window.next_cut - 1,
        &saved,
    )
    .map_err(factor)?;
    if !restored
        .parameters()
        .values()
        .map(f64::to_bits)
        .eq(saved.iter().copied())
    {
        return Err("market prior mismatch".into());
    }
    let summary = json!({
        "scope":"historical public market observation, nominal binary hypothesis only, not own fills",
        "run":window.run,"exclusive_cut":window.next_cut-1,"peak_mib":peak,
        "channels":channels,"excluded_frames":report.excluded,
        "driver_observations_and_repeats":model.driver_counts(),"with_driver":report.with_driver,
        "source_priced":measured,"source_rejected":source_errors,
        "prints_before_delay":report.before_delay,"requests":report.requests,
        "duplicate_requests":report.duplicates,"legs":report.legs,"rejected":rejected,
        "priced":report.priced,"with_shared_factors":report.shared,
        "fixed_legs_in_priced":report.fixed,"parent_already_exposed":report.waiting,
        "no_print_by_deadline":report.expired,"matched":report.matched,"prints":report.prints,
        "duplicate_prints":report.repeated_prints,"unnamed_prints":report.unnamed_prints,
        "noncausal":report.noncausal,"unknown_clock":report.unknown_clock,"invalid_touch_updates":report.no_touch,
        "reprice":score(heads[0]),"print_before_reprice":score(heads[1]),
        "conditional_trade_price":score(heads[2]),"conditional_combo_print":score(heads[3]),
        "post_trade_reprice":score(heads[4]),"price_wall_ns":timing(pricing_ns),
        "shared_price_wall_ns":timing(shared_ns),
        "weights_and_adagrad_bits":saved
    });
    std::fs::write(output.join("report.json"), summary.to_string()).map_err(io)?;
    println!("{summary}");
    Ok(())
}
