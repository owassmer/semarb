//! Receipt-time observations of RFQ creations and deletions on Kalshi Predictions SBE.
//! The wire header selects the relevant frames; only `intake` decodes their event bodies.

use std::collections::BTreeMap;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::Path;
use std::time::{Duration, Instant};

use intake::Fold;
use tape::record::{Direction, Record};
use tape::store::TapeReader;
use view::{Event, RfqAction};

const NS_PER_SECOND: u64 = 1_000_000_000;

#[derive(Default)]
struct Sequence {
    first: u64,
    highest: u64,
    missing: u64,
    repeated_or_reordered: u64,
    unsequenced: u64,
}

impl Sequence {
    fn observe(&mut self, seq: u64) {
        if seq == 0 {
            self.unsequenced += 1;
        } else if self.highest == 0 {
            self.first = seq;
            self.highest = seq;
        } else if seq > self.highest {
            self.missing += seq - self.highest - 1;
            self.highest = seq;
        } else {
            self.repeated_or_reordered += 1;
        }
    }
}

/// `kalshi.predictions.sbe.v1` (schema 1, version 1). Communications uses templates 16–27,
/// including quote notifications that don't themselves enter the lifetime sample.
pub(super) fn communications_header(frame: &[u8]) -> Option<(u16, u64, u64)> {
    let [_, _, a, b, 1, 0, 1, 0, tail @ ..] = frame else {
        return None;
    };
    let template = u16::from_le_bytes([*a, *b]);
    if !(16..=27).contains(&template) {
        return None;
    }
    let (sid_bytes, rest) = tail.split_first_chunk::<8>()?;
    let sid = u64::from_le_bytes(*sid_bytes);
    let seq = u64::from_le_bytes(*rest.first_chunk::<8>()?);
    Some((template, sid, seq))
}

pub(super) fn export(
    tape: &Path,
    output: &Path,
    seconds: u64,
    selections: Option<&Path>,
) -> Result<(), String> {
    let duration = seconds
        .checked_mul(NS_PER_SECOND)
        .filter(|&ns| ns > 0)
        .ok_or_else(|| "RFQ receipt window must be a positive duration in seconds".to_owned())?;
    let io = |err: std::io::Error| err.to_string();
    let mut reader = TapeReader::open(tape).map_err(io)?;
    let mut trace = selections
        .map(File::create_new)
        .transpose()
        .map_err(io)?
        .map(BufWriter::new);
    let mut out = BufWriter::new(File::create_new(output).map_err(io)?);
    let mut fold = Fold::new();
    let mut bounds = None;
    let mut channels: BTreeMap<(u64, u64, u64), Sequence> = BTreeMap::new();
    let mut run = None;
    let mut last_receipt = None;
    let mut templates = BTreeMap::<u16, u64>::new();
    let mut frames_with_events = 0;
    let mut records = 0;
    let mut rows = 0;
    let mut last_report = Instant::now();
    writeln!(out, "action,id,mono_ns,wall_ns,cut,stream,sid,seq,template").map_err(io)?;

    let end = loop {
        let Some(env) = reader.read_next().map_err(io)? else {
            return Err("tape ended before the full RFQ receipt window".to_owned());
        };
        let mono = env.stamp.monotonic_ns;
        let (start, end) = match bounds {
            Some(pair) => pair,
            None => {
                if env.seq.0 != 0 {
                    return Err(
                        "RFQ lifetime sample requires an unpruned tape from subscribe".to_owned(),
                    );
                }
                let pair = (mono, mono.checked_add(duration).ok_or("RFQ cut overflows")?);
                eprintln!("rfq window start_mono_ns={} end_mono_ns={}", pair.0, pair.1);
                bounds = Some(pair);
                pair
            }
        };
        if mono < start {
            return Err(format!("receipt clock before start at cut {}", env.seq.0));
        }
        if mono >= end {
            break end;
        }
        if env.seq.0 != records {
            return Err(format!(
                "RFQ sample omitted tape cuts: expected {records}, got {}",
                env.seq.0
            ));
        }
        if let Record::Began { run_id, .. } = &env.record {
            if let Some(last) = last_receipt {
                eprintln!(
                    "rfq boundary cut={} last_mono_ns={last} next_mono_ns={mono} run_id={run_id}",
                    env.seq.0
                );
            }
            run = Some(*run_id);
        }
        last_receipt = Some(mono);
        records += 1;
        if records % 10_000 == 0 && last_report.elapsed() >= Duration::from_secs(30) {
            last_report = Instant::now();
            let rss = super::resident_mib();
            eprintln!(
                "rfq through receipt +{}s: {records} records, {rows} rows, RSS {rss:?} MiB",
                (mono - start) / NS_PER_SECOND
            );
            if rss.is_some_and(|mib| mib > 3_000) {
                return Err("RFQ exporter exceeded 3,000 MiB RSS".to_owned());
            }
        }
        let Record::Frame {
            origin,
            channel,
            stream_id,
            direction: Direction::In,
            payload,
            ..
        } = &env.record
        else {
            continue;
        };
        if origin != "kalshi" || channel != "ws/v2" {
            continue;
        }
        let Some((template, sid, seq)) = communications_header(payload) else {
            continue;
        };
        *templates.entry(template).or_default() += 1;
        let run_id = run.ok_or("communications preceding first Began record")?;
        channels
            .entry((run_id, *stream_id, sid))
            .or_default()
            .observe(seq);
        if !matches!(template, 16 | 17 | 21 | 22) {
            continue;
        }
        // Pair by id offline. Do not keep an additional open book (or inherit it across runs).
        let outcome = fold.take_projected(&env, |_| false);
        if let Some(error) = outcome.decode_error {
            return Err(format!("refused RFQ frame at cut {}: {error:?}", env.seq.0));
        }
        frames_with_events += 1;
        for (ordinal, ev) in outcome.events.into_iter().enumerate() {
            let Event::RfqSignal {
                rfq_id,
                action,
                listing,
                details,
                ..
            } = ev
            else {
                return Err(format!("expected RFQ event at cut {}", env.seq.0));
            };
            let code = match action {
                RfqAction::Created => "create",
                RfqAction::Deleted => "delete",
                RfqAction::QuoteCreated | RfqAction::QuoteAccepted | RfqAction::QuoteExecuted => {
                    return Err(format!(
                        "expected RFQ creation/deletion at cut {}",
                        env.seq.0
                    ));
                }
            };
            if rfq_id.is_empty() {
                return Err(format!("empty RFQ identifier at cut {}", env.seq.0));
            }
            if let (Some(file), RfqAction::Created) = (&mut trace, action) {
                // Keep one row per request at its physical cut, even if no
                // component has ever traded. The ordinal disambiguates a batch.
                let ticker = std::str::from_utf8(listing.id().code()).map_err(|e| e.to_string())?;
                let registry =
                    std::str::from_utf8(listing.id().registry()).map_err(|e| e.to_string())?;
                let mut row = serde_json::json!({"seq":env.seq.0,"ordinal":ordinal,"wall_ns":env.stamp.wall_ns,"registry":registry,"parent":ticker});
                if let Some(d) = details {
                    let legs = d
                        .legs
                        .iter()
                        .map(|l| {
                            serde_json::json!([
                                l.event_id,
                                l.market_id,
                                l.side.map(|s| s == exact::schema::Side::Buy),
                                l.yes_settlement_value
                                    .as_ref()
                                    .map(proposer::q_to_ratio_string)
                            ])
                        })
                        .collect::<Vec<_>>();
                    row["legs"] = serde_json::json!(legs);
                    row["misses"] = serde_json::json!(d.allowed_leg_misses);
                }
                writeln!(file, "{row}").map_err(io)?;
            }
            writeln!(
                out,
                "{code},{},{mono},{},{},{stream_id},{sid},{seq},{template}",
                super::field(&rfq_id),
                env.stamp.wall_ns,
                env.seq.0
            )
            .map_err(io)?;
            rows += 1;
        }
    };
    out.flush().map_err(io)?;
    if let Some(mut file) = trace {
        file.flush().map_err(io)?;
    }
    eprintln!("rfq done end_mono_ns={end} records={records} decoded_frames={frames_with_events} rows={rows} templates={templates:?}");
    for ((run_id, stream, sid), s) in channels {
        eprintln!("rfq sequence run_id={run_id} stream={stream} sid={sid} first={} highest={} apparent_missing={} repeated_or_reordered={} unsequenced={}", s.first, s.highest, s.missing, s.repeated_or_reordered, s.unsequenced);
    }
    Ok(())
}
