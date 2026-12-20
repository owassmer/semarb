//! Read every passage recordings' declarations state, once, ahead of the passes over them
//! (`texts`).
//!
//! A label pass codes a subject from its statements the first time something reads it, and reads
//! on the device each text its weights have not read before, a few at a time as subjects appear
//! (`latent::world::Coder::codes`). Over a catalog of hundreds of thousands of listings that is
//! most of a pass, on a device other runs share. A text's reading is a function of the coder's
//! weights and its tokens alone (`latent/NEIGHBORHOOD.md`, "Readings"), so it is read once, here:
//! every passage a declaration states inline (a listing's, or the series' and events' above it),
//! each distinct passage once across every recording named, in order of length so the reader's
//! padded batches are full, and kept where the passes find it. A governing document is read by
//! the pass that codes it, since which of its passages are read depends on the venue terms that
//! cite it at that cut.
//!
//! The recordings are read from their ops stores' ledger streams, where declarations are: the
//! market stream, every book change, is not read. `--through` stops each at a receipt, the last
//! the passes it reads ahead of reach.
use super::stream::{open_tape_reader, SourceMode};
use exact::schema::{Digest, ParamValue, SourceVersion};
use intake::{
    ops::{LedgerReader, Steps},
    predecode::{Pending, Pool},
    Fold,
};
use latent::world::{
    device, inline_tokens, parse_reader_dtype, reported_summary_text, Architecture, FloatDType,
    Kept, Processor, SeriesDescriptor, Text, Trainer,
};
use sha2::{Digest as _, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    path::PathBuf,
    sync::Arc,
    time::Instant,
};
use tape::record::Envelope;
use view::{Event, Op};

// classified(measured_machine): passages held in memory between reads of a sweep
/// Passages tokenized before a sweep reads them: a sweep's order of length is within this many.
const SWEEP_TEXTS: usize = 1 << 16;

pub(super) struct TextsOptions {
    pub tapes: Vec<PathBuf>,
    /// The last receipt read of each recording, where the passes it reads ahead of stop there.
    pub through: Option<u64>,
    pub reader: PathBuf,
    pub readings: PathBuf,
    pub report: PathBuf,
    pub device: String,
    pub reader_dtype: FloatDType,
    pub source: SourceMode,
    pub blobs: Option<PathBuf>,
    pub architecture: Architecture,
}
impl TextsOptions {
    pub(super) fn parse(args: impl Iterator<Item = String>) -> Result<Self, String> {
        let mut fields = BTreeMap::new();
        let mut tapes = Vec::new();
        let mut args = args;
        while let Some(flag) = args.next() {
            let value = args.next().ok_or_else(|| format!("missing {flag} value"))?;
            if flag == "--tape" {
                tapes.push(PathBuf::from(value));
            } else if fields.insert(flag, value).is_some() {
                return Err("duplicate argument".into());
            }
        }
        if tapes.is_empty() {
            return Err("missing --tape".into());
        }
        let mut path = |name: &str| {
            fields
                .remove(name)
                .map(PathBuf::from)
                .ok_or_else(|| format!("missing {name}"))
        };
        let reader = path("--reader")?;
        let readings = path("--readings")?;
        let report = path("--report")?;
        let device = fields.remove("--device").ok_or("missing --device")?;
        let through = match fields.remove("--through") {
            Some(cut) => Some(cut.parse().map_err(|_| "invalid --through")?),
            None => None,
        };
        let reader_dtype = match fields.remove("--reader-dtype") {
            Some(s) => parse_reader_dtype(&s)?,
            None => FloatDType::F32,
        };
        let source = match fields.remove("--source") {
            Some(s) => SourceMode::parse(&s)?,
            None => SourceMode::Auto,
        };
        let blobs = fields.remove("--blobs").map(PathBuf::from);
        let architecture = super::parse_architecture(&mut fields, false)?;
        if !fields.is_empty() {
            return Err(format!("unknown arguments: {:?}", fields.keys()));
        }
        Ok(Self {
            tapes,
            through,
            reader,
            readings,
            report,
            device,
            reader_dtype,
            source,
            blobs,
            architecture,
        })
    }
}

/// One recording's ledger stream, as the sweep read it.
#[derive(serde::Serialize)]
struct Read {
    tape: String,
    store: String,
    /// Ledger records read, and the receipt of the last.
    records: u64,
    last_cut: Option<u64>,
    /// Why the stream stopped before its end, where it did: a store still being written stops at
    /// its last whole record.
    ended: Option<String>,
    /// Passages first stated in this recording, of those the sweep had not met in an earlier one.
    passages: u64,
}

#[derive(Default, serde::Serialize)]
struct Report {
    /// The digest the readings are kept under: the coder's, as a pass of the same weights states it.
    coder: Option<String>,
    recordings: Vec<Read>,
    /// Distinct passages stated inline, and their tokens.
    passages: u64,
    tokens: u64,
    /// Passages already kept, and those read and kept now, with their tokens.
    found: u64,
    read: u64,
    read_tokens: u64,
    ledger_ns: u128,
    tokenize_ns: u128,
    read_ns: u128,
    wall_ns: u128,
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

pub(super) fn run(options: TextsOptions) -> Result<(), String> {
    let started = Instant::now();
    let mut trainer = Trainer::new(&options.reader, device(&options.device)?, options.architecture)?;
    if options.reader_dtype != FloatDType::F32 {
        trainer.set_reader_dtype(options.reader_dtype)?;
    }
    trainer.keep_readings(&options.readings);
    let coder = trainer.learned()?.coder;
    let processor = Processor::load(&options.reader).map_err(|e| e.to_string())?;
    let mut report = Report {
        coder: coder.kept_under().map(|digest| hex(&digest)),
        ..Report::default()
    };
    let mut met: BTreeSet<[u8; 32]> = BTreeSet::new();
    let mut waiting: Vec<Text> = Vec::new();
    let keep = |waiting: &mut Vec<Text>, report: &mut Report| -> Result<(), String> {
        if waiting.is_empty() {
            return Ok(());
        }
        let reading = Instant::now();
        let Kept { found, read, tokens } = coder.keep(waiting)?;
        report.found += found;
        report.read += read;
        report.read_tokens += tokens;
        report.read_ns += reading.elapsed().as_nanos();
        report.wall_ns = started.elapsed().as_nanos();
        waiting.clear();
        eprintln!("{}", serde_json::to_string(report).map_err(|e| e.to_string())?);
        Ok(())
    };
    let descriptors: BTreeMap<(String, String), SeriesDescriptor> = super::series_descriptors()
        .into_iter()
        .map(|d| ((d.publisher.clone(), d.measure.clone()), d))
        .collect();
    // Seed canonical declarative texts for registered series descriptors (exact same formatter
    // as `History::statements`; live `StreamTick`/`OfficialRelease` records also sweep their
    // concrete series codes and stream labels below).
    for desc in descriptors.values() {
        let summary = reported_summary_text(
            &desc.publisher,
            &desc.measure,
            &desc.measure,
            None,
            Some(desc),
        );
        let bytes = summary.as_bytes();
        let key: [u8; 32] = Sha256::digest(bytes).into();
        if met.insert(key) {
            let at = Instant::now();
            let tokens = inline_tokens(bytes, &processor)?;
            report.tokenize_ns += at.elapsed().as_nanos();
            report.passages += 1;
            report.tokens += u64::try_from(tokens.len()).map_err(|_| "a count of tokens")?;
            waiting.push(Text {
                version: SourceVersion {
                    source: exact::name::Source::of(exact::name::Scoped::of(
                        b"reported",
                        desc.publisher.as_bytes(),
                    )),
                    digest: Digest::from_bytes(&key).ok_or("series digest")?,
                },
                key,
                tokens: Arc::new(tokens),
            });
        }
    }
    for tape in &options.tapes {
        let try_ops = matches!(options.source, SourceMode::Auto | SourceMode::Ops);
        let ops_store = if try_ops {
            let found = Steps::open(tape).map_err(|e| e.to_string())?;
            if let Some(steps) = found.steps {
                let dir = steps.dir().to_path_buf();
                drop(steps);
                Some(dir)
            } else if options.source == SourceMode::Ops {
                let passed: Vec<String> = found
                    .passed
                    .iter()
                    .map(|(dir, why)| format!("{}: {why}", dir.display()))
                    .collect();
                return Err(format!(
                    "{} has no ops store whose records this build reads ({})",
                    tape.display(),
                    passed.join("; ")
                ));
            } else {
                None
            }
        } else {
            None
        };
        let collect_ops = |ops_slice: &[Op],
                               report: &mut Report,
                               met: &mut BTreeSet<[u8; 32]>,
                               waiting: &mut Vec<Text>|
         -> Result<(), String> {
            for op in ops_slice {
                let Op::Apply { event, .. } = op else { continue };
                match event {
                    Event::StreamTick {
                        party,
                        quantity,
                        stream_label,
                        ..
                    } => {
                        let publisher = String::from_utf8_lossy(party.id().code()).into_owned();
                        let measure = String::from_utf8_lossy(quantity.id().registry()).into_owned();
                        let series = String::from_utf8_lossy(quantity.id().code()).into_owned();
                        let desc = descriptors.get(&(publisher.clone(), measure.clone()));
                        let summary = reported_summary_text(
                            &publisher,
                            &measure,
                            &series,
                            Some(stream_label.as_str()),
                            desc,
                        );
                        let bytes = summary.as_bytes();
                        let key: [u8; 32] = Sha256::digest(bytes).into();
                        if met.insert(key) {
                            let at = Instant::now();
                            let tokens = inline_tokens(bytes, &processor)?;
                            report.tokenize_ns += at.elapsed().as_nanos();
                            report.passages += 1;
                            report.tokens +=
                                u64::try_from(tokens.len()).map_err(|_| "a count of tokens")?;
                            if let Some(read) = report.recordings.last_mut() {
                                read.passages += 1;
                            }
                            waiting.push(Text {
                                version: SourceVersion {
                                    source: exact::name::Source::of(exact::name::Scoped::of(
                                        b"reported",
                                        party.id().code(),
                                    )),
                                    digest: Digest::from_bytes(&key).ok_or("series digest")?,
                                },
                                key,
                                tokens: Arc::new(tokens),
                            });
                        }
                        continue;
                    }
                    Event::OfficialRelease {
                        party, quantity, ..
                    } => {
                        let publisher = String::from_utf8_lossy(party.id().code()).into_owned();
                        let measure = String::from_utf8_lossy(quantity.id().registry()).into_owned();
                        let series = String::from_utf8_lossy(quantity.id().code()).into_owned();
                        let desc = descriptors.get(&(publisher.clone(), measure.clone()));
                        let summary =
                            reported_summary_text(&publisher, &measure, &series, None, desc);
                        let bytes = summary.as_bytes();
                        let key: [u8; 32] = Sha256::digest(bytes).into();
                        if met.insert(key) {
                            let at = Instant::now();
                            let tokens = inline_tokens(bytes, &processor)?;
                            report.tokenize_ns += at.elapsed().as_nanos();
                            report.passages += 1;
                            report.tokens +=
                                u64::try_from(tokens.len()).map_err(|_| "a count of tokens")?;
                            if let Some(read) = report.recordings.last_mut() {
                                read.passages += 1;
                            }
                            waiting.push(Text {
                                version: SourceVersion {
                                    source: exact::name::Source::of(exact::name::Scoped::of(
                                        b"reported",
                                        party.id().code(),
                                    )),
                                    digest: Digest::from_bytes(&key).ok_or("series digest")?,
                                },
                                key,
                                tokens: Arc::new(tokens),
                            });
                        }
                        continue;
                    }
                    Event::ListingDeclared { .. } | Event::AgreementTerms { .. } => {}
                    Event::BookSnapshot { .. }
                    | Event::BookUpdates { .. }
                    | Event::TradePrint { .. }
                    | Event::RfqSignal { .. }
                    | Event::Determination { .. }
                    | Event::SettlementFinalized { .. }
                    | Event::LifecycleSignal { .. }
                    | Event::ClockReading { .. }
                    | Event::VenueTermDeclared(_)
                    | Event::SourceServed { .. }
                    | Event::SourceUnavailable { .. }
                    | Event::Maintenance { .. }
                    | Event::BalanceAttested { .. }
                    | Event::CashPosting { .. }
                    | Event::AccountTerms { .. }
                    | Event::AccountLifecycle { .. }
                    | Event::AccountSourceServed { .. }
                    | Event::AccountEvidence { .. }
                    | Event::PositionEvidence { .. }
                    | Event::PositionAttested { .. }
                    | Event::WordStated { .. }
                    | Event::OrderSubmitted { .. }
                    | Event::OrderDispatched { .. }
                    | Event::ForecastIssued { .. }
                    | Event::Fill { .. }
                    | Event::OrderState { .. } => continue,
                }
                let (Event::ListingDeclared { params, .. } | Event::AgreementTerms { params, .. }) =
                    event
                else {
                    continue;
                };
                for param in params {
                    let ParamValue::Inline { source, text } = &param.value else {
                        continue;
                    };
                    let bytes = text.bytes();
                    let key: [u8; 32] = Sha256::digest(bytes).into();
                    if !met.insert(key) {
                        continue;
                    }
                    let at = Instant::now();
                    let tokens = inline_tokens(bytes, &processor)?;
                    report.tokenize_ns += at.elapsed().as_nanos();
                    report.passages += 1;
                    report.tokens +=
                        u64::try_from(tokens.len()).map_err(|_| "a count of tokens")?;
                    if let Some(read) = report.recordings.last_mut() {
                        read.passages += 1;
                    }
                    waiting.push(Text {
                        version: SourceVersion {
                            source: source.clone(),
                            digest: Digest::from_bytes(&key).ok_or("inline digest")?,
                        },
                        key,
                        tokens: Arc::new(tokens),
                    });
                }
            }
            if waiting.len() >= SWEEP_TEXTS {
                keep(waiting, report)?;
            }
            Ok(())
        };
        if let Some(store) = ops_store {
            let mut ledger = LedgerReader::open(&store).map_err(|e| e.to_string())?;
            report.recordings.push(Read {
                tape: tape.display().to_string(),
                store: store.display().to_string(),
                records: 0,
                last_cut: None,
                ended: None,
                passages: 0,
            });
            loop {
                let at = Instant::now();
                let next = ledger.next_entry().map_err(|e| e.to_string())?;
                report.ledger_ns += at.elapsed().as_nanos();
                let Some((entry, _)) = next else { break };
                let cut = entry.step.transition.cut;
                if options.through.is_some_and(|through| cut > through) {
                    break;
                }
                let read = report.recordings.last_mut().ok_or("a recording being read")?;
                read.records += 1;
                read.last_cut = Some(cut);
                collect_ops(&entry.step.transition.ops, &mut report, &mut met, &mut waiting)?;
            }
            if let Some(read) = report.recordings.last_mut() {
                read.ended = ledger.ended().map(str::to_owned);
            }
        } else {
            // Direct predecoded TapeReader ledger-only sweep: skips all market book segments
            // and reads only permanent ledger declarations at full multi-core speed.
            let direct_mode = match options.source {
                SourceMode::Auto | SourceMode::Ledger | SourceMode::Ops => SourceMode::Ledger,
                SourceMode::Whole => SourceMode::Whole,
                SourceMode::Retained => SourceMode::Retained,
            };
            let mut reader = open_tape_reader(tape, options.blobs.as_deref(), direct_mode)?;
            let mut fold = Fold::with_blob_store(reader.blob_store());
            let pool = Pool::new().map_err(|e| format!("predecode pool: {e}"))?;
            let width = pool.width().max(1);
            let mut window: VecDeque<(Arc<Envelope>, Pending)> = VecDeque::new();
            let mut ended = false;
            report.recordings.push(Read {
                tape: tape.display().to_string(),
                store: format!("direct:{direct_mode:?}"),
                records: 0,
                last_cut: None,
                ended: None,
                passages: 0,
            });
            loop {
                let at = Instant::now();
                while window.len() < width && !ended {
                    match reader.read_next().map_err(|e| e.to_string())? {
                        Some(env) => {
                            let env = Arc::new(env);
                            let pending = pool.submit(Arc::clone(&env), fold.codecs());
                            window.push_back((env, pending));
                        }
                        None => ended = true,
                    }
                }
                let Some((env, pending)) = window.pop_front() else {
                    break;
                };
                let cut = env.seq.0;
                if options.through.is_some_and(|through| cut > through) {
                    break;
                }
                let outcome = fold.take_predecoded(&env, pending.wait());
                report.ledger_ns += at.elapsed().as_nanos();
                let read = report.recordings.last_mut().ok_or("a recording being read")?;
                read.records += 1;
                read.last_cut = Some(cut);
                collect_ops(&outcome.transition.ops, &mut report, &mut met, &mut waiting)?;
            }
        }
    }
    keep(&mut waiting, &mut report)?;
    std::fs::write(
        &options.report,
        serde_json::to_vec(&report).map_err(|e| e.to_string())?,
    )
    .map_err(|e| format!("{}: {e}", options.report.display()))
}
