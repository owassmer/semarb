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
use exact::schema::{Digest, ParamValue, SourceVersion};
use intake::ops::{LedgerReader, Steps};
use latent::world::{device, inline_tokens, Architecture, Kept, Processor, Text, Trainer};
use sha2::{Digest as _, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
    sync::Arc,
    time::Instant,
};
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
    for tape in &options.tapes {
        let found = Steps::open(tape).map_err(|e| e.to_string())?;
        let Some(steps) = found.steps else {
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
        };
        let store = steps.dir().to_path_buf();
        drop(steps);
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
            for op in &entry.step.transition.ops {
                let Op::Apply { event, .. } = op else { continue };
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
                    report.tokens += u64::try_from(tokens.len()).map_err(|_| "a count of tokens")?;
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
                keep(&mut waiting, &mut report)?;
            }
        }
        if let Some(read) = report.recordings.last_mut() {
            read.ended = ledger.ended().map(str::to_owned);
        }
    }
    keep(&mut waiting, &mut report)?;
    std::fs::write(
        &options.report,
        serde_json::to_vec(&report).map_err(|e| e.to_string())?,
    )
    .map_err(|e| format!("{}: {e}", options.report.display()))
}
