//! Train, replay, and live-follow the shared state over the canonical receipt stream. This
//! binary has no writer, order channel, secret, or account-based predictor.
use desk::markout as observed;
#[path = "zstar-state/benchmark.rs"]
mod benchmark;
#[path = "zstar-state/evaluate.rs"]
mod evaluate;
#[path = "zstar-state/fit.rs"]
mod fit;
#[path = "zstar-state/frame.rs"]
mod frame;
#[path = "zstar-state/follow.rs"]
mod follow;
#[path = "zstar-state/joint.rs"]
mod joint;
#[path = "zstar-state/replay.rs"]
mod replay;
#[path = "zstar-state/sample.rs"]
mod sample;
#[path = "zstar-state/score.rs"]
mod score;
#[path = "zstar-state/stream.rs"]
mod stream;
#[path = "zstar-state/texts.rs"]
mod texts;
#[path = "zstar-state/whiten.rs"]
mod whiten;
#[cfg(test)]
#[path = "zstar-state/tests.rs"]
mod tests;
use std::{collections::BTreeMap, path::PathBuf};

/// The allocator capture and decide run on. A label pass's catalog burst allocates and frees small
/// maps and readings by the million across the fold, the history and the coder, and glibc's
/// allocator was about 15% of its time on tape 2002Z (perf, 2026-12-14).
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;
struct PriorOptions {
    dir: PathBuf,
    sha256: [u8; 32],
    before_ns: u64,
}
fn parse_prior(fields: &mut BTreeMap<String, String>) -> Result<Option<PriorOptions>, String> {
    let prior_dir = fields.remove("--prior").map(PathBuf::from);
    let prior_hex = fields.remove("--prior-sha256");
    let prior_before = fields.remove("--prior-before-ns");
    match (prior_dir, prior_hex, prior_before) {
        (None, None, None) => Ok(None),
        (Some(dir), Some(hex), Some(before)) => {
            let digest = exact::schema::Digest::from_lower_hex(hex.as_bytes())
                .ok_or("invalid --prior-sha256 hex digest")?;
            let sha256: [u8; 32] = digest
                .bytes()
                .try_into()
                .map_err(|_| "prior digest length")?;
            let before_ns = before
                .parse::<u64>()
                .map_err(|_| "invalid --prior-before-ns")?;
            Ok(Some(PriorOptions {
                dir,
                sha256,
                before_ns,
            }))
        }
        _ => Err("--prior requires --prior-sha256 and --prior-before-ns together".into()),
    }
}
// Experimental observation times, independent of the eventual settlement.
fn horizons(fields: &mut BTreeMap<String, String>) -> Result<Vec<u64>, String> {
    let clocks = match fields.remove("--horizons-ns") {
        Some(value) => value,
        None => "1000000000,60000000000,3600000000000".to_owned(),
    };
    clocks.split(',')
        .map(|s| s.parse::<u64>().map_err(|_| "invalid markout horizon".to_owned()))
        .collect()
}

struct Options {
    inspect: bool,
    /// Rank recall exhaustively too at observations 1, 2, 4, 8, … and report how near it came
    /// (`--audit-recall true`): for runs on the real tape, never for a test's few steps.
    audit_recall: bool,
    architecture: latent::world::Architecture,
    horizons: Vec<u64>,
    tape: PathBuf,
    reader: PathBuf,
    prior: Option<PriorOptions>,
    checkpoint: PathBuf,
    report: PathBuf,
    reads: Option<PathBuf>,
    device: String,
    through: Option<u64>,
    /// The last cut the run reads: stated, or (`examples --score-through end`) the tape's last
    /// record, which only reading the tape finds.
    end: Option<u64>,
    batch: usize,
    rates: latent::world::Rates,
    resume: Option<PathBuf>,
    /// `examples`: write every label the recording matures as a row of a set of examples in
    /// this directory, in segments of this many rows, and train and issue nothing.
    rows: Option<(PathBuf, u64)>,
    /// Observations drawn at each horizon's ticks (`latent/HORIZONS.md`) rather than at every
    /// book change: books an hour of tape per stratum and horizon, ticks per horizon length, and a
    /// declaration read at tick zero with chance one in this many.
    sample: Option<SampleOptions>,
    /// Where texts' readings are kept across runs (`latent::world` readings): found there where an
    /// earlier run of the same weights read them, kept there where this run reads them. Only for
    /// runs whose weights do not change (`examples`, `serve`).
    readings: Option<PathBuf>,
    /// Whether the run folds System One and writes the labels it states: each factor of rows's
    /// joint label, and the lessons settlements teach (`--system-one false` labels each claim
    /// alone and teaches nothing, and runs at the cost of the panel and the history alone).
    system_one: bool,
    /// Reader precision (`f32` or `f16` for fixed-reader sweeps / examples / serve).
    reader_dtype: latent::world::FloatDType,
    /// Input source mode (`auto`, `ops`, `whole`, `retained`, `ledger`).
    source: stream::SourceMode,
    /// Optional shared blob directory overriding `tape/blobs`.
    blobs: Option<PathBuf>,
    /// Optional starting cut for sharded example generation (warms View/History/SystemOne before
    /// emitting draws/rows from `from_cut` onward, or fast-starts from `ops::resume_at`).
    from_cut: Option<u64>,
    /// Optional starting wall-clock timestamp (ns) before which draws/rows are suppressed while
    /// View/History/SystemOne warm cleanly.
    start_wall_ns: Option<u64>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SampleOptions {
    pub(crate) budget: u64,
    pub(crate) windows: u64,
    pub(crate) declared_one_in: u64,
}
impl Options {
    fn parse(mut args: impl Iterator<Item = String>) -> Result<Self, String> {
        let command = args.next().ok_or("expected preflight, train, serve or examples")?;
        let mut fields = BTreeMap::new();
        while let Some(flag) = args.next() {
            let value = args.next().ok_or_else(|| format!("missing {flag} value"))?;
            if fields.insert(flag, value).is_some() {
                return Err("duplicate argument".into());
            }
        }
        let optional =
            |m: &mut BTreeMap<String, String>, key: &str, default: &str| match m.remove(key) {
                Some(x) => x,
                None => default.into(),
            };
        let batch = optional(&mut fields, "--batch", "256")
            .parse()
            .map_err(|_| "invalid batch")?;
        let rates = parse_rates(&mut fields)?;
        if batch == 0 {
            return Err("invalid optimizer settings".into());
        }
        let through = match command.as_str() {
            "train" | "preflight" => Some(
                fields
                    .remove("--train-through")
                    .ok_or("missing --train-through")?
                    .parse()
                    .map_err(|_| "invalid training cut")?,
            ),
            "serve" | "examples" => None,
            _ => return Err("expected preflight, train, serve or examples".into()),
        };
        let sample = match fields.remove("--budget") {
            Some(budget) => Some(SampleOptions {
                budget: budget.parse().map_err(|_| "invalid --budget")?,
                windows: optional(&mut fields, "--windows", "8")
                    .parse()
                    .map_err(|_| "invalid --windows")?,
                declared_one_in: optional(&mut fields, "--declared-one-in", "64")
                    .parse()
                    .map_err(|_| "invalid --declared-one-in")?,
            }),
            None => None,
        };
        let rows = if command == "examples" {
            let dir = fields.remove("--rows").map(PathBuf::from).ok_or("missing --rows")?;
            let per_segment = optional(&mut fields, "--segment-rows", "65536")
                .parse()
                .map_err(|_| "invalid --segment-rows")?;
            Some((dir, per_segment))
        } else {
            None
        };
        let end = match fields.remove("--score-through").ok_or("missing --score-through")?.as_str() {
            "end" if command == "examples" => None,
            "end" => return Err("only examples reads to the tape's end; state the cut".into()),
            cut => Some(cut.parse::<u64>().map_err(|_| "invalid scoring cut")?),
        };
        if through.is_some_and(|t| end.is_none_or(|end| t > end || (command != "preflight" && t == end))) {
            return Err("scoring prefix must extend training".into());
        }
        let reads = fields.remove("--reads").map(PathBuf::from);
        let resume = fields.remove("--resume").map(PathBuf::from);
        if rows.is_some() {
            if reads.is_some() {
                return Err("examples issues no reads".into());
            }
        } else if through.is_none() && (reads.is_none() || resume.is_some()) {
            return Err("serve requires --reads and takes its weights from --checkpoint".into());
        }
        let prior = parse_prior(&mut fields)?;
        let readings = fields.remove("--readings").map(PathBuf::from);
        if readings.is_some() && through.is_some() {
            return Err(
                "a run that trains changes its coder every step: readings are kept only by examples and serve"
                    .into(),
            );
        }
        let device = optional(&mut fields, "--device", "flex");
        let reader_dtype = match fields.remove("--reader-dtype") {
            Some(s) => latent::world::parse_reader_dtype(&s)?,
            None => latent::world::FloatDType::F32,
        };
        if reader_dtype != latent::world::FloatDType::F32
            && through.is_some()
            && rates.reader > 0.0
        {
            return Err(
                "--reader-dtype f16 is only supported in fixed-reader (--rate 0), examples, or serve mode"
                    .into(),
            );
        }
        let source = match fields.remove("--source") {
            Some(s) => stream::SourceMode::parse(&s)?,
            None => stream::SourceMode::Auto,
        };
        let blobs = fields.remove("--blobs").map(PathBuf::from);
        let from_cut = match fields.remove("--from-cut") {
            Some(s) => Some(s.parse::<u64>().map_err(|_| "invalid --from-cut")?),
            None => None,
        };
        let start_wall_ns = match fields.remove("--start-wall-ns") {
            Some(s) => Some(s.parse::<u64>().map_err(|_| "invalid --start-wall-ns")?),
            None => None,
        };
        let system_one = match optional(&mut fields, "--system-one", "true").as_str() {
            "true" => true,
            "false" => false,
            other => return Err(format!("--system-one takes true or false, not {other}")),
        };
        let audit_recall = match optional(&mut fields, "--audit-recall", "false").as_str() {
            "true" => true,
            "false" => false,
            other => return Err(format!("--audit-recall takes true or false, not {other}")),
        };
        let horizons = horizons(&mut fields)?;
        let mut path = |name: &str| {
            fields
                .remove(name)
                .map(PathBuf::from)
                .ok_or_else(|| format!("missing {name}"))
        };
        let mut options = Self {
            inspect: command == "preflight",
            audit_recall,
            horizons,
            architecture: latent::world::Architecture::default(),
            tape: path("--tape")?,
            reader: path("--reader")?,
            prior,
            checkpoint: if command == "preflight" || rows.is_some() {
                PathBuf::new()
            } else {
                path("--checkpoint")?
            },
            report: path("--report")?,
            reads,
            device,
            through,
            end,
            batch,
            rates,
            resume,
            rows,
            sample,
            readings,
            system_one,
            reader_dtype,
            source,
            blobs,
            from_cut,
            start_wall_ns,
        };
        options.architecture = parse_architecture(
            &mut fields,
            (options.through.is_none() && options.rows.is_none()) || options.resume.is_some(),
        )?;
        if options.inspect
            && (options.resume.is_some() || options.reads.is_some() || options.through != end)
        {
            return Err(
                "preflight must end at its training boundary and cannot issue or resume".into(),
            );
        }
        if !fields.is_empty() {
            return Err(format!("unknown arguments: {:?}", fields.keys()));
        }
        Ok(options)
    }
}
/// The network's architecture: the default, with each dimension a flag states. Where a checkpoint
/// the run resumes defines it (`fixed`), a flag stating one is refused.
fn parse_architecture(
    fields: &mut BTreeMap<String, String>,
    fixed: bool,
) -> Result<latent::world::Architecture, String> {
    let mut architecture = latent::world::Architecture::default();
    for (flag, d) in [
        ("--width", &mut architecture.width),
        ("--heads", &mut architecture.heads),
        ("--layers", &mut architecture.blocks),
        ("--scales", &mut architecture.scales),
        ("--neighbors", &mut architecture.neighbors),
        ("--probes", &mut architecture.probes),
        ("--recall", &mut architecture.recall),
    ] {
        if let Some(s) = fields.remove(flag) {
            if fixed {
                return Err("checkpoint defines architecture".into());
            }
            *d = s.parse().map_err(|_| format!("invalid {flag}"))?;
        }
    }
    architecture.check()?;
    Ok(architecture)
}
/// The step sizes a run takes (`latent::world::Rates`): `--rate` the reader's, zero fixing the
/// reader and its pooling for the run, `--head-rate` the rest of the network's, `--warmup` the steps
/// both rise over, `--clip` the largest global gradient norm a step takes, where stated.
fn parse_rates(fields: &mut BTreeMap<String, String>) -> Result<latent::world::Rates, String> {
    let mut number = |flag: &str, default: &str| -> String {
        match fields.remove(flag) {
            Some(stated) => stated,
            None => default.to_owned(),
        }
    };
    let reader: f64 = number("--rate", "0.00001")
        .parse()
        .map_err(|_| "invalid --rate")?;
    let heads: f64 = number("--head-rate", "0.0003")
        .parse()
        .map_err(|_| "invalid --head-rate")?;
    let warmup: u64 = number("--warmup", "256")
        .parse()
        .map_err(|_| "invalid --warmup")?;
    let weight_decay: f64 = number("--weight-decay", "0.0001")
        .parse()
        .map_err(|_| "invalid --weight-decay")?;
    let clip = match fields.remove("--clip") {
        Some(clip) => Some(clip.parse::<f32>().map_err(|_| "invalid --clip")?),
        None => None,
    };
    let min_heads: f64 = match fields.remove("--min-head-rate") {
        Some(v) => v.parse().map_err(|_| "invalid --min-head-rate")?,
        None => heads,
    };
    let total_steps = match fields.remove("--total-steps") {
        Some(v) => Some(v.parse::<u64>().map_err(|_| "invalid --total-steps")?),
        None => None,
    };
    if reader < 0.
        || !reader.is_finite()
        || heads <= 0.
        || !heads.is_finite()
        || weight_decay < 0.
        || !weight_decay.is_finite()
        || min_heads < 0.
        || !min_heads.is_finite()
        || min_heads > heads
        || clip.is_some_and(|c| c <= 0. || !c.is_finite())
    {
        return Err("invalid optimizer settings".into());
    }
    Ok(latent::world::Rates {
        reader,
        heads,
        warmup,
        clip,
        weight_decay,
        min_heads,
        total_steps,
    })
}
/// Declarative `SeriesDescriptor` table populated directly from `intake::series_meanings()`
/// (`codec::message::SeriesMeaning`), keeping `rust/latent` strictly free of `codec`/`intake` edges.
fn series_descriptors() -> Vec<latent::world::SeriesDescriptor> {
    intake::series_meanings()
        .iter()
        .map(|m| latent::world::SeriesDescriptor {
            publisher: m.publisher.to_owned(),
            measure: m.measure.to_owned(),
            roles: m
                .role
                .iter()
                .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
                .collect(),
            unit: format!("{:?}", m.unit),
            subject_registry: m.subject.map(str::to_owned),
        })
        .collect()
}

fn execute() -> Result<(), String> {
    let words = std::env::args().skip(1).collect::<Vec<_>>();
    if let Some((cmd, rest)) = words.split_first() {
        if cmd == "follow" {
            return follow::FollowOptions::parse(rest.iter().cloned()).and_then(follow::run);
        }
        if cmd == "fit" {
            return fit::FitOptions::parse(rest.iter().cloned()).and_then(fit::run);
        }
        if cmd == "evaluate" {
            return evaluate::EvaluateOptions::parse(rest.iter().cloned()).and_then(evaluate::run);
        }
        if cmd == "texts" {
            return texts::TextsOptions::parse(rest.iter().cloned()).and_then(texts::run);
        }
        if cmd == "whiten" {
            return whiten::WhitenOptions::parse(rest.iter().cloned()).and_then(whiten::run);
        }
    }
    if let [cmd, tape, through] = words.as_slice() {
        if cmd == "timing" {
            let r = observed::latency::Routes::replay(
                std::path::Path::new(tape),
                through
                    .parse()
                    .map_err(|_| "expected last timing sequence")?,
            )?;
            println!("{r}");
            return Ok(());
        }
    }
    if let [cmd, dir] = words.as_slice() {
        if cmd == "set" {
            return census(std::path::Path::new(dir));
        }
    }
    Options::parse(words.into_iter()).and_then(replay::run)
}
/// `set <dir>`: read a set of examples whole, every segment held to its seal and to what its
/// writer stated, and print what it holds: its extent, the weights its observations were recalled
/// and coded by, and its rows by kind, named as a run's report names its targets and lessons.
///
/// For each kind it also states what the labels are, as the venue made them: of a read of a
/// quoted price, how many came to exactly the price quoted when the read was made (a price is a
/// whole number of the venue's ticks, so no change is a value a label takes exactly); of a fill,
/// how many filled none of the order, part, and all of it.
fn census(dir: &std::path::Path) -> Result<(), String> {
    println!("{}", census_report(dir)?);
    Ok(())
}
fn census_report(dir: &std::path::Path) -> Result<serde_json::Value, String> {
    use latent::world::{dataset, Target};
    #[derive(Default, serde::Serialize)]
    struct Kind {
        rows: u64,
        with_table: u64,
        /// Reads of a quoted price whose read stated a quote: rows, and those whose label is it.
        quoted: u64,
        at_quote: u64,
        /// Reads of a price whose cell of the venue's grid the set holds.
        on_grid: u64,
        /// Fills: none, part, all of the order.
        filled: [u64; 3],
    }
    let set = dataset::Reader::open(dir)?;
    let mut kinds = BTreeMap::<String, Kind>::new();
    let mut rows = 0u64;
    for segment in 0..set.extent().segments {
        for row in set.segment(segment)? {
            let name = match &row.example.target {
                Target::Scalar { query, .. } | Target::Fill { query, .. } => score::label(query),
                Target::Reading(lesson) => format!("lesson {}", lesson.choice.task),
                Target::Native { .. } => "native".into(),
                Target::Decision(_) => "decision".into(),
            };
            let kind = kinds.entry(name).or_default();
            kind.rows += 1;
            kind.with_table += u64::from(row.table.is_some());
            match &row.example.target {
                Target::Scalar { query, cell, .. } => {
                    // Absolute prices can round to the same float several ticks
                    // apart. The grid displacement was taken in exact quantities.
                    if let (Some((_, true)), Some(c)) = (query.frame(), cell) {
                        kind.quoted += 1;
                        kind.at_quote += u64::from(c.value == 0.);
                    }
                    kind.on_grid += u64::from(cell.is_some());
                }
                Target::Fill { query, outcome } => {
                    let order = &query.action.as_ref().ok_or("a fill without its order")?.quantity;
                    match outcome {
                        latent::world::FillObservation::Observed { filled } => {
                            let class = if filled.is_zero() {
                                0
                            } else if filled == order {
                                2
                            } else {
                                1
                            };
                            kind.filled[class] += 1;
                        }
                        latent::world::FillObservation::RightCensoredEmpty { .. }
                        | latent::world::FillObservation::RightCensoredPartial { .. }
                        | latent::world::FillObservation::Interval { .. } => {}
                    }
                }
                Target::Reading(_) | Target::Native { .. } | Target::Decision(_) => {}
            }
            rows += 1;
        }
    }
    let withdrawn = set.withdrawals()?;
    if rows.checked_add(withdrawn) != Some(set.extent().rows) {
        return Err("a set whose segments do not hold the rows it states".into());
    }
    let origin = set.origin();
    Ok(serde_json::json!({
        "segments": set.extent().segments,
        "rows": rows,
        "withdrawn_rows": withdrawn,
        "complete_through": set.extent().complete,
        "weights_checkpoint": origin.checkpoint,
        "weights_steps": origin.steps,
        "weights_trained_through": origin.through,
        "rows_with_table": kinds.values().map(|k| k.with_table).sum::<u64>(),
        "kinds": kinds,
    }))
}
fn main() {
    if let Err(why) = execute() {
        eprintln!("zstar-state: {why}");
        std::process::exit(1)
    }
}
