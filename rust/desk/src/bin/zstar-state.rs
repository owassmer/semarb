//! Train and replay the shared state over the canonical receipt stream. This
//! binary has no writer, order channel, secret, or account-based predictor.
use desk::markout as observed;
#[path = "zstar-state/replay.rs"]
mod replay;
#[path = "zstar-state/score.rs"]
mod score;
#[cfg(test)]
#[path = "zstar-state/tests.rs"]
mod tests;
use std::{collections::BTreeMap, path::PathBuf};
struct Options {
    architecture: latent::world::Architecture,
    horizons: Vec<u64>,
    tape: PathBuf,
    reader: PathBuf,
    checkpoint: PathBuf,
    report: PathBuf,
    reads: Option<PathBuf>,
    device: String,
    through: Option<u64>,
    end: u64,
    batch: usize,
    rate: f64,
    resume: Option<PathBuf>,
}
impl Options {
    fn parse(mut args: impl Iterator<Item = String>) -> Result<Self, String> {
        let command = args.next().ok_or("expected train or serve")?;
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
        let batch = optional(&mut fields, "--batch", "32")
            .parse()
            .map_err(|_| "invalid batch")?;
        let rate: f64 = optional(&mut fields, "--rate", "0.00001")
            .parse()
            .map_err(|_| "invalid rate")?;
        if batch == 0 || rate <= 0. || !rate.is_finite() {
            return Err("invalid optimizer settings".into());
        }
        let through = match command.as_str() {
            "train" => Some(
                fields
                    .remove("--train-through")
                    .ok_or("missing --train-through")?
                    .parse()
                    .map_err(|_| "invalid training cut")?,
            ),
            "serve" => None,
            _ => return Err("expected train or serve".into()),
        };
        let end = fields
            .remove("--score-through")
            .ok_or("missing --score-through")?
            .parse()
            .map_err(|_| "invalid scoring cut")?;
        if through.is_some_and(|t| t >= end) {
            return Err("scoring prefix must extend training".into());
        }
        let reads = fields.remove("--reads").map(PathBuf::from);
        let resume = fields.remove("--resume").map(PathBuf::from);
        if through.is_none() && (reads.is_none() || resume.is_some()) {
            return Err("serve requires --reads and takes its weights from --checkpoint".into());
        }
        let device = optional(&mut fields, "--device", "flex");
        // Experimental markout clocks (one second through one hour), not
        // a guessed latency or a cutoff for eventual settlement.
        let horizons = optional(
            &mut fields,
            "--horizons-ns",
            "1000000000,60000000000,3600000000000",
        )
        .split(',')
        .map(|s| s.parse::<u64>().map_err(|_| "invalid markout horizon"))
        .collect::<Result<Vec<_>, _>>()?;
        let mut path = |name: &str| {
            fields
                .remove(name)
                .map(PathBuf::from)
                .ok_or_else(|| format!("missing {name}"))
        };
        let mut options = Self {
            horizons,
            architecture: latent::world::Architecture::default(),
            tape: path("--tape")?,
            reader: path("--reader")?,
            checkpoint: path("--checkpoint")?,
            report: path("--report")?,
            reads,
            device,
            through,
            end,
            batch,
            rate,
            resume,
        };
        for (flag, d) in [
            ("--width", &mut options.architecture.width),
            ("--heads", &mut options.architecture.heads),
            ("--layers", &mut options.architecture.blocks),
        ] {
            if let Some(s) = fields.remove(flag) {
                if options.through.is_none() || options.resume.is_some() {
                    return Err("checkpoint defines architecture".into());
                }
                *d = s.parse().map_err(|_| format!("invalid {flag}"))?;
            }
        }
        options.architecture.check()?;
        if !fields.is_empty() {
            return Err(format!("unknown arguments: {:?}", fields.keys()));
        }
        Ok(options)
    }
}
fn execute() -> Result<(), String> {
    let words = std::env::args().skip(1).collect::<Vec<_>>();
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
    Options::parse(words.into_iter()).and_then(replay::run)
}
fn main() {
    if let Err(why) = execute() {
        eprintln!("zstar-state: {why}");
        std::process::exit(1)
    }
}
