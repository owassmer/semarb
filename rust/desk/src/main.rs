//! The desk's one binary.
//!
//! - `desk tape check PATH`: what each segment of JSON lines at PATH holds.
//! - `desk tape handover SEGMENT`: what receipt costs the thread that hands a frame over.
//! - `desk tape import SOURCE TAPE`: the segments of JSON lines in SOURCE onto the tape TAPE.
//! - `desk tape segments TAPE`: what each segment of a tape holds.
//!   (Recording is the `capture` binary's: `capture record --plan PLAN --tape TAPE`.)
//! - `desk dataset export-permitted --tape TAPE --out OUT.jsonl[.zst] [--level L] [--max-records N]`:
//!   stream a tape directory through `dataset::Fold` into framed `.jsonl.zst` (or `.jsonl`).
//! - `desk dataset verify-bundle --bundle DIR [--tape TAPE] [--max-records N]`:
//!   cryptographically verify a `semarb-zstar-v5` `WeightBundle`, check exact Pinsker TV radius,
//!   and optionally replay a tape directly through `LatentEngine`.
//! - `desk host`: what this process states of itself as a writer.

mod tape_commands;

use std::env;
use std::path::Path;
use std::process::ExitCode;

use desk::{dataset_commands, this_run};

fn main() -> ExitCode {
    let arguments: Vec<String> = env::args().skip(1).collect();
    let words: Vec<&str> = arguments.iter().map(String::as_str).collect();
    match words.as_slice() {
        ["tape", "check", path] => tape_commands::check(Path::new(path)),
        ["tape", "handover", path] => tape_commands::handover(Path::new(path)),
        ["tape", "import", source, tape] => {
            tape_commands::import(Path::new(source), Path::new(tape))
        }
        ["tape", "segments", path] => tape_commands::segments_of(Path::new(path)),
        ["dataset", "export-permitted", rest @ ..] => dataset_commands::cli_export_permitted(rest),
        ["dataset", "verify-bundle", rest @ ..] => dataset_commands::cli_verify_bundle(rest),
        ["host"] => match this_run::run() {
            Ok(run) => {
                println!("{run:#?}");
                ExitCode::SUCCESS
            }
            Err(error) => {
                eprintln!("{error}");
                ExitCode::from(1)
            }
        },
        _ => {
            eprintln!(
                "usage: desk tape check PATH | tape handover SEGMENT | tape import SOURCE TAPE | tape segments TAPE | dataset export-permitted --tape TAPE --out OUT.jsonl[.zst] [--level L] [--max-records N] | dataset verify-bundle --bundle DIR [--tape TAPE] [--max-records N] | host"
            );
            ExitCode::from(2)
        }
    }
}
