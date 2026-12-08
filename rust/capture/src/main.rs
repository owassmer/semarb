//! The recorder's binary.
//!
//! - `capture record --plan PLAN --catalog CATALOG --tape TAPE [--seconds N]`: run the plan into
//!   TAPE. CATALOG is the compiled catalog (`rows/compiled/pure.json`); an entry whose origin and
//!   channel it does not hold has no reader, and the plan is refused before the tape opens.
//! - `capture check-plan PLAN CATALOG`: hold a plan to its grammar and to the catalog, and print
//!   its digest.
//! - `capture verify-replay TAPE`: replay every `capture/act` trace against TAPE.
//! - `capture host`: what this process states of itself as a writer.

use std::env;
use std::path::Path;
use std::process::ExitCode;

use tape::this_run;

fn main() -> ExitCode {
    let arguments: Vec<String> = env::args().skip(1).collect();
    let words: Vec<&str> = arguments.iter().map(String::as_str).collect();
    match words.as_slice() {
        ["record", "--plan", plan, "--catalog", catalog, "--tape", tape] => {
            capture::cli_record(Path::new(plan), Path::new(catalog), Path::new(tape), None)
        }
        ["record", "--plan", plan, "--catalog", catalog, "--tape", tape, "--seconds", secs] => {
            match secs.parse::<u64>() {
                Ok(s) => capture::cli_record(
                    Path::new(plan),
                    Path::new(catalog),
                    Path::new(tape),
                    Some(s),
                ),
                Err(err) => {
                    eprintln!("invalid --seconds {secs:?}: {err}");
                    ExitCode::from(2)
                }
            }
        }
        ["check-plan", plan, catalog] => {
            capture::cli_check_plan(Path::new(plan), Path::new(catalog))
        }
        ["verify-replay", tape] => capture::cli_verify_replay(Path::new(tape)),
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
                "usage: capture record --plan PLAN --catalog CATALOG --tape TAPE [--seconds N] | check-plan PLAN CATALOG | verify-replay TAPE | host"
            );
            ExitCode::from(2)
        }
    }
}
