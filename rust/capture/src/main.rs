//! The recorder's binary.
//!
//! - `capture record --plan PLAN --tape TAPE [--seconds N]`: run the capture into TAPE.
//! - `capture check-plan PLAN`: validate a capture plan and print its canonical digest.
//! - `capture verify-replay TAPE`: replay every `capture/act` trace against TAPE.
//! - `capture print-default-plan`: emit the default read-only capture plan JSON.
//! - `capture host`: what this process states of itself as a writer.

use std::env;
use std::path::Path;
use std::process::ExitCode;

use capture::this_run;

fn main() -> ExitCode {
    let arguments: Vec<String> = env::args().skip(1).collect();
    let words: Vec<&str> = arguments.iter().map(String::as_str).collect();
    match words.as_slice() {
        ["record", "--plan", plan, "--tape", tape] => {
            capture::cli_record(Path::new(plan), Path::new(tape), None)
        }
        ["record", "--plan", plan, "--tape", tape, "--seconds", secs] => {
            match secs.parse::<u64>() {
                Ok(s) => capture::cli_record(Path::new(plan), Path::new(tape), Some(s)),
                Err(err) => {
                    eprintln!("invalid --seconds {secs:?}: {err}");
                    ExitCode::from(2)
                }
            }
        }
        ["check-plan", plan] => capture::cli_check_plan(Path::new(plan)),
        ["verify-replay", tape] => capture::cli_verify_replay(Path::new(tape)),
        ["print-default-plan"] => capture::cli_print_default_plan(),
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
                "usage: capture record --plan PLAN --tape TAPE [--seconds N] | check-plan PLAN | verify-replay TAPE | print-default-plan | host"
            );
            ExitCode::from(2)
        }
    }
}
