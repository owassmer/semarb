//! The desk's one binary.
//!
//! - `desk tape check PATH`: what each segment of JSON lines at PATH holds.
//! - `desk tape handover SEGMENT`: what receipt costs the thread that hands a frame over.
//! - `desk tape import SOURCE TAPE`: the segments of JSON lines in SOURCE onto the tape TAPE.
//! - `desk tape segments TAPE`: what each segment of a tape holds.
//! - `desk host`: what this process states of itself as a writer.

mod tape_commands;
mod this_run;

use std::env;
use std::path::Path;
use std::process::ExitCode;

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
                "usage: desk tape check PATH | tape handover SEGMENT | tape import SOURCE TAPE | tape segments TAPE | host"
            );
            ExitCode::from(2)
        }
    }
}
