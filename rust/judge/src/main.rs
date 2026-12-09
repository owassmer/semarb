//! Check archived endpoint responses against the contingent-predicate partition.

use std::error::Error;
use std::path::Path;
use std::process::ExitCode;

use reading::relation::{Reading, Relation};
use serde_json::Value;

fn check_recorded(path: &Path) -> Result<usize, Box<dyn Error>> {
    let capture: Value = serde_json::from_slice(&std::fs::read(path)?)?;
    let criteria: serde_json::Map<String, Value> = Relation::ALL
        .into_iter()
        .map(|option| (option.key().to_owned(), Value::from(option.label())))
        .collect();
    if capture["criteria"] != Value::Object(criteria) {
        return Err("the capture's partition differs from the seven contingent relations".into());
    }
    let models = capture["models"]
        .as_object()
        .ok_or("the capture's deployments")?;
    let mut count = 0;
    for model in models.values() {
        let answers = model["answers"].as_array().ok_or("the recorded answers")?;
        for answer in answers {
            let probabilities = answer["probabilities"]
                .as_object()
                .ok_or("the answer's options")?;
            Reading::from_answer(probabilities)?;
            count += 1;
        }
    }
    if count == 0 {
        return Err("the capture holds no answers".into());
    }
    Ok(count)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [command, path] = args.as_slice() else {
        eprintln!("usage: judge check-recorded <capture>");
        return ExitCode::FAILURE;
    };
    if command != "check-recorded" {
        eprintln!("usage: judge check-recorded <capture>");
        return ExitCode::FAILURE;
    }
    match check_recorded(Path::new(path)) {
        Ok(count) => {
            println!("{count} recorded distributions give the entire seven-way partition");
            ExitCode::SUCCESS
        }
        Err(reason) => {
            eprintln!("judge: {reason}");
            ExitCode::FAILURE
        }
    }
}
