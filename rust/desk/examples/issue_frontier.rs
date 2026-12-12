//! Read-only. Verify original shadow receipts and report the static separation
//! LP at each authenticated issue. Never write to the tape or issue directory.
use std::path::Path;

use desk::economic::shadow::crossing;
use desk::shadow::{IssuedComparisons, ShadowReplay};
use exact::num::Q;
use proposer::q_to_ratio_string as ratio;
use serde_json::json;
use tape::blob::digest_hex;

fn vector(x: &[Q]) -> Vec<String> {
    x.iter().map(ratio).collect()
}

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [tape, pairs] = args.as_slice() else {
        return Err("expected TAPE VERIFIED_COMPARISONS".into());
    };
    let mut replay = ShadowReplay::open(Path::new(tape), None, None)?;
    let cut = replay.poll()?.ok_or("empty tape")?;
    let mut cursor = IssuedComparisons::default();
    let mut independent_records = 0u128;
    let counts = cursor.through_with(&cut, Path::new(pairs), true, |assessment| {
        let issue = assessment.issue();
        independent_records += u128::from(issue.manifest.cut);
        let result = match crossing(assessment) {
            Ok(c) => json!({"margin_per_full_payout":ratio(&c.margin), "sides":c.sides,
                "levels":c.levels,"prices":vector(&c.prices),"probabilities":vector(&c.probabilities),
                "lift":vector(&c.lift),"dual":vector(&c.dual)}),
            Err(e) => json!({"refused":e}),
        };
        let response=match desk::settlement::response::issued(assessment) {
            Ok(r)=>{
                let terminal=desk::economic::release::terminal_sensitivity(&r)?;
                // The requested absolute gap and log order are numerical controls,
                // not evidence about release, activity, or forecast coverage.
                let gap=proposer::q_ratio_u64(1,1_000_000_000).map_err(|e|e.to_string())?;
                let forecast=match desk::economic::release::value(&r,12,&gap) {
                    Ok(valuation)=>valuation.receipt(),
                    Err(e)=>json!({"refused":e}),
                };
                let premium=match desk::economic::information::public_premium(&r){
                    Ok(value)=>value,
                    Err(reason)=>json!({"refused":reason}),
                };
                json!({"pre_fee_execution_hypothesis":terminal,"one_release":forecast,"gross_perfect_information":premium})
            },
            Err(e)=>json!({"refused":e}),
        };
        println!("{}", json!({"issue":issue.seq,"cut":issue.manifest.cut,"response":response,
            "tape":digest_hex(&issue.tape),"manifest":digest_hex(&issue.manifest_sha256),
            "survivors":assessment.survivors().iter().map(|s|digest_hex(&s.id)).collect::<Vec<_>>(),
            "flat_static_crossing_before_costs":result}));
        Ok(())
    })?;
    println!(
        "{}",
        json!({"tail":cut.decision().cut,"paired":counts.paired,"refused":counts.refused,
        "duplicates":counts.duplicates,"economic_records":cursor.economic_records(),
        "sum_paired_evidence_cuts":independent_records.to_string()})
    );
    if counts.paired == 0 {
        return Err("no eligible comparisons".into());
    }
    Ok(())
}
