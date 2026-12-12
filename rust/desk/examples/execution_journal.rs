//! Read-only aggregate control. The private graph is reconstructed twice and
//! compared by digest in process. No raw accounts, messages or identities leave it.
use desk::execution::ExecutionJournal;
use serde_json::{json, Value};
use std::path::Path;
use tape::blob::{digest_hex, sha256_bytes};

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let (dir, blobs) = match args.as_slice() {
        [tape] => (Path::new(tape), None),
        [tape, store] => (Path::new(tape), Some(Path::new(store))),
        _ => return Err("expected TAPE [BLOB_STORE]".into()),
    };
    let mut live = ExecutionJournal::open(dir, None, blobs)?;
    let cut = live.catch_up()?;
    let receipt = live.receipt()?;
    let seal = |v: &Value| {
        serde_json::to_vec(v)
            .map(|b| digest_hex(&sha256_bytes(&b)))
            .map_err(|e| e.to_string())
    };
    let digest = seal(&receipt)?;
    drop(live);
    let mut cold = ExecutionJournal::open(dir, None, blobs)?;
    for seq in 0..cut {
        if cold.step()? != Some(seq) {
            return Err("changed execution prefix".into());
        }
    }
    if digest != seal(&cold.receipt()?)? {
        return Err("execution replay differs".into());
    }
    let mut orders = 0;
    let mut fills = 0;
    let mut final_counts = 0;
    let mut fees = 0;
    let mut settlements = 0;
    let mut posted = 0;
    let mut linked = 0;
    let mut conflicts = 0;
    let accounts = receipt["accounts"].as_array().ok_or("accounts")?;
    for account in accounts {
        conflicts += account["conflicts"].as_u64().ok_or("conflicts")?;
        for order in account["orders"].as_array().ok_or("order table")? {
            orders += 1;
            let executions = order["fills"].as_array().ok_or("fills")?;
            fills += executions.len();
            fees += executions
                .iter()
                .filter(|f| f["reported_fee"].is_string())
                .count();
            final_counts += usize::from(order["terminal_quantity"].is_string());
        }
        settlements += account["settlements"]
            .as_array()
            .ok_or("settlements")?
            .len();
        for post in account["postings"].as_array().ok_or("postings")? {
            posted += 1;
            linked += usize::from(!post["cause"].is_null());
        }
    }
    println!(
        "{}",
        json!({"cut":cut,"sha256":digest,"pools":accounts.len(),"native_orders":orders,"terminal_quantities":final_counts,
        "fills":fills,"reported_fees":fees,"settlements":settlements,"postings":posted,"occurrence_links":linked,"conflicts":conflicts,
        "decisions":receipt["decisions"].as_array().ok_or("decisions")?.len(),"basket_legs":receipt["observed"].as_array().ok_or("observations")?.len()})
    );
    Ok(())
}
