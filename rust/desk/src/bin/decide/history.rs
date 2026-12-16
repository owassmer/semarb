//! Repair the decision reader through the shared split history.
use super::{Replica, Tally};
use std::path::Path;
pub(super) use desk::history::hold;

pub(super) fn advance_replica_forward(
    tape: &Path,
    mut replica: Replica,
    target: u64,
    tally: &mut Tally,
    chain: &mut [u8; 32],
    mut deliver: impl FnMut(&mut Tally, [u8; 32]) -> Result<(), String>,
) -> Result<Replica, String> {
    let start = replica.next();
    if tally.cut != start || target <= start || replica.chain() != Some(*chain) {
        return Err(format!(
            "gap cursor mismatch: evidence {}, replica {start}, target {target}",
            tally.cut
        ));
    }
    let mut history = desk::history::Joined::new(tape, replica.heads(), target);
    while let Some(rows) = history.next_rows(|| deliver(tally, *chain))? {
        let at = rows.at().map_err(|e| e.to_string())?;
        if at < start {
            return Err(format!(
                "unseen step at {at} before decision prefix {start}"
            ));
        }
        let applied = replica
            .apply(&rows)
            .map_err(|e| format!("join at {at}: {e}"))?;
        tally.step_published(&applied, replica.folded(), replica.heads())?;
        *chain = applied.chain;
    }
    let next = replica.next();
    if next != tally.cut || next > target {
        return Err(format!("unpaired evidence after recovery at {next}"));
    }
    tally.gaps.push((start, next));
    Ok(replica)
}
