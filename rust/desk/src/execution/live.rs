//! Long-lived sequencer consumer. A successful publication wakes us, not a
//! timer, polling an archive, or an order sent by an external caller. A lost
//! sequence or a disconnect terminates this cursor and disables further sends.
mod status;
pub(super) use status::policy;
use super::ExecutionJournal;
use crate::{economic::EconomicDecision, persistence::persist_live_with_blob_store};
use serde_json::{json, Value};
use std::path::Path;

pub fn commit(
    journal: &mut ExecutionJournal,
    tape: &Path,
    choice: Option<&EconomicDecision>,
    persist: bool,
    dispatch: bool,
) -> Result<Value, String> {
    let cut = journal.desk().view().cut_u64();
    if dispatch && !persist {
        return Err("dispatch requires durable decision".into());
    }
    let Some(d) = choice else {
        return Ok(json!({"cut":cut,"decision":"hold"}));
    };
    if d.cut != cut || !d.admitted || d.activation.is_none() {
        return Err("not an activated program at current cut".into());
    }
    if !persist {
        return Ok(json!({"cut":cut,"decision":"eligible"}));
    }
    let seq =
        persist_live_with_blob_store(tape, &journal.desk().blob_store(), journal.desk().view(), d)?;
    if dispatch {
        return journal.dispatch(seq.0);
    }
    Ok(json!({"cut":cut,"decision_seq":seq.0,"decision":"recorded"}))
}

pub fn serve(
    tape: &Path,
    archive: Option<&Path>,
    blobs: Option<&Path>,
    persist: bool,
    dispatch: bool,
) -> Result<(), String> {
    if dispatch && (!persist || archive.is_some()) {
        return Err("dispatch requires live authority and durable evidence".into());
    }
    let mut journal = ExecutionJournal::live(tape, archive, blobs).map_err(|_|"live_journal_unavailable")?;
    println!(
        "LIVE {}",
        json!({"cut":journal.desk().view().cut_u64(),"dispatch":dispatch})
    );
    loop {
        let (issue, funding) = journal.next_decision().map_err(|_|"live_prefix_unavailable")?;
        let cut=journal.desk().view().cut_u64();
        let (choice, rows) = journal.select().map_err(|_|format!("selection_failed issue={issue:?} cut={cut}"))?;
        let result = commit(&mut journal, tape, choice.as_ref(), persist, dispatch)
            .map_err(|_|format!("commit_requires_reconciliation issue={issue:?} cut={cut}"))?;
        println!("POLICY {}",policy(issue,funding,cut,&rows,&result));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tape::{
        clock::Stamp,
        record::{Direction, Record},
        retention::StorageClass,
        store::{TapeConfig, TapeWriter},
    };
    #[test]
    fn crossed_cold_to_live_matches_independent_durable_replay() {
        let dir = std::env::temp_dir().join(format!(
            "live-cut-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        ));
        let writer = TapeWriter::open_live(&dir, TapeConfig::unbounded()).unwrap();
        writer
            .append_durable(Record::Began {
                run_id: 1,
                monotonic_clock: "test".into(),
                binary_sha256: [1; 32],
            })
            .unwrap();
        intake::fixture::declare(&writer, &["kalshi"]);
        let mut hot = ExecutionJournal::live(&dir, None, None).unwrap();
        assert_eq!(hot.desk().view().cut_u64(), 2);
        let rows: Value = serde_json::from_str(include_str!("../bin/zstar/eth_leg.json")).unwrap();
        for (i, wall_ns) in [1797046100000000000, 1797046099000000000]
            .into_iter()
            .enumerate()
        {
            writer
                .ingest(
                    Stamp {
                        wall_ns,
                        monotonic_ns: 22,
                    },
                    Record::Frame {
                        origin: "kalshi".into(),
                        channel: "rest/markets".into(),
                        account: String::new(),
                        stream_id: 2,
                        kind: 200,
                        direction: Direction::In,
                        payload: rows[i]["body"].as_str().unwrap().as_bytes().to_vec(),
                    },
                    StorageClass::Rolling,
                )
                .unwrap();
        }
        let fence = writer.published_cut().unwrap();
        while hot.desk().view().cut_u64() < fence.0 {
            hot.receive(true).unwrap().unwrap();
        }
        let mut cold = ExecutionJournal::open(&dir, None, None).unwrap();
        assert_eq!(cold.catch_up().unwrap(), 4);
        assert_eq!(hot.receipt().unwrap(), cold.receipt().unwrap());
        assert_eq!(
            hot.desk().counts().by_channel,
            cold.desk().counts().by_channel
        );
        assert_eq!(hot.desk().view().payout_fixes().len(), 1);
        writer.close("complete").unwrap();
        while hot.receive(true).is_ok() {}
        assert!(hot.select().is_err());
        std::fs::remove_dir_all(dir).unwrap();
    }
}
