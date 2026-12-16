//! Cold reconstruction after custody accepted a decision but the paired
//! observation checkpoint was not installed. Use the audit reader without
//! repricing a portfolio. No publisher or reaction worker waits for this.
use super::{market, Follower, Path, Tally, TapeReader};
use crate::{
    account_equity, apply_seed_evidence, chain_of, decision_history, hex, load_cited_seed,
    numeraire, snapshot_seed_evidence, Compiler, Ledger, Meaning, PolicyCursor, Recorded,
};
use serde_json::Value;
use view::market::MarketClocks;

pub(crate) fn recover(
    tape: &Path,
    ring: &Path,
    state: &Path,
    current: &PolicyCursor,
    follower: &mut Follower,
    tally: &mut Tally,
) -> Result<Option<(market::Feed, Ledger)>, String> {
    if current.owner.run != follower.writer() {
        return Err("custody cursor and publisher belong to different runs".into());
    }
    // With no earlier run and no decision the ordinary follower starts at zero.
    if current.prior.is_none() && current.owner.epoch == 0 && tally.checkpoint.is_none() {
        return Ok(None);
    }
    let Recorded {
        recorded,
        cited,
        cited_seed,
        split,
        first_ns,
        ..
    } = decision_history(tape, Some(current))?;
    let first_ns = first_ns.ok_or("missing first receipt of the recording")?;
    if tally.checkpoint.as_ref().is_some_and(|c| {
        c.seed.source.first_ns != first_ns && c.seed.source.through_ns >= first_ns
    }) {
        return Err("checkpoint overlaps another recording".into());
    }
    let mut check = tally
        .checkpoint
        .as_ref()
        .map(|c| &c.seed)
        .filter(|seed| seed.source.first_ns == first_ns && seed.source.market.is_some());
    if recorded.is_empty() {
        if check.is_some() || current.prior.is_some() {
            return Err("no decision for the retained market prefix".into());
        }
        return Ok(None);
    }
    let mut replay = split.ok_or("recorded decision missing its independent market")?;
    let mut rebuilt = Tally::new(Meaning::subscribe(tape)?)?;
    if let Some(parent) = cited_seed {
        apply_seed_evidence(&mut rebuilt, &load_cited_seed(state, &parent)?)?;
    }
    let mut reader = TapeReader::open(tape).map_err(|e| e.to_string())?;
    let mut compiler =
        Compiler::default().with_bodies(Some(desk::tape_bodies(reader.blob_store())));
    let mut ledger = Ledger::default();
    for (key, bytes) in recorded {
        let cut = key.0;
        while reader.next_seq().0 < cut {
            replay.drain_at(reader.next_seq().0, &mut rebuilt)?;
            let env = reader
                .read_next()
                .map_err(|e| e.to_string())?
                .ok_or("recording ended before its decision")?;
            replay.take(&env, &mut rebuilt)?;
        }
        let reference = cited.get(&key).ok_or("decision without evidence")?;
        let market = reference.market.as_ref().ok_or("missing market citation")?;
        let record: Value = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
        let chain = chain_of(&record)?;
        let heads = replay.follower.heads();
        if rebuilt.cut != cut
            || reference.at != cut
            || rebuilt.heads != Some(heads)
            || heads.chain() != chain
            || record["cut"] != cut
            || !rebuilt.catalog_observed()
            || rebuilt.semantic_next != reference.semantic_next
            || reference
                .gaps
                .iter()
                .any(|&(from, to)| from > to || to > cut)
        {
            return Err(format!("unpaired recorded evidence at {cut}"));
        }
        for (name, head) in [("catalog", heads.catalog), ("custody", heads.custody)] {
            let citation = &record["evidence"][name];
            if citation["next"] != head.next || citation["chain"] != hex(&head.chain) {
                return Err(format!("wrong {name} predecessor at {cut}"));
            }
        }
        rebuilt.gaps.clone_from(&reference.gaps);
        replay.drain_at(cut, &mut rebuilt)?;
        let issued = replay.advance(market, &mut rebuilt)?;
        if hex(&rebuilt.evidence_digest()) != reference.counts {
            return Err(format!("decision counts differ at {cut}"));
        }
        if let Some(seed) = check.filter(|s| {
            s.source.cut == cut && s.source.market == rebuilt.prediction.market_cursor()
        }) {
            if snapshot_seed_evidence(&rebuilt, chain).digest != seed.digest {
                return Err(format!("different compact checkpoint at {cut}"));
            }
            check = None;
        }
        // Reproduce the opening equity observation at its original read time,
        // including accounts first seen at later decisions.
        let view = replay.folded();
        let clocks = MarketClocks::at(&view.market, cut);
        let bankroll = desk::outcome::world::BankrollIndex::default().freeze(
            view,
            &mut compiler,
            numeraire(),
            issued,
            &clocks,
        )?;
        let at = view::terms::utc_from_wall_ns(issued.wall_ns);
        ledger.note(
            &account_equity(&view.view, &bankroll),
            &at.ticks_ns().to_q(),
        );
    }
    if check.is_some() {
        return Err("compact checkpoint does not cite a recorded market read".into());
    }
    let feed = if replay.overlay.feed.source.run() == current.owner.run {
        replay.overlay.feed.rejoin(ring, tape)?
    } else {
        // No decision yet in this run. Finish the earlier ledger before
        // applying the actual writer boundary and retiring its books.
        while reader.next_seq().0 <= current.owner.epoch {
            let env = reader
                .read_next()
                .map_err(|e| e.to_string())?
                .ok_or("missing replacement publisher")?;
            replay.take(&env, &mut rebuilt)?;
        }
        if replay.began != Some((current.owner.epoch, current.owner.run)) || current.prior.is_some() {
            return Err("decision and replacement publisher disagree".into());
        }
        market::Feed::follow(ring, tape, 0)?
    };
    let replica = replay.follower.take_replica();
    follower
        .resume(replica, rebuilt.cut)
        .map_err(|e| format!("recovered decision join: {e:?}"))?;
    rebuilt.reset_market = true;
    *tally = rebuilt;
    Ok(Some((feed, ledger)))
}
