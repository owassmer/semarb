//! The exact publisher and the market sockets have independent cursors.
//! Rebuild the publication chain through the ledger cut and replay the
//! socket records through the separately cited market frontier.
use crate::{market, Followed, Follower, Intake, Replica, Tally, TapeReader};
use intake::{book_cells::Replay, bus::Publisher};
use serde_json::Value;
use std::{
    path::{Path, PathBuf},
    sync::Arc,
};
use tape::{
    record::{Envelope, Record},
    shm::cells::Cells,
};

struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        if let Err(error) = std::fs::remove_dir_all(&self.0) {
            eprintln!("decide replay scratch cleanup: {error}");
        }
    }
}

pub(crate) struct Split {
    publisher: Publisher,
    lane: Arc<intake::lane::MarketLane>,
    follower: Follower,
    reader: TapeReader,
    sockets: Replay,
    feed: market::Feed,
    _scratch: Scratch,
}

impl Split {
    pub(crate) fn open(tape: &Path, run: u64) -> Result<Self, String> {
        let path = std::env::temp_dir().join(format!(
            "decide-replay-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        ));
        std::fs::create_dir(&path).map_err(|e| e.to_string())?;
        let scratch = Scratch(path);
        let ring = scratch.0.join("publisher.ring");
        let reader = TapeReader::open(tape).map_err(|e| e.to_string())?;
        let fold = Intake::exact_with_blob_store(reader.blob_store());
        let cells =
            Arc::new(Cells::create(&ring.with_extension("cells"), run).map_err(|e| e.to_string())?);
        let sockets = Replay::new(Arc::clone(&cells), Arc::clone(fold.codecs()));
        let mut publisher = Publisher::new(fold);
        let lane = publisher.hand_market_to_lane();
        lane.publish_cells(cells);
        // The follower drains after every publication. Size for one complete step.
        let capacity = u64::try_from(tape::record::MAX_ENVELOPE_BYTES)
            .map_err(|_| "envelope size overflow")?
            * 2;
        publisher
            .ring(&ring, capacity, run, 0)
            .map_err(|e| e.to_string())?;
        let follower = Follower::attach(&ring, Replica::new(Some(reader.blob_store())))
            .map_err(|e| e.to_string())?;
        let feed = market::Feed::open(&ring, false)?;
        Ok(Self {
            publisher,
            lane,
            follower,
            reader,
            sockets,
            feed,
            _scratch: scratch,
        })
    }

    pub(crate) fn folded(&self) -> &view::Folded {
        self.follower.folded()
    }

    pub(crate) fn take(&mut self, env: &Envelope, tally: &mut Tally) -> Result<[u8; 32], String> {
        if let Some(step) = self.publisher.take(env).map_err(|e| e.to_string())? {
            self.lane.apply(&step.step.transition);
            let Followed::Step(applied) = self.follower.poll().map_err(|e| format!("{e:?}"))?
            else {
                return Err(format!("missing exact publication at {}", env.seq.0));
            };
            if tally.s1_deferred_mode {
                tally.step_published(&applied, self.folded())?;
            } else {
                tally.step(&applied.receipt, self.folded(), &applied.outcome)?;
            }
        }
        Ok(self.publisher.chain())
    }

    pub(crate) fn advance(&mut self, cited: &Value, tally: &mut Tally) -> Result<(), String> {
        let run = self.feed.source.run();
        let begin = self.feed.source.position();
        if cited["run"] != run || cited["begin"] != begin {
            return Err(format!("market cursor mismatch at {begin}"));
        }
        if let Some(last) = cited["last_receipt"].as_u64() {
            let end = last.checked_add(1).ok_or("market receipt overflow")?;
            if self.reader.next_seq().0 > end {
                return Err("market evidence went backwards".into());
            }
            while self.reader.next_seq().0 < end {
                let env = self
                    .reader
                    .read_next()
                    .map_err(|e| e.to_string())?
                    .ok_or("market evidence past the tape")?;
                if let Record::Began { run_id, .. } = &env.record {
                    if *run_id != run {
                        return Err("market run differs from recording".into());
                    }
                }
                self.sockets.take(&env)?;
            }
        }
        self.feed.drain(&mut self.follower, tally)?;
        let end = self.feed.source.position();
        if cited["end"] != end || cited["observations"] != crate::hex(&tally.obs.digest()) {
            return Err(format!(
                "market publications differ at {end}, cited {}",
                cited["end"]
            ));
        }
        Ok(())
    }
}
