//! The exact publisher and the market sockets have independent cursors.
//! Rebuild the publication chain through the ledger cut and replay the
//! socket records through the separately cited market frontier.
use crate::{market, Followed, Follower, Replica, Tally, TapeReader};
use intake::{book_cells::Replay, bus::join::Publishers};
use serde::Deserialize;
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    path::{Path, PathBuf},
    sync::Arc,
};
use tape::{
    record::{Envelope, Record},
    shm::{
        cells::Cells,
        changes::{Change, ChangesReader, ChangesWriter, Images, Made, Taken},
    },
};

#[path = "replay/witness.rs"]
mod witness;
#[path = "replay/marks.rs"]
mod marks;

/// Nonempty decisions advance issuance without superseding the serving
/// portfolio. Link each activation to its exact surviving stage, then
/// verify complete alternative membership against the cold reconstruction.
#[derive(Default)]
pub(crate) struct Activations {
    staged: BTreeMap<u64, (String, intake::execution::PolicyBinding)>,
    last_intent: Option<u64>,
    last_intent_by_origin: BTreeMap<String, u64>,
    accepted: BTreeMap<u64, intake::execution::GrantReady>,
}

impl Activations {
    /// Direct cancellations, including guard cancels, do not consume
    /// funding. A cancellation exercising a policy does consume its slot.
    pub(crate) fn intent(&mut self, origin: &str, seq: u64, payload: &[u8]) -> Result<(), String> {
        #[derive(Deserialize)]
        struct Intent {
            decision: Option<serde::de::IgnoredAny>,
            guard_cancel: Option<bool>,
            cancel_client_order_id: Option<String>,
            cancel_order_ids: Option<Vec<String>>,
        }
        let intent: Intent = serde_json::from_slice(payload)
            .map_err(|err| format!("invalid intent at {seq}: {err}"))?;
        if intent.decision.is_some() || !(intent.guard_cancel == Some(true)
            || intent.cancel_client_order_id.is_some()
            || intent.cancel_order_ids.is_some_and(|ids| !ids.is_empty()))
        {
            self.last_intent = Some(match self.last_intent {
                Some(prev) => prev.max(seq),
                None => seq,
            });
            if !origin.is_empty() {
                let entry = self
                    .last_intent_by_origin
                    .entry(origin.to_owned())
                    .or_insert(seq);
                if seq > *entry {
                    *entry = seq;
                }
            }
        }
        Ok(())
    }

    pub(crate) fn clear(&mut self) {
        self.staged.clear();
    }

    pub(crate) fn clear_scope(&mut self, scope: &str) {
        if scope.is_empty() {
            self.staged.clear();
        } else {
            self.staged.retain(|_, (s, _)| s != scope);
        }
    }

    pub(crate) fn stage(
        &mut self,
        cursor: &intake::execution::PolicyCursor,
        seq: u64,
        digest: [u8; 32],
    ) -> Result<(), String> {
        let binding = intake::execution::PolicyBinding::successor_for_scope(
            &cursor.owner,
            &cursor.scope,
            cursor.policy(),
            digest,
        )?;
        self.clear_scope(&cursor.scope);
        self.staged.insert(seq, (cursor.scope.clone(), binding));
        Ok(())
    }

    pub(crate) fn accept(&mut self, record: &Record, seq: u64) -> Result<(), String> {
        if self.staged.is_empty() {
            return Err("activation without a staged decision".into());
        }
        let first_owner = self
            .staged
            .values()
            .next()
            .map(|(_, b)| (b.owner.epoch, b.owner.run));
        let grant = intake::execution::GrantReady::decode_activation(record, seq, first_owner)?;
        let Some((_, (scope, binding))) = self.staged.remove_entry(&grant.seq) else {
            return Err("activation does not match the staged decision".into());
        };
        if grant.binding != binding {
            return Err("activation does not match the staged decision".into());
        }
        let fenced = if scope.is_empty() {
            self.last_intent.is_some_and(|intent| intent >= grant.through)
        } else {
            scope.split('+').any(|origin| {
                self.last_intent_by_origin
                    .get(origin)
                    .is_some_and(|&intent| intent >= grant.through)
            })
        };
        if fenced {
            return Err("activation proof predates a reservation".into());
        }
        self.accepted.insert(grant.seq, grant);
        Ok(())
    }

    pub(crate) fn verify(
        &self,
        cut: u64,
        decision: u64,
        orders: &[view::OrderRequest],
    ) -> Result<(), String> {
        if let Some(grant) = self.accepted.get(&decision) {
            super::custody::membership(cut, decision, orders, grant)?;
        }
        Ok(())
    }
}

struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        if let Err(error) = std::fs::remove_dir_all(&self.0) {
            eprintln!("decide replay scratch cleanup: {error}");
        }
    }
}

// Hold decoded bytes rather than sequence-bound image headers until
// independently recorded concurrent series writes have been reconciled.
#[derive(Default)]
struct Payloads {
    books: Vec<tape::shm::cells::CellRead>,
    values: Vec<Vec<u8>>,
}

type Publication = (Made, Vec<Change>, Payloads);

impl Payloads {
    fn publish(self, writer: &ChangesWriter, made: Made, changes: &[Change]) -> Result<(), String> {
        let mut images = Images::default();
        let mut books = self.books.iter();
        let mut values = self.values.iter();
        for (i, change) in changes.iter().enumerate() {
            if let Change::Book { slot, cell_seq, .. } = change {
                images.push(i, *slot, *cell_seq, &books.next().ok_or("missing replay depth")?.as_book());
            } else if change.has_value() {
                images.push_value(i, change, values.next().ok_or("missing replay value")?);
            }
        }
        writer.publish_images(made, changes, &mut images).map_err(|e| e.to_string())
    }
}

struct Overlay {
    decoded: ChangesReader,
    ordered: ChangesWriter,
    sockets: Replay,
    marks: marks::Marks,
    feed: market::Feed,
    slots: market::ReplaySlots,
    _scratch: Scratch,
}

impl Overlay {
    fn open(publisher: &Publishers, run: u64, entries: usize) -> Result<Self, String> {
        let path = std::env::temp_dir().join(format!(
            "decide-replay-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        ));
        std::fs::create_dir(&path).map_err(|e| e.to_string())?;
        let scratch = Scratch(path);
        let ring = scratch.0.join("publisher.ring");
        let cells =
            Arc::new(Cells::create(&ring.with_extension("cells"), run).map_err(|e| e.to_string())?);
        // Snapshot the exclusive predecessor before any slot allocation.
        // Even an explicitly open venue at epoch zero owns a cell revision.
        // A seed is state, never a change attributed to this writer.
        cells.seed_ended(publisher.catalog.view().ended_listings())
            .map_err(|e| format!("seed ended market listings: {e}"))?;
        for (origin, state) in publisher.custody.view().origin_states() {
            cells.origin(&origin, state.epoch, state.in_maintenance)
                .map_err(|e| format!("seed market origin {origin}: {e}"))?;
        }
        // The socket decoder owns the first mapping. The overlay reads
        // a second feed backed by exactly the same cell files. Only runs
        // regenerated by the decoder can be published into this feed.
        let changes = ring.with_extension("changes");
        let decoded = ChangesReader::open_oldest(&changes).map_err(|e| e.to_string())?;
        std::fs::rename(&changes, ring.with_extension("decoded")).map_err(|e| e.to_string())?;
        let ordered = ChangesWriter::create(&changes, entries, run).map_err(|e| e.to_string())?;
        let sockets = Replay::new(Arc::clone(&cells), Arc::clone(publisher.catalog.codecs()));
        let marks = marks::Marks::new(publisher, cells);
        let mut feed = market::Feed::open(&ring)?;
        feed.source.seed_replay(publisher.custody.view()).map_err(|e| e.to_string())?;
        Ok(Self {
            decoded, ordered, sockets, marks, feed, slots: market::ReplaySlots::default(), _scratch: scratch,
        })
    }
}

pub(crate) struct Split {
    schedule: VecDeque<VecDeque<market::Drain>>,
    // Cell writes, publication delivery and stable reads have distinct
    // orders. Keep the original images until their readers consume them.
    witness: witness::Witnesses,
    overlay: Overlay,
    entries: usize,
    began: Option<(u64, u64)>,
    scratch: Vec<Taken>,
    pending: BTreeMap<(u64, u64), VecDeque<Publication>>,
    remaining: BTreeMap<(u64, u64), usize>,
    publisher: Publishers,
    lane: Arc<intake::lane::MarketLane>,
    follower: Follower,
    /// Empirical `view::Market` saved temporarily while a decision's `live_cells` overlay is
    /// installed in `follower.market_mut()` for `decide_at` + `conditional::replay`.
    saved_emp_market: Option<view::Market>,
    reader: TapeReader,
    _scratch: Scratch,
}

impl Split {
    pub(crate) fn open<'a>(
        tape: &Path,
        run: u64,
        reads: impl Iterator<Item = (u64, &'a Value)>,
    ) -> Result<Self, String> {
        let mut witness = witness::Witnesses::new(tape);
        let mut schedule = VecDeque::new();
        let mut remaining = BTreeMap::new();
        let mut largest = 1u64;
        let mut cursor = 0u64;
        let mut previous = 0u64;
        let mut scheduled_run = run;
        for (cut, cited) in reads {
            let read: market::Read = market::Read::deserialize(cited)
                .map_err(|e| format!("market schedule at {cut}: {e}"))?;
            let id = cited["run"].as_u64().ok_or("missing market run")?;
            if id != scheduled_run {
                cursor = 0;
                scheduled_run = id;
            }
            if cited["begin"] != cursor {
                return Err(format!("market cursor mismatch at {cursor}"));
            }
            for drain in &read.schedule {
                witness.plan(drain);
                if drain.cut < previous || drain.cut > cut {
                    return Err(format!("market drain outside custody interval at {cut}"));
                }
                let begin = cursor;
                for market::Run(receipt, stream, count) in &drain.runs {
                    *remaining.entry((*receipt, *stream)).or_insert(0) += 1;
                    if *count == 0 {
                        return Err("empty scheduled publication".into());
                    }
                    cursor = cursor.checked_add(*count).ok_or("market cursor overflow")?;
                }
                if cursor != drain.end {
                    return Err(format!("uncited market changes at {cursor}"));
                }
                if drain.change_digest.is_some() == drain.runs.is_empty() {
                    return Err(format!("market changes and digest disagree at {cursor}"));
                }
                largest = largest.max(cursor - begin).max(drain.depth_pages);
                previous = drain.cut;

            }
            if cited["end"] != cursor {
                return Err(format!("incomplete market schedule at {cursor}"));
            }
            if let Some(live) = &read.live_cells {
                witness.plan_live(live);
            }
            schedule.push_back(read.schedule.into_iter().map(Arc::unwrap_or_clone).collect());
            previous = cut;
        }
        let entries = usize::try_from(largest)
            .map_err(|_| "market batch too large")?
            .checked_next_power_of_two()
            .ok_or("market batch overflow")?;
        let path = std::env::temp_dir().join(format!(
            "decide-replay-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        ));
        std::fs::create_dir(&path).map_err(|e| e.to_string())?;
        let scratch = Scratch(path);
        let ring = scratch.0.join("publisher.ring");
        let reader = TapeReader::open(tape).map_err(|e| e.to_string())?;
        let mut publisher = Publishers::new(reader.blob_store());
        let lane = publisher.catalog.hand_market_to_lane();
        let overlay = Overlay::open(&publisher, run, entries)?;
        // The follower drains after every publication. Size for one complete step.
        let capacity = u64::try_from(tape::record::MAX_ENVELOPE_BYTES)
            .map_err(|_| "envelope size overflow")?
            * 2;
        publisher
            .ring(&ring, capacity, run, 0)
            .map_err(|e| e.to_string())?;
        let follower = Follower::attach(&ring, Replica::new(reader.blob_store()))
            .map_err(|e| e.to_string())?;
        Ok(Self {
            schedule,
            witness,
            overlay,
            entries,
            began: None,
            scratch: Vec::new(),
            pending: BTreeMap::new(),
            remaining,
            publisher,
            lane,
            follower,
            saved_emp_market: None,
            reader,
            _scratch: scratch,
        })
    }

    pub(crate) fn restore_emp_market(&mut self) {
        if let Some(emp) = self.saved_emp_market.take() {
            *self.follower.market_mut() = emp;
        }
    }

    pub(crate) fn folded(&self) -> &view::Folded {
        self.follower.folded()
    }

    pub(crate) fn catalog_view(&self) -> &view::View {
        self.publisher.catalog.view()
    }

    pub(crate) fn take(&mut self, env: &Envelope, tally: &mut Tally) -> Result<[u8; 32], String> {
        self.restore_emp_market();
        if let Record::Began { run_id, .. } = &env.record {
            if self.began.is_some_and(|(_, run)| run == *run_id) {
                return Err("duplicate market publisher run".into());
            }
            if self.began.is_some() || self.overlay.feed.source.run() != *run_id {
                // Keep the exact ledger, chain and follower. Only market
                // publications and their decoder belong to the old writer.
                // A scratch decoder may have traversed several writers
                // before the first cited market. Only a market actually
                // read by prediction has continuous evidence to retire.
                if let Some(previous) = tally.prediction.market_cursor() {
                    tally.prediction.replace_market(Some(previous), *run_id)?;
                }
                self.publisher.catalog.take_market_back();
                self.lane = self.publisher.catalog.hand_market_to_lane();
                self.overlay = Overlay::open(&self.publisher, *run_id, self.entries)?;
                let _ = self.follower.market_mut().retire_all();
                tally.reset_market = true;
                self.witness.reset()?;
                self.pending.clear();
                while self.reader.next_seq() < env.seq {
                    self.reader.read_next().map_err(|e| e.to_string())?
                        .ok_or("missing market run boundary")?;
                }
                if self.reader.next_seq() != env.seq {
                    return Err("market read crossed a publisher boundary".into());
                }
            }
            self.began = Some((env.seq.0, *run_id));
        }
        if let Some(step) = self.publisher.take(env).map_err(|e| e.to_string())? {
            self.lane.apply(&step.step().map_err(|e| e.to_string())?.transition);
            self.stage()?;
            let Followed::Step(applied) = self.follower.poll().map_err(|e| format!("{e:?}"))?
            else {
                return Err(format!("missing exact publication at {}", env.seq.0));
            };
            tally.step_published(&applied, self.folded(), self.follower.heads())?;
            // Match catalog::follow_slice, even for an empty transition
            // that advances the catalog clock past a term boundary.
            if let Some(row) = step.catalog.as_ref() {
                tally.meaning.apply_transition(
                    self.publisher.catalog.view(),
                    row.step.transition.events(),
                    None,
                )?;
            }
        }
        Ok(self.publisher.chain())
    }

    fn stage(&mut self) -> Result<(), String> {
        while self.overlay.decoded.position() < self.overlay.decoded.reserved() {
            if !self.overlay
                .decoded
                .next(&mut self.scratch)
                .map_err(|gap| format!("decoder lost {gap:?}"))?
            {
                return Err("incomplete replay publication".into());
            }
            let made = self
                .scratch
                .first()
                .ok_or("empty decoder publication")?
                .made;
            // Decode every frame and keep its cell effects. Only a cited
            // publication can be drained by the independent strategic read.
            // An uncited frame may still establish a later read's depth.
            let key = (made.receipt, made.stream_id);
            let cited = self.remaining.contains_key(&key);
            // A later socket write can precede the strategic drain. Keep the
            // decoder's own ladder for each occurrence through reordering.
            let mut images = Payloads::default();
            let mut depth = tape::shm::cells::CellRead::default();
            let mut exact = Vec::new();
            for entry in &self.scratch {
                if let Change::Book { slot, .. } = entry.change {
                    self.overlay.decoded.book_image(entry, &mut depth).map_err(|e| e.to_string())?;
                    self.witness.pin(self.overlay.feed.source.cells(), slot, &depth)?;
                    images.books.push(std::mem::take(&mut depth));
                } else {
                    if let Change::Series { slot, cell_seq, value } = entry.change {
                        self.witness.pin_series(slot, cell_seq, value, entry.made);
                    }
                    if entry.change.has_value() {
                        self.overlay.decoded.value_image(entry, &mut exact).map_err(|e| e.to_string())?;
                        images.values.push(std::mem::take(&mut exact));
                    }
                }
            }
            if !cited {
                continue;
            }
            let left = self.remaining.get_mut(&key).ok_or("missing planned publication")?;
            *left -= 1;
            if *left == 0 {
                self.remaining.remove(&key);
            }
            let changes = self.scratch.iter().map(|entry| entry.change).collect();
            self.pending
                .entry(key)
                .or_default()
                .push_back((made, changes, images));
        }
        Ok(())
    }

    fn decode(&mut self) -> Result<(), String> {
        let env = self
            .reader
            .read_next()
            .map_err(|e| e.to_string())?
            .ok_or("market publication missing from tape")?;
        if let Record::Began { run_id, .. } = &env.record {
            if *run_id != self.overlay.feed.source.run() {
                return Err("market run differs from recording".into());
            }
        }
        self.overlay.marks.decode(&env, self.remaining.contains_key(&(env.seq.0, 0)))?;
        self.stage()?;
        // Socket receipts update cells before the run is published.
        // One large frame can write several shared series before a
        // smaller frame from a later receipt publishes first. Preserve
        // receipt order here and publication order at the ordered ring.
        self.overlay.sockets.take(&env)?;
        self.stage()
    }

    fn release(&mut self, receipt: u64, stream: u64) -> Result<(), String> {
        if self.began.is_some_and(|(epoch, _)| receipt < epoch) {
            return Err("market receipt predates its writer".into());
        }
        while self.reader.next_seq().0 <= receipt {
            self.decode()?;
        }
        if stream == 0 {
            self.overlay.marks.release(receipt)?;
            self.stage()?;
        }
        Ok(())
    }

    fn regenerate(&mut self, run: market::Run) -> Result<Publication, String> {
        let market::Run(receipt, stream, count) = run;
        let key = (receipt, stream);
        self.release(receipt, stream)?;
        // Closing a socket can issue another publication stamped with its
        // previous receipt. Consume the matching runs in decoder order.
        while !self.pending.contains_key(&key) {
            if stream == 0 {
                return Err(format!("missing authority mark at receipt {receipt}, expected width {count}"));
            }
            self.decode().map_err(|why| {
                format!("{why} looking for receipt {receipt} stream {stream} width {count} at tape prefix {}",
                        self.reader.next_seq().0)
            })?;
        }
        let runs = self.pending.get_mut(&key).ok_or("missing market run")?;
        let (made, changes, images) = runs.pop_front().ok_or("consumed market run")?;
        if runs.is_empty() {
            self.pending.remove(&key);
        }
        if u64::try_from(changes.len()) != Ok(count) {
            return Err(format!(
                "market width differs at receipt {receipt} stream {stream}"
            ));
        }
        Ok((made, changes, images))
    }

    #[cfg(test)]
    fn deliver(&mut self, run: market::Run) -> Result<(), String> {
        let (made, changes, images) = self.regenerate(run)?;
        images.publish(&self.overlay.ordered, made, &changes)
    }

    pub(crate) fn drain_at(&mut self, cut: u64, tally: &mut Tally) -> Result<(), String> {
        self.restore_emp_market();
        // Each recorded read owns its drains, even when a later read
        // advances the market at exactly the same custody prefix.
        while self.schedule.front().and_then(|read| read.front()).is_some_and(|drain| drain.cut <= cut) {
            let drain = self.schedule.front_mut().and_then(VecDeque::pop_front)
                .ok_or("missing market drain")?;
            if drain.cut != cut {
                return Err(format!("missed market drain at {}", drain.cut));
            }
            self.replay_drain(&drain).map_err(|why| format!("market drain {}: {why}", drain.end))?;
            self.overlay.feed.drain(&mut self.follower, tally)?;
            self.overlay.feed.verify_overlay(&drain)?;
            if self.overlay.feed.source.position() != drain.end {
                return Err(format!("market drain diverged at {cut}"));
            }
        }
        Ok(())
    }

    pub(crate) fn advance(&mut self, cited: &Value, tally: &mut Tally) -> Result<view::Stamp, String> {
        self.restore_emp_market();
        let read = market::Read::deserialize(cited).map_err(|e| format!("market read: {e}"))?;
        let issued = read.at(self.folded().last_stamp().ok_or("market read without a custody clock")?)?;
        if self.schedule.pop_front().is_none_or(|drains| !drains.is_empty()) {
            return Err("incomplete decision publication".into());
        }
        let Some(live) = read.live_cells.clone() else {
            self.overlay
                .feed
                .verify_with_live(tally, &read, &mut self.overlay.slots, None)?;
            return Ok(issued);
        };
        if live.entries.is_empty() {
            return Err("empty live_cells overlay".into());
        }
        let mut last_slot: Option<u32> = None;
        let mut to_release = BTreeSet::new();
        for entry in &live.entries {
            if last_slot.is_some_and(|prior| prior >= entry.slot) {
                return Err("unordered or repeated live_cells slot".into());
            }
            if entry.ended && !entry.masked {
                return Err("ended live_cells entry must be masked".into());
            }
            last_slot = Some(entry.slot);
            to_release.insert((entry.receipt, entry.stream_id));
        }
        for (receipt, stream) in to_release {
            self.release(receipt, stream)?;
        }
        let mut live_market = self.follower.folded().market.clone();
        let mut witnesses = Vec::with_capacity(live.entries.len());
        for entry in &live.entries {
            let identity = crate::parse_digest(&entry.identity)?;
            let (local_slot, is_series) = self
                .overlay
                .feed
                .source
                .slot_for_identity(&identity)
                .ok_or_else(|| format!("unknown live_cells identity at slot {}", entry.slot))?;
            if is_series != entry.is_series {
                return Err(format!("live_cells kind mismatch at slot {}", entry.slot));
            }
            self.overlay.slots.align_slot(local_slot, entry.slot)?;
            let mut witness = if is_series {
                let value = self
                    .witness
                    .take_live_series((entry.receipt, entry.stream_id), local_slot)?;
                self.overlay
                    .feed
                    .source
                    .apply_live_series_replay(&mut live_market, local_slot, &value)
                    .map_err(|e| e.to_string())?
            } else {
                let mut image = self
                    .witness
                    .take_live_book((entry.receipt, entry.stream_id), local_slot)?;
                if entry.masked {
                    image.flags |= tape::shm::cells::NO_BOOK;
                    image.bids.clear();
                    image.asks.clear();
                }
                self.overlay
                    .feed
                    .source
                    .apply_live_book_replay(&mut live_market, local_slot, &image, entry.ended)
                    .map_err(|e| e.to_string())?
            };
            witness.slot = entry.slot;
            witnesses.push(witness);
        }
        market::verify_live_cells(&witnesses, &live)?;
        self.overlay
            .feed
            .verify_with_live(tally, &read, &mut self.overlay.slots, Some(live))?;
        let emp = std::mem::replace(self.follower.market_mut(), live_market);
        self.saved_emp_market = Some(emp);
        Ok(issued)
    }
}

#[cfg(test)]
#[test]
fn a_new_writer_retires_the_old_book_and_restarts_the_market_cursor() {
    use tape::{record::Direction, store::{TapeConfig, TapeWriter}};
    let path = Scratch(std::env::temp_dir().join(format!(
        "decide-writers-{}-{}", std::process::id(), tape::clock::now().monotonic_ns,
    )));
    let writer = TapeWriter::open(&path.0, TapeConfig::unbounded()).unwrap();
    let mut rows = Vec::new();
    for run_id in [1, 2] {
        rows.push(writer.append(Record::Began {
            run_id, monotonic_clock: "test".into(), binary_sha256: [0; 32],
        }).unwrap());
        let sources = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
        for frame in intake::provenance::load_source_bundle(&sources).unwrap().frames {
            rows.push(writer.append(Record::Frame {
                origin: frame.origin, channel: frame.channel, stream_id: 0,
                account: String::new(), direction: Direction::In, kind: 200, payload: frame.payload,
            }).unwrap());
        }
        rows.push(writer.append(Record::Frame {
            origin: "coinbase".into(), channel: "ws/advanced".into(),
            stream_id: 81, account: String::new(), direction: Direction::In, kind: 1,
            payload: include_bytes!("../../../../../../rows/evidence/fixtures/coinbase/ws_l2_snapshot_spot.json").to_vec(),
        }).unwrap());
    }
    writer.flush().unwrap();
    let mut tally = Tally::reconstruct(desk::tape_bodies(writer.blob_store())).unwrap();
    // With no prior decision, the first citation names the second writer.
    // Its socket cannot supply a drain during the first ledger prefix.
    {
        let mut early = Split::open(&path.0, 2, std::iter::empty()).unwrap();
        let mut previous = Tally::reconstruct(desk::tape_bodies(writer.blob_store())).unwrap();
        for env in &rows[..rows.len() / 2] {
            early.take(env, &mut previous).unwrap();
        }
        assert_eq!(
            early.release(rows.last().unwrap().seq.0, 81).unwrap_err(),
            "market run differs from recording"
        );
    }
    let mut split = Split::open(&path.0, 1, std::iter::empty()).unwrap();
    for (run_id, pair) in [1, 2].into_iter().zip(rows.chunks_exact(rows.len() / 2)) {
        let began = &pair[0];
        let frame = pair.last().unwrap();
        let mut owner = intake::execution::PolicyOwner {
            tape: [0; 32], epoch: began.seq.0, run: run_id,
        };
        assert!(!tally.market_owner_ready(&owner).unwrap());
        split.take(began, &mut tally).unwrap();
        assert!(tally.market_owner_ready(&owner).unwrap());
        assert_eq!(tally.prediction.market_cursor(), (run_id == 2).then_some((run_id, 0)));
        owner.run ^= 1;
        assert!(tally.market_owner_ready(&owner).is_err());
        assert!(split.folded().market.cells().iter().all(|cell| cell.book.is_none()));
        assert_eq!(split.overlay.feed.source.position(), 0);
        for env in &pair[1..] {
            split.take(env, &mut tally).unwrap();
        }
        split.remaining.insert((frame.seq.0, 81), 1);
        split.deliver(market::Run(frame.seq.0, 81, 1)).unwrap();
        split.overlay.feed.drain(&mut split.follower, &mut tally).unwrap();
        assert!(split.folded().market.cells().iter().any(|cell| cell.book.is_some()));
        assert_eq!(tally.prediction.market_cursor(), Some((run_id, 1)));
        assert!(split.take(began, &mut tally).is_err());
    }
}

#[cfg(test)]
#[path = "replay/restart.rs"]
mod restart;
