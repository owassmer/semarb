//! The ops store: a tape's published steps, kept beside it, so that a restart applies them
//! instead of decoding the tape again, and every reader of history reads them at disk speed.
//!
//! A publisher's step for each receipt goes into two streams. The ledger stream holds the step
//! with its transition's ledger ops (every op not [`Op::is_market`]), where each of them stood
//! among the receipt's ops, the publisher's chain through the receipt, and the fold's count after
//! it. The market stream, written where a reader wants market history, holds each receipt's
//! market ops with their places. Applied together, in place order, they are the receipt's whole
//! transition; the ledger stream alone is its ledger.
//!
//! Each stream is chained on its own: every record carries SHA-256 over the chain before it and
//! its own bytes, so a reader checks every link and stops at a torn tail. The publisher's chain
//! names the input a record stands for; the store's chain is what a reader can recompute, since a
//! stream holds only part of each step.
//!
//! A checkpoint is the publisher's snapshot at a receipt ([`Publisher::snapshot`], or as a
//! follower writes it, [`crate::bus::snapshot_of`]) with both streams' chains at that receipt.
//!
//! The store of a tape is `<tape>/ops/<build>/`, `<build>` the hex SHA-256 of the binary that
//! wrote it, as `Began` records it: the bytes are one build's form ([`view::encoding`]), so a
//! reader refuses another build's store.
//!
//! Restart ([`restore`]): the newest checkpoint, then the stored records after it, then the tape
//! from where the store leaves off. The store reproduces the view, the count and the publisher's
//! chain; it does not reproduce the state a run keeps for its own connections (the session
//! decoder, the run, the closed streams, the history compiler's walks), which every run's start
//! resets. So the stored records are applied up to the end of the store when the tape goes on
//! with a new run, as it does after every stop; when the tape goes on inside the run the store
//! ends in (a crash between recording and storing), they are applied only up to that run's
//! start, or not at all if a checkpoint was taken within the run, and the run is decoded.
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use tape::blob::BlobStore;
use tape::record::MAX_ENVELOPE_BYTES;
use tape::segment::{sync_parent_dir, SegmentReader, SegmentWriter};
use tape::sha256::Sha256;
use tape::store::{DEFAULT_ROLLING_SEGMENT_BYTES, DEFAULT_SEGMENT_BYTES};
use view::encoding::{decode_all, Encoded, Input, Malformed};
use view::Op;

use crate::bus::{Publisher, Published, Receipt, Replica, Step};
use crate::fold::{ChannelStats, Count};

/// The directory of a tape's stores, one per build.
pub const DIR: &str = "ops";

/// A record is written in chunks, each its own frame: as large as a segment's frame may be
/// ([`MAX_ENVELOPE_BYTES`]), less the byte that says whether another chunk follows.
const CHUNK_BYTES: usize = MAX_ENVELOPE_BYTES - 1;

/// The fold's count after a receipt: its totals, and the tally of the receipt's own channel,
/// the one entry of [`Count::channels`] a receipt changes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counted {
    pub records: u64,
    pub began: u64,
    pub stopped: u64,
    pub order_intents: u64,
    pub order_outcomes: u64,
    pub forecasts: u64,
    pub words: u64,
    pub economic_decisions: u64,
    pub channel: Option<((String, String), ChannelStats)>,
}
view::encoded_record!(Counted { records, began, stopped, order_intents, order_outcomes, forecasts, words, economic_decisions, channel });

impl Counted {
    fn of(count: &Count, receipt: &Receipt) -> Counted {
        let Count {
            records,
            began,
            stopped,
            order_intents,
            order_outcomes,
            forecasts,
            words,
            economic_decisions,
            channels,
        } = count;
        let channel = match receipt {
            Receipt::Frame { origin, channel, .. } => {
                let key = (origin.clone(), channel.clone());
                channels.get(&key).map(|stats| (key, stats.clone()))
            }
            Receipt::Began { .. }
            | Receipt::OrderIntent
            | Receipt::OrderOutcome
            | Receipt::Forecast
            | Receipt::EconomicDecision
            | Receipt::Word
            | Receipt::Stopped { .. } => None,
        };
        Counted {
            records: *records,
            began: *began,
            stopped: *stopped,
            order_intents: *order_intents,
            order_outcomes: *order_outcomes,
            forecasts: *forecasts,
            words: *words,
            economic_decisions: *economic_decisions,
            channel,
        }
    }

    /// Set `count` to what this states: its totals, and its channel's tally.
    fn restore(&self, count: &mut Count) {
        let Counted {
            records,
            began,
            stopped,
            order_intents,
            order_outcomes,
            forecasts,
            words,
            economic_decisions,
            channel,
        } = self;
        count.records = *records;
        count.began = *began;
        count.stopped = *stopped;
        count.order_intents = *order_intents;
        count.order_outcomes = *order_outcomes;
        count.forecasts = *forecasts;
        count.words = *words;
        count.economic_decisions = *economic_decisions;
        if let Some((key, stats)) = channel {
            count.channels.insert(key.clone(), stats.clone());
        }
    }
}

/// One receipt in the ledger stream.
#[derive(Clone)]
pub struct Entry {
    /// The step as the publisher published it, its transition holding the ledger ops only.
    pub step: Step,
    /// Where each of those ops stood among the receipt's ops, in the same order.
    pub places: Vec<u32>,
    /// The publisher's chain through this receipt ([`Published::chain`]).
    pub chain: [u8; 32],
    /// The fold's count after this receipt.
    pub count: Counted,
}
view::encoded_record!(Entry { step, places, chain, count });

/// One receipt in the market stream: its market ops, each with its place among the receipt's ops.
#[derive(Clone)]
pub struct MarketEntry {
    pub cut: u64,
    pub ops: Vec<(u32, Op)>,
}
view::encoded_record!(MarketEntry { cut, ops });

/// What a checkpoint states besides the snapshot: the receipt it is at, the publisher's chain
/// through it, and each stream's chain through it.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Mark {
    cut: u64,
    chain: [u8; 32],
    ledger: [u8; 32],
    market: Option<[u8; 32]>,
}
view::encoded_record!(Mark { cut, chain, ledger, market });

fn link(before: &[u8; 32], bytes: &[u8]) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update(before);
    hasher.update(bytes);
    hasher.finalize()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The store of `tape_dir` written by the build `build`.
pub fn store_dir(tape_dir: &Path, build: &[u8; 32]) -> PathBuf {
    tape_dir.join(DIR).join(hex(build))
}

fn invalid(why: String) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, why)
}

/// One chained stream of records in segments `<name>_<first cut>.zst`, rolled as the tape's own
/// are: the ledger stream at the tape's segment size, the market stream at its rolling one.
struct Stream {
    dir: PathBuf,
    name: &'static str,
    roll_bytes: u64,
    writer: Option<SegmentWriter>,
    chain: [u8; 32],
}

impl Stream {
    fn segments(dir: &Path, name: &str) -> io::Result<Vec<(u64, PathBuf)>> {
        let mut found = Vec::new();
        if !dir.is_dir() {
            return Ok(found);
        }
        for entry in fs::read_dir(dir)? {
            let path = entry?.path();
            let Some(file) = path.file_name().and_then(|f| f.to_str()) else { continue };
            let Some((stem, "zst")) = file.rsplit_once('.') else { continue };
            let Some((kind, first)) = stem.split_once('_') else { continue };
            if kind != name {
                continue;
            }
            let first: u64 = first.parse().map_err(|_| invalid(format!("{} is not a segment name", path.display())))?;
            found.push((first, path));
        }
        found.sort();
        Ok(found)
    }

    fn append(&mut self, cut: u64, body: &[u8]) -> io::Result<()> {
        let rolled = self.writer.as_ref().is_some_and(|w| w.uncompressed_bytes() >= self.roll_bytes);
        if rolled {
            if let Some(writer) = self.writer.take() {
                writer.finish()?;
            }
        }
        if self.writer.is_none() {
            let path = self.dir.join(format!("{}_{cut:020}.zst", self.name));
            self.writer = Some(SegmentWriter::create(&path)?);
            sync_parent_dir(&path)?;
        }
        let chain = link(&self.chain, body);
        let mut record = Vec::with_capacity(body.len() + 32);
        record.extend_from_slice(body);
        record.extend_from_slice(&chain);
        let writer = self.writer.as_mut().ok_or_else(|| invalid("no open segment".into()))?;
        let mut chunks = record.chunks(CHUNK_BYTES).peekable();
        while let Some(chunk) = chunks.next() {
            let mut framed = Vec::with_capacity(chunk.len() + 1);
            framed.push(u8::from(chunks.peek().is_some()));
            framed.extend_from_slice(chunk);
            writer.append_raw(&framed)?;
        }
        self.chain = chain;
        Ok(())
    }

    fn flush(&mut self) -> io::Result<()> {
        match &mut self.writer {
            Some(writer) => writer.flush(),
            None => Ok(()),
        }
    }
}

/// Read a stream's records in order, each checked against its link: the record's bytes (without
/// its chain) and the chain through it. Stops at the first record that is not whole, at the end
/// of its segment's readable bytes, or whose link does not hold; says which.
struct Records {
    segments: std::vec::IntoIter<(u64, PathBuf)>,
    reader: Option<SegmentReader>,
    chain: [u8; 32],
    ended: Option<String>,
}

impl Records {
    fn open(dir: &Path, name: &str) -> io::Result<Records> {
        Ok(Records {
            segments: Stream::segments(dir, name)?.into_iter(),
            reader: None,
            chain: [0; 32],
            ended: None,
        })
    }

    fn next_record(&mut self) -> io::Result<Option<(Vec<u8>, [u8; 32])>> {
        loop {
            if self.reader.is_none() {
                let Some((_, path)) = self.segments.next() else { return Ok(None) };
                self.reader = Some(SegmentReader::open(&path)?);
            }
            let reader = self.reader.as_mut().ok_or_else(|| invalid("no segment".into()))?;
            let mut record = Vec::new();
            loop {
                let Some(framed) = reader.next_raw_body()? else {
                    // A segment ends where its readable bytes do; a record cut off there (or
                    // bytes left that are not a whole frame) is a torn tail, after which this
                    // stream says nothing.
                    if !record.is_empty() || reader.has_incomplete_tail() {
                        self.ended = Some("a torn tail".into());
                        return Ok(None);
                    }
                    self.reader = None;
                    break;
                };
                let Some((&more, chunk)) = framed.split_first() else {
                    self.ended = Some("an empty frame".into());
                    return Ok(None);
                };
                record.extend_from_slice(chunk);
                if more == 0 {
                    let Some(split) = record.len().checked_sub(32) else {
                        self.ended = Some("a record shorter than its chain".into());
                        return Ok(None);
                    };
                    let chain: [u8; 32] = record[split..].try_into().map_err(|_| invalid("chain".into()))?;
                    record.truncate(split);
                    if link(&self.chain, &record) != chain {
                        self.ended = Some("a record whose chain does not hold".into());
                        return Ok(None);
                    }
                    self.chain = chain;
                    return Ok(Some((record, chain)));
                }
            }
        }
    }
}

/// Every record of the ledger stream of `dir`, in order, with the store's chain through each.
/// The iteration ends at the stream's end or at the first record that is not whole or whose
/// link does not hold; [`LedgerReader::ended`] says which.
pub struct LedgerReader {
    records: Records,
}

impl LedgerReader {
    pub fn open(dir: &Path) -> io::Result<LedgerReader> {
        Ok(LedgerReader { records: Records::open(dir, "ledger")? })
    }

    pub fn next_entry(&mut self) -> io::Result<Option<(Entry, [u8; 32])>> {
        let Some((bytes, chain)) = self.records.next_record()? else { return Ok(None) };
        let entry: Entry = decode_all(&bytes).map_err(|err| invalid(format!("a ledger record: {err}")))?;
        Ok(Some((entry, chain)))
    }

    /// Why the stream stopped early, if it did: a torn tail or a broken link.
    pub fn ended(&self) -> Option<&str> {
        self.records.ended.as_deref()
    }
}

/// [`LedgerReader`] for the market stream.
pub struct MarketReader {
    records: Records,
}

impl MarketReader {
    pub fn open(dir: &Path) -> io::Result<MarketReader> {
        Ok(MarketReader { records: Records::open(dir, "market")? })
    }

    pub fn next_entry(&mut self) -> io::Result<Option<(MarketEntry, [u8; 32])>> {
        let Some((bytes, chain)) = self.records.next_record()? else { return Ok(None) };
        let entry: MarketEntry = decode_all(&bytes).map_err(|err| invalid(format!("a market record: {err}")))?;
        Ok(Some((entry, chain)))
    }

    pub fn ended(&self) -> Option<&str> {
        self.records.ended.as_deref()
    }
}

/// The writer of a tape's store.
pub struct Store {
    dir: PathBuf,
    ledger: Stream,
    market: Option<Stream>,
    /// One past the last receipt stored.
    next: u64,
}

impl Store {
    /// Open the store of `tape_dir` for `build`, creating it if there is none. An existing store
    /// is read to its end, each stream's chain checked; writing then continues in new segments,
    /// so no segment that may have a torn tail is ever written into. `market` says whether the
    /// market stream is written.
    pub fn open(tape_dir: &Path, build: &[u8; 32], market: bool) -> io::Result<Store> {
        let dir = store_dir(tape_dir, build);
        fs::create_dir_all(&dir)?;
        let mut ledger = LedgerReader::open(&dir)?;
        let mut next = 0u64;
        let mut ledger_chain = [0u8; 32];
        while let Some((entry, chain)) = ledger.next_entry()? {
            next = entry.step.transition.cut + 1;
            ledger_chain = chain;
        }
        let market = if market {
            let mut reader = MarketReader::open(&dir)?;
            let mut chain = [0u8; 32];
            while let Some((entry, at)) = reader.next_entry()? {
                if entry.cut >= next {
                    // Market records past the ledger's end are not part of any stored receipt.
                    break;
                }
                chain = at;
            }
            Some(Stream { dir: dir.clone(), name: "market", roll_bytes: DEFAULT_ROLLING_SEGMENT_BYTES, writer: None, chain })
        } else {
            None
        };
        Ok(Store {
            ledger: Stream { dir: dir.clone(), name: "ledger", roll_bytes: DEFAULT_SEGMENT_BYTES, writer: None, chain: ledger_chain },
            market,
            dir,
            next,
        })
    }

    /// One past the last receipt stored: the first receipt the store does not hold.
    pub fn next(&self) -> u64 {
        self.next
    }

    pub fn dir(&self) -> &Path {
        &self.dir
    }

    /// Store a published step, with the publishing fold's count after it. Steps are stored in
    /// order, each once: a step before the store's end is refused.
    pub fn append(&mut self, published: &Published, count: &Count) -> io::Result<()> {
        let cut = published.step.transition.cut;
        if cut < self.next {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("step {cut} is before the store's end {}", self.next),
            ));
        }
        let mut ledger_ops = Vec::new();
        let mut places = Vec::new();
        let mut market_ops = Vec::new();
        for (place, op) in published.step.transition.ops.iter().enumerate() {
            let place = u32::try_from(place).map_err(|_| invalid("a receipt with more than u32 ops".into()))?;
            if op.is_market() {
                market_ops.push((place, op.clone()));
            } else {
                ledger_ops.push(op.clone());
                places.push(place);
            }
        }
        let mut step = published.step.clone();
        step.transition.ops = ledger_ops;
        let entry = Entry {
            count: Counted::of(count, &step.receipt),
            step,
            places,
            chain: published.chain,
        };
        let mut body = Vec::new();
        entry.encode(&mut body);
        self.ledger.append(cut, &body)?;
        if let Some(market) = &mut self.market {
            if !market_ops.is_empty() {
                let mut body = Vec::new();
                MarketEntry { cut, ops: market_ops }.encode(&mut body);
                market.append(cut, &body)?;
            }
        }
        self.next = cut + 1;
        Ok(())
    }

    /// Write a checkpoint at the last stored receipt: `snapshot` is the publisher's snapshot
    /// there, `chain` its chain through it. Written whole or not at all (a temporary file, synced,
    /// renamed). The streams are flushed first, so a checkpoint never names a record that is not
    /// on disk.
    pub fn checkpoint(&mut self, chain: &[u8; 32], snapshot: &[u8]) -> io::Result<()> {
        let Some(cut) = self.next.checked_sub(1) else {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "a checkpoint before any stored receipt"));
        };
        self.flush()?;
        let mark = Mark {
            cut,
            chain: *chain,
            ledger: self.ledger.chain,
            market: self.market.as_ref().map(|m| m.chain),
        };
        let mut bytes = Vec::new();
        mark.encode(&mut bytes);
        let path = self.dir.join(format!("checkpoint_{cut:020}.snap"));
        let tmp = self.dir.join(format!(".checkpoint_{cut:020}.snap.tmp"));
        {
            let mut file = fs::File::create(&tmp)?;
            io::Write::write_all(&mut file, &bytes)?;
            io::Write::write_all(&mut file, snapshot)?;
            file.sync_all()?;
        }
        fs::rename(&tmp, &path)?;
        sync_parent_dir(&path)
    }

    /// Flush both streams' open segments to the operating system.
    pub fn flush(&mut self) -> io::Result<()> {
        self.ledger.flush()?;
        if let Some(market) = &mut self.market {
            market.flush()?;
        }
        Ok(())
    }
}

/// A checkpoint of a store: the receipt it is at, and where to read it.
struct Checkpoint {
    mark: Mark,
    path: PathBuf,
}

fn checkpoints(dir: &Path) -> io::Result<Vec<(u64, PathBuf)>> {
    let mut found = Vec::new();
    if !dir.is_dir() {
        return Ok(found);
    }
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        let Some(file) = path.file_name().and_then(|f| f.to_str()) else { continue };
        let Some(("checkpoint", rest)) = file.split_once('_') else { continue };
        let Some((cut, "snap")) = rest.split_once('.') else { continue };
        let cut: u64 = cut.parse().map_err(|_| invalid(format!("{} is not a checkpoint name", path.display())))?;
        found.push((cut, path));
    }
    found.sort();
    Ok(found)
}

fn read_checkpoint(path: &Path) -> io::Result<(Checkpoint, Vec<u8>)> {
    let bytes = fs::read(path)?;
    let mut input = Input::new(&bytes);
    let mark = Mark::decode(&mut input).map_err(|err| invalid(format!("{}: {err}", path.display())))?;
    let snapshot = bytes[bytes.len() - input.remaining()..].to_vec();
    Ok((Checkpoint { mark, path: path.to_path_buf() }, snapshot))
}

/// A publisher restarted from a store, and the first receipt it has not taken: the caller folds
/// the tape from there.
pub struct Restored {
    pub publisher: Publisher,
    /// The first receipt to fold from the tape.
    pub next: u64,
    /// The checkpoint the restart began from.
    pub checkpoint: u64,
    /// How many stored receipts were applied after it.
    pub applied: u64,
}

/// Why a store could not restart a publisher.
#[derive(Debug)]
pub enum RestoreError {
    Io(io::Error),
    Malformed(Malformed),
    /// A stored record that does not continue from the state before it.
    Diverged(String),
}

impl std::fmt::Display for RestoreError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            RestoreError::Io(err) => write!(f, "reading the store: {err}"),
            RestoreError::Malformed(err) => write!(f, "a checkpoint: {err}"),
            RestoreError::Diverged(why) => write!(f, "the store does not continue its checkpoint: {why}"),
        }
    }
}

impl std::error::Error for RestoreError {}

impl From<io::Error> for RestoreError {
    fn from(err: io::Error) -> Self {
        RestoreError::Io(err)
    }
}

impl From<Malformed> for RestoreError {
    fn from(err: Malformed) -> Self {
        RestoreError::Malformed(err)
    }
}

/// Restart a publisher from the store of `tape_dir` for `build`, its fold reading governing
/// bodies from `blobs`. `tape_next` is one past the tape's last record; `begins_run(cut)` says
/// whether the tape's first record at or after `cut` is a run's start (`Began`), and is asked
/// only of the first cut after the store's end, when the tape goes on past it. `None` when the
/// store has no checkpoint.
pub fn restore(
    tape_dir: &Path,
    build: &[u8; 32],
    blobs: Option<BlobStore>,
    tape_next: u64,
    begins_run: impl FnOnce(u64) -> io::Result<bool>,
) -> Result<Option<Restored>, RestoreError> {
    let dir = store_dir(tape_dir, build);
    let Some((_, newest)) = checkpoints(&dir)?.pop() else { return Ok(None) };
    let (checkpoint, snapshot) = read_checkpoint(&newest)?;
    let from = checkpoint.mark.cut;

    // The stored records after the checkpoint, each stream's chain continuing the checkpoint's.
    let mut ledger = LedgerReader::open(&dir)?;
    let mut after = Vec::new();
    let mut reached = false;
    while let Some((entry, chain)) = ledger.next_entry()? {
        let cut = entry.step.transition.cut;
        if cut < from {
            continue;
        }
        if cut == from {
            if chain != checkpoint.mark.ledger || entry.chain != checkpoint.mark.chain {
                return Err(RestoreError::Diverged(format!(
                    "the ledger stream's record {cut} is not the one {} names",
                    checkpoint.path.display()
                )));
            }
            reached = true;
            continue;
        }
        if !reached {
            return Err(RestoreError::Diverged(format!("the ledger stream has no record {from}")));
        }
        after.push(entry);
    }
    if !reached {
        return Err(RestoreError::Diverged(format!("the ledger stream ends before its checkpoint {from}")));
    }
    let stored_next = match after.last() {
        Some(entry) => entry.step.transition.cut + 1,
        None => from + 1,
    };

    // How far to apply: to the store's end when the tape ends there or goes on with a new run;
    // otherwise the tape goes on inside the store's last run, which is decoded from that run's
    // start, or from the checkpoint if it is in that run.
    let through = if stored_next >= tape_next || begins_run(stored_next)? {
        after.len()
    } else {
        // Up to the last run start among the records (exclusive); none if the run began at or
        // before the checkpoint, which is then where decoding starts.
        let mut through = 0;
        for (index, entry) in after.iter().enumerate() {
            if matches!(entry.step.receipt, Receipt::Began { .. }) {
                through = index;
            }
        }
        through
    };
    after.truncate(through);

    // The market stream's records for the receipts applied, where it is written.
    let mut market: std::collections::BTreeMap<u64, Vec<(u32, Op)>> = std::collections::BTreeMap::new();
    if let Some(expected) = checkpoint.mark.market {
        let mut reader = MarketReader::open(&dir)?;
        let mut chain = [0u8; 32];
        let last = after.last().map(|entry| entry.step.transition.cut);
        while let Some((entry, at)) = reader.next_entry()? {
            if entry.cut > from {
                if last.is_none_or(|last| entry.cut > last) {
                    break;
                }
                market.insert(entry.cut, entry.ops);
            } else {
                chain = at;
            }
        }
        if chain != expected {
            return Err(RestoreError::Diverged(format!(
                "the market stream's chain at {from} is not the one {} names",
                checkpoint.path.display()
            )));
        }
    }

    let mut publisher = Publisher::resume(&snapshot, blobs.clone())?;
    let applied = u64::try_from(after.len()).map_err(|_| RestoreError::Diverged("too many records".into()))?;
    if let Some(last) = after.last() {
        let mut replica = Replica::of(std::mem::take(publisher.fold_mut().view_mut()), blobs, from + 1);
        for entry in &after {
            let cut = entry.step.transition.cut;
            let mut step = entry.step.clone();
            // A receipt with no market ops has no market record.
            step.transition.ops = merge(&entry.places, std::mem::take(&mut step.transition.ops), market.remove(&cut))
                .map_err(|why| RestoreError::Diverged(format!("record {cut}: {why}")))?;
            replica
                .apply(&step)
                .map_err(|diverged| RestoreError::Diverged(format!("record {cut}: {diverged:?}")))?;
            let fold = publisher.fold_mut();
            entry.count.restore(fold.count_mut());
            if matches!(entry.step.receipt, Receipt::Began { .. } | Receipt::Stopped { .. }) {
                fold.end_history_session();
            }
        }
        *publisher.fold_mut().view_mut() = replica.into_view();
        publisher.restore_position(last.step.transition.cut + 1, last.chain);
    }
    Ok(Some(Restored {
        next: publisher.taken(),
        publisher,
        checkpoint: from,
        applied,
    }))
}

/// A receipt's ops in their places: the ledger ops at `places`, the market ops at theirs.
fn merge(places: &[u32], ledger: Vec<Op>, market: Option<Vec<(u32, Op)>>) -> Result<Vec<Op>, String> {
    let market: Vec<(u32, Op)> = market.into_iter().flatten().collect();
    if places.len() != ledger.len() {
        return Err(format!("{} ledger ops and {} places", ledger.len(), places.len()));
    }
    let total = ledger.len() + market.len();
    let mut slots: Vec<Option<Op>> = (0..total).map(|_| None).collect();
    for (place, op) in places.iter().copied().zip(ledger).chain(market) {
        let slot = match usize::try_from(place) {
            Ok(index) => slots.get_mut(index),
            Err(_) => None,
        }
        .ok_or_else(|| format!("place {place} past the receipt's {total} ops"))?;
        if slot.replace(op).is_some() {
            return Err(format!("place {place} taken twice"));
        }
    }
    slots
        .into_iter()
        .enumerate()
        .map(|(place, op)| op.ok_or_else(|| format!("no op at place {place}")))
        .collect()
}
