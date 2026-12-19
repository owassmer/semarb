//! The ops store: a tape's published steps, kept beside it, so that a restart applies them
//! instead of decoding the tape again, and every reader of history reads them at disk speed.
//!
//! A publisher's step for each receipt goes into two streams. The ledger stream holds the step
//! with its transition's ledger ops (every op not [`Op::is_market`]), where each of them stood
//! among the receipt's ops, the publisher's chain through the receipt, and the fold's count after
//! it. The market stream holds each receipt's market ops with their places. Applied together, in
//! place order, they are the receipt's whole transition, and every store writes both: a reader
//! links each step back into the publisher's chain from both halves.
//!
//! Each stream is chained on its own: every record carries SHA-256 over the chain before it and
//! its own bytes, so a reader checks every link and stops at a torn tail. The publisher's chain
//! names the input a record stands for; the store's chain is what a reader can recompute, since a
//! stream holds only part of each step.
//!
//! A checkpoint is the publisher's snapshot at a receipt ([`Publisher::snapshot`]) with the
//! publisher's chain and both streams' chains there. The process that writes a live store does
//! not write them: a full checkpoint is a function of the store ([`advance`]), built in a process
//! of its own from the newest checkpoint before it, the records stored since and the carried
//! checkpoint at its receipt. So the store's writer holds one copy of the state, and the copy a
//! checkpoint is encoded from exists only while the checkpoint is built, in a process the
//! machine can stop first when memory runs short. A process that stores the steps of a fold it
//! holds itself (an archive's) writes one directly ([`Store::checkpoint`]). A store keeps its
//! newest checkpoint and carried checkpoint, or every one ([`Keep`]) for readers that start
//! anywhere ([`resume_at`]). Keeping the newest, the checkpointer also removes the segments
//! before the one holding its checkpoint, since a restart reads nothing earlier: a live store is
//! then about one checkpoint's spacing of records, however long its tape runs, and is read from a
//! checkpoint, its start refused by name ([`PRUNED`]).
//!
//! A carried checkpoint ([`Store::carry`]) is the fold's carried state at a receipt (everything
//! but the view and market: its count, session, closed streams, run, history compiler and
//! publications, about a megabyte) with the same chains, and no snapshot. A restart takes the
//! newest full checkpoint, applies the records stored after it through the newest carried
//! checkpoint, takes that one's carried state, and decodes the tape only after it. The records
//! stored after a full checkpoint inside a run are otherwise not enough to restart from, since a
//! run's session is decoded from its frames and a step does not carry it; so carried checkpoints
//! taken often keep a restart's decoding short, and each is a receipt a full checkpoint can be
//! built at.
//!
//! [`Steps`] reads a tape's published steps back from its store, at disk speed and without
//! decoding the tape: what a reader of history (System One's fold, Z*, decide) folds instead of the
//! tape. A store states the forms of everything it holds ([`forms`]) in its `forms` file, written
//! when the store is made. A reader of another build's steps reads a store whose stream records'
//! forms its own read ([`stream_forms`], [`view::encoding::Forms::reads_roots`]): the forms of
//! the checkpoints' snapshots, which change with every field the state gains, do not reach the
//! records it reads. So history written by one release is read by the next without decoding the
//! tape again, and a store whose records it does not read is refused with the type that differs
//! named. A restart reads the checkpoints too, and checks the whole of the store's forms
//! ([`view::encoding::Forms::reads`]). [`identity`] is the forms' SHA-256.
//!
//! A store is opened at the receipt it continues from ([`Store::open_at`]): every record and
//! checkpoint at or after it, and any record a crash left torn, is moved to
//! `superseded/<receipt>/` and the segment that held them is rewritten with the whole records
//! before it. Readers then read every record in order, and a restart cuts the store where its
//! fold resumes.
//!
//! The store of a tape is `<tape>/ops/<identity>/`, `<identity>` the hex of [`identity`]: the
//! bytes are in those forms ([`view::encoding`]), so a release whose forms are the same continues
//! the store the release before it wrote, and restarts from its checkpoint, and a release whose
//! forms differ writes a store of its own. Which binary folded a run is what the tape's `Began`
//! records. A fold of one plane of the desk keeps its store in
//! `<tape>/ops/<identity>/<plane>/` ([`plane_dir`]), and its checkpoints are built from that
//! store, as the whole fold's are.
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
use std::num::NonZeroU64;
use std::path::{Path, PathBuf};
use std::sync::{mpsc, Arc};
use std::thread;

use tape::blob::BlobStore;
use tape::record::MAX_ENVELOPE_BYTES;
use tape::segment::{sync_parent_dir, SegmentReader, SegmentWriter, ZSTD_LEVEL_ROLLING};
use tape::sha256::Sha256;
use tape::store::{DEFAULT_ROLLING_SEGMENT_BYTES, DEFAULT_SEGMENT_BYTES};
use view::encoding::{decode_all, Encoded, Forms, Input, Malformed};
use view::Op;

use crate::bus::{snapshot_with, Applied, Diverged, Publisher, Published, Receipt, Replica, Step};
use crate::lane::MarketLane;
use crate::fold::{ChannelStats, Count};
use crate::Fold;

/// The directory of a tape's stores, one per build.
pub const DIR: &str = "ops";

/// Where a store's records and checkpoints at or after the receipt it was opened at go.
const SUPERSEDED: &str = "superseded";

/// Where a checkpoint is written before it is renamed into the store.
const WRITING: &str = "writing";

/// The file whose presence says the store's first segments were removed ([`prune_before`]): its
/// records begin after the stream's start, and a reader reads it from a checkpoint.
const PRUNED: &str = "pruned";

/// Whether the store `dir` was pruned ([`PRUNED`]).
fn pruned(dir: &Path) -> bool {
    dir.join(PRUNED).exists()
}

/// The kind of the mark a store writes where it resumes after a stop ([`Store::resume_at`]):
/// `gap_<last receipt stored before it>.gap`, holding the receipt it resumes at
/// ([`Store::resume_after_gap`]).
const GAP: &str = "gap";

/// Receipts a store does not hold, between two it does: it stopped after `after` and resumed at
/// `resumes` ([`Store::resume_after_gap`]), and the tape alone holds the receipts between. A restart and
/// the checkpointer fold the tape across a gap ([`restore`], [`advance`]); a reader of the steps
/// stops at it by name ([`Steps::next_step`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Gap {
    pub after: u64,
    pub resumes: u64,
}

/// The gaps of the store `dir`, oldest first.
pub fn gaps(dir: &Path) -> io::Result<Vec<Gap>> {
    let mut found = Vec::new();
    for (after, path) in marked(dir, GAP, GAP)? {
        let bytes = fs::read(&path)?;
        let resumes: u64 = decode_all(&bytes).map_err(|err| invalid(format!("{}: {err}", path.display())))?;
        found.push(Gap { after, resumes });
    }
    Ok(found)
}

/// The file of a store that states its forms.
const FORMS: &str = "forms";

/// The forms of everything a store holds: its two streams' records, its checkpoints' marks, and
/// the publisher's snapshot each checkpoint carries.
pub fn forms() -> Forms {
    Forms::of(&[Entry::form, MarketEntry::form, Mark::form, Publisher::snapshot_form])
}

/// The forms of the records a store's two streams hold: what a reader of its steps reads, and all
/// that a store of another build must share with this one to be read by it ([`Steps`]).
pub fn stream_forms() -> Forms {
    Forms::of(&[Entry::form, MarketEntry::form])
}

/// The SHA-256 of this build's [`forms`]: two builds with the same identity write the same store
/// for the same steps.
pub fn identity() -> [u8; 32] {
    forms().identity()
}

/// The forms the store `dir` states, if it states them.
pub fn stored_forms(dir: &Path) -> io::Result<Option<Forms>> {
    let path = dir.join(FORMS);
    if !path.exists() {
        return Ok(None);
    }
    let bytes = fs::read(&path)?;
    decode_all(&bytes)
        .map(Some)
        .map_err(|err| invalid(format!("{}: {err}", path.display())))
}

/// Refuse the store `dir` unless this build reads the records its streams hold, in the forms it
/// states ([`stream_forms`]).
fn readable(dir: &Path) -> io::Result<()> {
    let Some(stated) = stored_forms(dir)? else {
        return Err(invalid(format!("{} states no forms", dir.display())));
    };
    stream_forms()
        .reads_roots(&stated)
        .map_err(|why| invalid(format!("{} holds records in forms this build does not read: {why}", dir.display())))
}

/// Refuse the store `dir` unless this build reads everything it holds, its checkpoints included,
/// in the forms it states ([`forms`]).
fn restorable(dir: &Path) -> io::Result<()> {
    let Some(stated) = stored_forms(dir)? else {
        return Err(invalid(format!("{} states no forms", dir.display())));
    };
    forms()
        .reads(&stated)
        .map_err(|why| invalid(format!("{} is written in forms this build does not read: {why}", dir.display())))
}

/// Every store of `tape_dir`, with the forms it states.
pub fn stores(tape_dir: &Path) -> io::Result<Vec<(PathBuf, Option<Forms>)>> {
    let mut found = Vec::new();
    let dir = tape_dir.join(DIR);
    if !dir.is_dir() {
        return Ok(found);
    }
    for entry in fs::read_dir(&dir)? {
        let path = entry?.path();
        if path.is_dir() {
            let forms = stored_forms(&path)?;
            found.push((path, forms));
        }
    }
    found.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(found)
}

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
    /// What a fold whose count after `receipt` is `count` stores with the receipt's step.
    pub fn of(count: &Count, receipt: &Receipt) -> Counted {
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
            Receipt::GrantActivation { .. } => {
                let key = (crate::execution::VERIFIER_ORIGIN.to_owned(), crate::execution::VERIFIER_CHANNEL.to_owned());
                channels.get(&key).map(|stats| (key, stats.clone()))
            }
            Receipt::Frame { origin, channel, .. } => {
                let key = (origin.clone(), channel.clone());
                channels.get(&key).map(|stats| (key, stats.clone()))
            }
            Receipt::Began { .. }
            | Receipt::OrderIntent
            | Receipt::OrderOutcome
            | Receipt::Forecast
            | Receipt::EconomicDecision
            | Receipt::StagedDecision { .. }
            | Receipt::RetainedDecision
            | Receipt::RejectedDecision { .. }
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
    /// Exclusive receipt frontier proved by the session: the publisher had taken every receipt
    /// before it, the store held and flushed every step it published (a carry is handed only
    /// while the store takes every step, and written only at its last one), and no step lies
    /// after `cut` and before it. Checkpoints are scheduled by it, and [`covered`] states it.
    /// Snapshot, chain, stream offsets and replay all end at the actual step `cut`.
    through: u64,
    chain: [u8; 32],
    ledger: [u8; 32],
    market: [u8; 32],
}
view::encoded_record!(Mark { cut, through, chain, ledger, market });

fn link(before: &[u8; 32], bytes: &[u8]) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update(before);
    hasher.update(bytes);
    hasher.finalize()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The store of `tape_dir` in the forms whose SHA-256 is `identity` ([`identity`]).
pub fn store_dir(tape_dir: &Path, identity: &[u8; 32]) -> PathBuf {
    tape_dir.join(DIR).join(hex(identity))
}

/// The store of one plane of the desk's fold of `tape_dir` (its custody, its catalog), in the
/// forms `identity` names: a store of its own beside the whole fold's, as each plane folds the
/// records codec's declarations place on it ([`codec::Plane`]) into a state of its own. Its
/// checkpoints are built from it as any store's are ([`advance`]).
pub fn plane_dir(tape_dir: &Path, identity: &[u8; 32], plane: codec::Plane) -> PathBuf {
    store_dir(tape_dir, identity).join(plane_name(plane))
}

/// The ring one plane's fold publishes on, beside the run's bus ring `ring` (the path every
/// plane's ring and the run's cells are named from): `semarb-T.ring` gives `semarb-T.custody.ring`
/// and `semarb-T.catalog.ring`. Each plane's fold has its own steps and chain, so a follower of
/// one plane never reads another's.
pub fn plane_ring(ring: &Path, plane: codec::Plane) -> PathBuf {
    ring.with_extension(format!("{}.ring", plane_name(plane)))
}

/// The directory a plane's store is kept in, under its build's: the plane's name.
pub fn plane_name(plane: codec::Plane) -> &'static str {
    match plane {
        codec::Plane::Custody => "custody",
        codec::Plane::Market => "market",
        codec::Plane::Catalog => "catalog",
    }
}

/// The plane named `name` ([`plane_name`]), as a caller names the plane whose store it reads.
pub fn plane_named(name: &str) -> Option<codec::Plane> {
    [codec::Plane::Custody, codec::Plane::Market, codec::Plane::Catalog]
        .into_iter()
        .find(|plane| plane_name(*plane) == name)
}

fn invalid(why: String) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, why)
}

/// The receipt a ledger record is of: its step's receipt, then its transition, whose first field
/// is the cut.
fn ledger_cut(bytes: &[u8]) -> Result<u64, Malformed> {
    let mut input = Input::new(bytes);
    Receipt::decode(&mut input)?;
    u64::decode(&mut input)
}

/// The receipt a market record is of: its first field.
fn market_cut(bytes: &[u8]) -> Result<u64, Malformed> {
    u64::decode(&mut Input::new(bytes))
}

/// Frame the record `body` and then `chain` in frames of at most `chunk` bytes, each after a byte
/// that says whether another follows, handing each to `emit`: framed from the two parts as they
/// are, in the buffer `frame`, with no copy of the record whole. `chunk` is at least 1.
fn frame_record(
    body: &[u8],
    chain: &[u8; 32],
    chunk: usize,
    frame: &mut Vec<u8>,
    emit: &mut dyn FnMut(&[u8]) -> io::Result<()>,
) -> io::Result<()> {
    let total = body.len() + chain.len();
    let mut start = 0;
    loop {
        let end = (start + chunk).min(total);
        frame.clear();
        frame.push(u8::from(end < total));
        if start < body.len() {
            frame.extend_from_slice(&body[start..end.min(body.len())]);
        }
        if end > body.len() {
            frame.extend_from_slice(&chain[start.max(body.len()) - body.len()..end - body.len()]);
        }
        emit(frame)?;
        if end == total {
            return Ok(());
        }
        start = end;
    }
}

/// One chained stream of records in segments `<name>_<first cut>.zst`, rolled as the tape's own
/// are: the ledger stream at the tape's segment size, the market stream at its rolling one. Both
/// are compressed at the level of the tape's rolling segments ([`ZSTD_LEVEL_ROLLING`]): the store
/// is a cache of what the tape holds, written on one thread beside the fold, and a store that
/// falls behind the fold stops (capture's applier), so its write is held to the cheapest
/// compression the tape uses.
struct Stream {
    dir: PathBuf,
    name: &'static str,
    roll_bytes: u64,
    writer: Option<SegmentWriter>,
    chain: [u8; 32],
    /// One frame of a record as it is written: its continuation byte and its chunk.
    frame: Vec<u8>,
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
            self.close()?;
        }
        if self.writer.is_none() {
            let path = self.dir.join(format!("{}_{cut:020}.zst", self.name));
            self.writer = Some(SegmentWriter::create_with_level(&path, ZSTD_LEVEL_ROLLING)?);
        }
        let chain = link(&self.chain, body);
        let writer = self.writer.as_mut().ok_or_else(|| invalid("no open segment".into()))?;
        frame_record(body, &chain, CHUNK_BYTES, &mut self.frame, &mut |framed| writer.append_raw(framed).map(drop))?;
        self.chain = chain;
        Ok(())
    }

    fn flush(&mut self) -> io::Result<()> {
        match &mut self.writer {
            Some(writer) => writer.flush(),
            None => Ok(()),
        }
    }

    /// End the open segment, synced: the next record begins a new one.
    fn close(&mut self) -> io::Result<()> {
        match self.writer.take() {
            Some(writer) => writer.finish(),
            None => Ok(()),
        }
    }
}

/// What reading the next record of a segment found.
enum Framed {
    /// A whole record: its bytes and the chain it states through itself.
    Record { body: Vec<u8>, chain: [u8; 32] },
    /// The segment's readable bytes end between two records.
    End,
    /// EOF while the final compressed frame may still be growing.
    Partial,
    /// A sealed segment ended inside a record or a complete frame is malformed.
    Torn(&'static str),
}

fn read_framed(reader: &mut SegmentReader) -> io::Result<Framed> {
    let mut record = Vec::new();
    let mut frames = 0usize;
    loop {
        let Some(framed) = reader.next_raw_body()? else {
            // A segment ends where its readable bytes do; a record cut off there (or bytes left
            // that are not a whole frame) is a torn tail.
            if reader.has_incomplete_tail() {
                return Ok(Framed::Partial);
            }
            if frames > 0 {
                return Ok(Framed::Torn("a torn tail"));
            }
            return Ok(Framed::End);
        };
        frames += 1;
        let Some((&more, chunk)) = framed.split_first() else {
            return Ok(Framed::Torn("an empty frame"));
        };
        record.extend_from_slice(chunk);
        if more == 0 {
            let Some(split) = record.len().checked_sub(32) else {
                return Ok(Framed::Torn("a record shorter than its chain"));
            };
            let chain: [u8; 32] = record[split..].try_into().map_err(|_| invalid("chain".into()))?;
            record.truncate(split);
            return Ok(Framed::Record { body: record, chain });
        }
    }
}

/// Read a stream's records in order, each checked against its link: the record's bytes (without
/// its chain) and the chain through it. Stops at the first record that is not whole, at the end
/// of its segment's readable bytes, or whose link does not hold; says which.
struct Records {
    segments: std::vec::IntoIter<(u64, PathBuf)>,
    reader: Option<SegmentReader>,
    /// The chain through the last record read. A stream read from a segment after its first has
    /// none before its first record, whose stated chain is then where the links start.
    chain: Option<[u8; 32]>,
    ended: Option<String>,
    visible_end: bool,
}

impl Records {
    fn open(dir: &Path, name: &str) -> io::Result<Records> {
        if pruned(dir) {
            let first = match Stream::segments(dir, name)?.first() {
                Some((first, _)) => format!("receipt {first}"),
                None => "its end".to_owned(),
            };
            return Err(io::Error::new(
                io::ErrorKind::NotFound,
                format!(
                    "{} was pruned: its {name} records begin at {first}, and it is read from a checkpoint (resume_at)",
                    dir.display()
                ),
            ));
        }
        Ok(Records {
            segments: Stream::segments(dir, name)?.into_iter(),
            reader: None,
            chain: Some([0; 32]),
            ended: None,
            visible_end: false,
        })
    }

    /// The stream from the segment that holds its last record at or before `cut`: the last
    /// segment beginning at or before it, or the stream's first if none does.
    fn open_from(dir: &Path, name: &str, cut: u64) -> io::Result<Records> {
        let segments = Stream::segments(dir, name)?;
        // From a later segment, or from the first a pruned store holds, the links start at its
        // first record; from the stream's own first segment, at the stream's start.
        let start = if pruned(dir) { None } else { Some([0; 32]) };
        let (skip, chain) = match segments.iter().rposition(|(first, _)| *first <= cut) {
            Some(index) if index > 0 => (index, None),
            Some(_) | None => (0, start),
        };
        Ok(Records {
            segments: segments.into_iter().skip(skip).collect::<Vec<_>>().into_iter(),
            reader: None,
            chain,
            ended: None,
            visible_end: false,
        })
    }

    fn next_record(&mut self) -> io::Result<Option<(Vec<u8>, [u8; 32])>> {
        if self.ended.is_some() {
            return Ok(None);
        }
        loop {
            if self.reader.is_none() {
                let Some((_, path)) = self.segments.next() else {
                    self.visible_end = true;
                    return Ok(None);
                };
                self.reader = Some(SegmentReader::open(&path)?);
            }
            let reader = self.reader.as_mut().ok_or_else(|| invalid("no segment".into()))?;
            match read_framed(reader)? {
                Framed::End => self.reader = None,
                Framed::Partial => {
                    self.visible_end = self.segments.len() == 0;
                    self.ended = Some("a torn tail".into());
                    return Ok(None);
                }
                Framed::Torn(why) => {
                    self.ended = Some(why.into());
                    return Ok(None);
                }
                Framed::Record { body, chain } => {
                    if self.chain.is_some_and(|before| link(&before, &body) != chain) {
                        self.ended = Some("a record whose chain does not hold".into());
                        return Ok(None);
                    }
                    self.chain = Some(chain);
                    return Ok(Some((body, chain)));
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
    /// The ledger stream of the store `dir`, which must be written in forms this build reads.
    pub fn open(dir: &Path) -> io::Result<LedgerReader> {
        readable(dir)?;
        Ok(LedgerReader { records: Records::open(dir, "ledger")? })
    }

    /// The ledger stream from the segment holding receipt `cut`: records before `cut` in that
    /// segment come too. The first record read starts the links, so a caller that needs the
    /// stream unbroken from its start checks the chain it holds at a record against one it
    /// already trusts, as a restart does against its checkpoint.
    pub fn open_from(dir: &Path, cut: u64) -> io::Result<LedgerReader> {
        readable(dir)?;
        Ok(LedgerReader { records: Records::open_from(dir, "ledger", cut)? })
    }

    pub fn next_entry(&mut self) -> io::Result<Option<(Entry, [u8; 32])>> {
        let Some((bytes, chain)) = self.records.next_record()? else { return Ok(None) };
        let entry: Entry = decode_all(&bytes).map_err(|err| invalid(format!("a ledger record: {err}")))?;
        Ok(Some((entry, chain)))
    }

    /// After next_entry yielded None, the last segment's visible end allows
    /// a fresh reader to retry the very same cursor. Never skip a partial record.
    pub fn at_visible_end(&self) -> bool {
        self.records.visible_end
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
        readable(dir)?;
        Ok(MarketReader { records: Records::open(dir, "market")? })
    }

    /// [`LedgerReader::open_from`] for the market stream: from the segment holding its last
    /// record at or before `cut`.
    pub fn open_from(dir: &Path, cut: u64) -> io::Result<MarketReader> {
        readable(dir)?;
        Ok(MarketReader { records: Records::open_from(dir, "market", cut)? })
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

/// Where what a store holds at or after the receipt it is opened at goes: `superseded/<cut>/`
/// (with a suffix when an earlier opening at the same receipt left one), made when the first
/// file is moved there.
struct Aside {
    dir: PathBuf,
    made: bool,
}

impl Aside {
    fn new(store: &Path, from: u64) -> Aside {
        let base = store.join(SUPERSEDED);
        let mut dir = base.join(format!("{from:020}"));
        let mut again = 1u32;
        while dir.exists() {
            dir = base.join(format!("{from:020}.{again}"));
            again += 1;
        }
        Aside { dir, made: false }
    }

    fn make(&mut self) -> io::Result<()> {
        if !self.made {
            fs::create_dir_all(&self.dir)?;
            self.made = true;
        }
        Ok(())
    }

    /// Move `path` here.
    fn take(&mut self, path: &Path) -> io::Result<()> {
        self.make()?;
        let name = path.file_name().ok_or_else(|| invalid(format!("{} names no file", path.display())))?;
        fs::rename(path, self.dir.join(name))?;
        sync_parent_dir(path)
    }

    /// Keep a copy of `path` here, before it is rewritten.
    fn copy(&mut self, path: &Path) -> io::Result<()> {
        self.make()?;
        let name = path.file_name().ok_or_else(|| invalid(format!("{} names no file", path.display())))?;
        let kept = self.dir.join(name);
        fs::copy(path, &kept)?;
        fs::File::open(&kept)?.sync_all()?;
        sync_parent_dir(&kept)
    }
}

/// Cut the stream `name` of the store `dir` before receipt `from`: segments that begin at or after
/// it are moved aside, and the last segment before it keeps only its whole, linked records before
/// `from`, rewritten when it held more (a record at or after `from`, a broken link, a torn tail)
/// with the original moved aside. The last record kept and the stream's chain through it come
/// back; `None` when the stream keeps no record.
fn cut_stream(
    dir: &Path,
    name: &str,
    from: u64,
    aside: &mut Aside,
    cut_of: fn(&[u8]) -> Result<u64, Malformed>,
) -> io::Result<Option<(u64, [u8; 32])>> {
    let mut segments = Stream::segments(dir, name)?;
    while let Some((first, path)) = segments.pop() {
        if first >= from {
            aside.take(&path)?;
            continue;
        }
        // The last segment that begins before `from`. The segment before it, if any, was ended
        // before this one began, so its records are linked to here; the first record here
        // starts the links that are checked.
        let mut chain = if segments.is_empty() && !pruned(dir) { Some([0u8; 32]) } else { None };
        let mut kept = 0usize;
        let mut last = None;
        let mut whole = true;
        let mut reader = SegmentReader::open(&path)?;
        loop {
            match read_framed(&mut reader)? {
                Framed::End => break,
                Framed::Partial | Framed::Torn(_) => {
                    whole = false;
                    break;
                }
                Framed::Record { body, chain: stated } => {
                    let linked = chain.is_none_or(|before| link(&before, &body) == stated);
                    let before_from = match cut_of(&body) {
                        Ok(cut) if cut < from => Some(cut),
                        Ok(_) | Err(_) => None,
                    };
                    let Some(cut) = before_from.filter(|_| linked) else {
                        whole = false;
                        break;
                    };
                    chain = Some(stated);
                    last = Some((cut, stated));
                    kept += 1;
                }
            }
        }
        drop(reader);
        if whole {
            return Ok(last);
        }
        if kept == 0 {
            aside.take(&path)?;
            continue;
        }
        aside.copy(&path)?;
        let rewritten = dir.join(WRITING).join(path.file_name().ok_or_else(|| invalid("a segment with no name".into()))?);
        fs::create_dir_all(dir.join(WRITING))?;
        let mut reader = SegmentReader::open(&path)?;
        let mut writer = SegmentWriter::create(&rewritten)?;
        let mut copied = 0usize;
        while copied < kept {
            let Some(framed) = reader.next_raw_body()? else {
                return Err(invalid(format!("{} ended before its {kept} whole records", path.display())));
            };
            writer.append_raw(&framed)?;
            if framed.first() == Some(&0) {
                copied += 1;
            }
        }
        writer.finish()?;
        fs::rename(&rewritten, &path)?;
        sync_parent_dir(&path)?;
        return Ok(last);
    }
    Ok(None)
}

/// The writer of a tape's store.
pub struct Store {
    dir: PathBuf,
    ledger: Stream,
    market: Stream,
    /// One past the last receipt stored.
    next: u64,
    /// What the store keeps of the checkpoints it writes over.
    keep: Keep,
}

impl Store {
    /// Open the store of `tape_dir` in the forms `identity` names to continue at its end, creating it if there is
    /// none: [`Self::open_at`] the store's last whole record.
    pub fn open(tape_dir: &Path, identity: &[u8; 32]) -> io::Result<Store> {
        Self::open_at(tape_dir, identity, u64::MAX)
    }

    /// Open the store of `tape_dir` in the forms `identity` names to continue at receipt `from`, creating it if
    /// there is none. Every record at or after `from` (or after a record a crash left torn), every
    /// market record past the ledger's end and every checkpoint past it is moved to
    /// `superseded/`, so the store ends at `from`, or at its last whole receipt where that is
    /// earlier ([`Self::next`]). It writes both streams: every reader of a store (a restart, the
    /// checkpointer, [`Steps`]) links each step back into the publisher's chain from both halves,
    /// even when a session has no market-only ops and the market stream stays empty.
    pub fn open_at(tape_dir: &Path, identity: &[u8; 32], from: u64) -> io::Result<Store> {
        Self::open_dir(&store_dir(tape_dir, identity), from)
    }

    /// [`Self::open_at`] the store in the directory `dir`: a tape's store for a build
    /// ([`store_dir`]) or a plane's ([`plane_dir`]).
    pub fn open_dir(dir: &Path, from: u64) -> io::Result<Store> {
        let dir = dir.to_path_buf();
        fs::create_dir_all(&dir)?;
        // A checkpoint being written when the store stopped was never renamed into it.
        let writing = dir.join(WRITING);
        if writing.exists() {
            fs::remove_dir_all(&writing)?;
        }
        // A new store states its forms before it holds anything; one that exists is in this
        // build's forms, since it is this build's store.
        let own = forms();
        match stored_forms(&dir)? {
            Some(stated) if stated == own => {}
            Some(stated) => {
                let why = match own.reads(&stated) {
                    Ok(()) => "forms that differ from this build's".to_owned(),
                    Err(why) => why,
                };
                return Err(invalid(format!("{} is written in other forms: {why}", dir.display())));
            }
            None => {
                fs::create_dir_all(&writing)?;
                let tmp = writing.join(FORMS);
                let mut bytes = Vec::new();
                own.encode(&mut bytes);
                {
                    let mut file = fs::File::create(&tmp)?;
                    io::Write::write_all(&mut file, &bytes)?;
                    file.sync_all()?;
                }
                let path = dir.join(FORMS);
                fs::rename(&tmp, &path)?;
                sync_parent_dir(&path)?;
            }
        }
        let mut aside = Aside::new(&dir, from);
        let ledger = cut_stream(&dir, "ledger", from, &mut aside, ledger_cut)?;
        let next = match ledger {
            Some((cut, _)) => cut + 1,
            None => 0,
        };
        // Market records of receipts past the ledger's end are not part of any stored receipt.
        let market_kept = cut_stream(&dir, "market", next, &mut aside, market_cut)?;
        for (cut, path) in checkpoints(&dir)?.into_iter().chain(carried_checkpoints(&dir)?) {
            if cut >= next {
                aside.take(&path)?;
            }
        }
        // A gap the store now ends at or before is past it: the store goes on from its end.
        for (after, path) in marked(&dir, GAP, GAP)? {
            if after + 1 >= next {
                aside.take(&path)?;
            }
        }
        let chain_of = |kept: Option<(u64, [u8; 32])>| match kept {
            Some((_, chain)) => chain,
            None => [0; 32],
        };
        Ok(Store {
            ledger: Stream {
                dir: dir.clone(),
                name: "ledger",
                roll_bytes: DEFAULT_SEGMENT_BYTES,
                writer: None,
                chain: chain_of(ledger),
                frame: Vec::new(),
            },
            market: Stream {
                dir: dir.clone(),
                name: "market",
                roll_bytes: DEFAULT_ROLLING_SEGMENT_BYTES,
                writer: None,
                chain: chain_of(market_kept),
                frame: Vec::new(),
            },
            dir,
            next,
            keep: Keep::Newest,
        })
    }

    /// One past the last receipt stored: the first receipt the store does not hold.
    pub fn next(&self) -> u64 {
        self.next
    }

    pub fn dir(&self) -> &Path {
        &self.dir
    }

    /// Store a published step, with what the publishing fold's count is after it. Steps are
    /// stored in order, each once: a step before the store's end is refused.
    pub fn append(&mut self, published: &Published, count: Counted) -> io::Result<()> {
        self.append_owned(published.clone(), count)
    }

    /// Store a step whose publisher has handed over ownership. Large listing pages
    /// can go straight into the ledger without copying their declarations and legs.
    pub fn append_owned(&mut self, published: Published, count: Counted) -> io::Result<()> {
        let cut = published.step.transition.cut;
        if cut < self.next {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("step {cut} is before the store's end {}", self.next),
            ));
        }
        let mut step = published.step;
        let ops = std::mem::take(&mut step.transition.ops);
        let mut places = Vec::with_capacity(ops.len());
        let mut market_ops = Vec::new();
        for (place, op) in ops.into_iter().enumerate() {
            let place = u32::try_from(place).map_err(|_| invalid("a receipt with more than u32 ops".into()))?;
            if op.is_market() {
                market_ops.push((place, op));
            } else {
                step.transition.ops.push(op);
                places.push(place);
            }
        }
        let entry = Entry {
            count,
            step,
            places,
            chain: published.chain,
        };
        let mut body = Vec::new();
        entry.encode(&mut body);
        self.ledger.append(cut, &body)?;
        if !market_ops.is_empty() {
            let mut body = Vec::new();
            MarketEntry { cut, ops: market_ops }.encode(&mut body);
            self.market.append(cut, &body)?;
        }
        self.next = cut + 1;
        Ok(())
    }

    /// Keep every checkpoint and carried checkpoint written from here on ([`Keep::Every`]), or only
    /// the newest of each, as a store opened does ([`Keep::Newest`]).
    pub fn keep(&mut self, keep: Keep) {
        self.keep = keep;
    }

    /// A checkpoint at the last stored receipt, where the process that stores the steps holds the
    /// state itself (an archive's fold): `snapshot` is the publisher's snapshot there and `chain`
    /// its chain through it. Both streams' segments end first, synced, so the checkpoint names no
    /// record that is not on disk and the next record begins a segment. It is written whole or not
    /// at all (written aside, synced, renamed). Where the state is held by another process than
    /// the one storing, a checkpoint is written from the store instead ([`advance`]).
    pub fn checkpoint(&mut self, chain: &[u8; 32], snapshot: &[u8]) -> io::Result<()> {
        let Some(cut) = self.next.checked_sub(1) else {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "a checkpoint before any stored receipt"));
        };
        self.ledger.close()?;
        self.market.close()?;
        let mark = Mark {
            cut,
            through: self.next,
            chain: *chain,
            ledger: self.ledger.chain,
            market: self.market.chain,
        };
        let mut bytes = Vec::new();
        mark.encode(&mut bytes);
        write_whole(&self.dir, &format!("checkpoint_{cut:020}.snap"), &[&bytes, snapshot], checkpoints, cut, self.keep, true)
    }

    /// Go on storing at receipt `resumes`, after a stop that left the receipts from the store's
    /// end to `resumes − 1` unstored (capture's applier, when the store fell too far behind the
    /// fold): the gap is marked ([`Gap`]), and each stream's next record begins a segment of its
    /// own, its links going on from the record before the gap. A reader of the steps stops at the
    /// gap by name; a restart and the checkpointer fold the tape across it.
    pub fn resume_after_gap(&mut self, resumes: u64) -> io::Result<()> {
        let Some(after) = self.next.checked_sub(1) else {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "a store resumes only after a receipt it stored"));
        };
        if resumes <= self.next {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("a store at {} resumes past its end, not at {resumes}", self.next),
            ));
        }
        self.ledger.close()?;
        self.market.close()?;
        let mut bytes = Vec::new();
        resumes.encode(&mut bytes);
        write_whole(&self.dir, &format!("{GAP}_{after:020}.{GAP}"), &[&bytes], |_| Ok(Vec::new()), after, Keep::Every, false)?;
        self.next = resumes;
        Ok(())
    }

    /// A carried checkpoint at the last stored receipt: the fold's carried state there
    /// (`carried`, as [`crate::Fold::carried`] writes it), with the publisher's chain `chain` and
    /// each stream's chain through it, and not the view and market, which a restart rebuilds
    /// from the full checkpoint before it and the records stored since ([`restore`]). It is about
    /// a megabyte where a full checkpoint is gigabytes, so a store takes one often and a restart
    /// decodes only the tape after it, and a checkpointer builds a full checkpoint at it from the
    /// store ([`advance`]). The streams are flushed first, so the records it relies on are
    /// readable when it is; the older carried checkpoints are removed once it is in place, unless
    /// the store keeps every one ([`Keep::Every`]).
    pub fn carry(&mut self, chain: &[u8; 32], carried: &[u8]) -> io::Result<()> {
        self.carry_through(chain, carried, self.next)
    }

    /// Carry at the last stored step after the publisher passed the remaining receipts
    /// before `through` without a step. The checkpoint still resumes at the step.
    pub fn carry_through(&mut self, chain: &[u8; 32], carried: &[u8], through: u64) -> io::Result<()> {
        if through < self.next {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "carry frontier precedes the stored step"));
        }
        let Some(cut) = self.next.checked_sub(1) else {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "a carried checkpoint before any stored receipt"));
        };
        self.flush()?;
        let mark = Mark {
            cut,
            through,
            chain: *chain,
            ledger: self.ledger.chain,
            market: self.market.chain,
        };
        let mut bytes = Vec::new();
        mark.encode(&mut bytes);
        write_whole(&self.dir, &format!("carried_{cut:020}.state"), &[&bytes, carried], carried_checkpoints, cut, self.keep, false)
    }

    /// Flush both streams' open segments to the operating system.
    pub fn flush(&mut self) -> io::Result<()> {
        self.ledger.flush()?;
        self.market.flush()
    }
}

/// What a store keeps of the files it writes over: its checkpoints and carried checkpoints.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Keep {
    /// The newest of each, and of the store's segments those a restart reads, from the one
    /// holding the newest checkpoint on.
    Newest,
    /// The newest `n` of each, and of the store's segments those from the one holding the oldest
    /// of those checkpoints on: a live tape's store, whose readers open a frontier another,
    /// slower store bounds, and take a minute to open it while newer checkpoints are written.
    Last(std::num::NonZeroU16),
    /// The newest `n` checkpoints and carried checkpoints, while retaining every ledger and market
    /// step segment from receipt 0 without writing [`PRUNED`]: keeps View snapshot disk bounded
    /// while letting cold or shadow catalog rebuilds stream compact stored steps from cut 0.
    SnapshotsAndAllSteps(std::num::NonZeroU16),
    /// Every one, so a reader starts at any of them ([`resume_at`]): an archived tape's store,
    /// read in shards.
    Every,
}

impl Keep {
    /// How many of each the store keeps, where it keeps a number of them.
    fn kept(self) -> Option<usize> {
        match self {
            Keep::Newest => Some(1),
            Keep::Last(n) | Keep::SnapshotsAndAllSteps(n) => Some(usize::from(n.get())),
            Keep::Every => None,
        }
    }

    /// Whether pruning older checkpoints also prunes earlier stream segments and marks [`PRUNED`].
    fn prunes_steps(self) -> bool {
        match self {
            Keep::Newest | Keep::Last(_) => true,
            Keep::SnapshotsAndAllSteps(_) | Keep::Every => false,
        }
    }
}

/// The oldest checkpoint a store keeping a number of them ([`Keep::kept`]) still holds once the
/// one at `cut` is written: its segments from the one holding that checkpoint on are kept.
fn oldest_kept(dir: &Path, keep: Keep, cut: u64) -> io::Result<Option<u64>> {
    if !keep.prunes_steps() {
        return Ok(None);
    }
    let Some(kept) = keep.kept() else { return Ok(None) };
    let held = checkpoints(dir)?;
    let pinned = pinned_meaning_checkpoint(dir, &held);
    let oldest = held
        .iter()
        .rev()
        .take(kept)
        .next_back()
        .map(|(at, _)| match pinned {
            Some(pin) => (*at).min(cut).min(pin),
            None => (*at).min(cut),
        });
    oldest.map(Some).ok_or_else(|| invalid(format!("{} holds no checkpoint after writing one at {cut}", dir.display())))
}

// classified(estimated_band): 0536Z's store held 30,088,726 receipts in 11 GB, about 370 bytes a step stored, so 4,096 steps queued are megabytes beside a state of gigabytes, and let the ledger replica run ahead of the lane across a burst of book frames
/// How many steps the checkpointer's market lane may be behind its ledger replica.
const LANE_QUEUE: usize = 4096;

/// A checkpoint [`advance`] wrote: the receipt it is at, and how many stored receipts it applied
/// to reach it from the checkpoint before it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Advanced {
    pub cut: u64,
    pub applied: u64,
}

/// Write the store `dir`'s next full checkpoints from the store alone, in a process of its own,
/// its fold reading governing bodies from `blobs`. A full checkpoint is a function of the store:
/// the newest checkpoint before it (or the empty state, where there is none), the records stored
/// after that one, and the carried checkpoint written at the receipt ([`Store::carry`]), which
/// holds the fold's carried state there. So the process that writes the store holds one copy of
/// the state, and the copy a checkpoint is encoded from is held here, only while it is built.
///
/// A checkpoint is written at each carried checkpoint at least `every` receipts past the one
/// before it, or under [`Keep::Newest`] at the newest carried checkpoint alone, once that is
/// `every` past the newest full one. The records after the newest full checkpoint are read in
/// order, each receipt's ledger and market records merged into its whole step and linked into
/// the publisher's chain ([`Steps`]); a replica applies their ledger halves and a market lane on
/// a thread of its own their market halves, as the publisher's state is split. At a carried
/// checkpoint the publisher's chain and each stream's chain must be the ones it names, and the
/// segments holding its records are synced before the checkpoint is written, so a checkpoint
/// never names a record the disk does not hold. Each is passed to `each` as it is written, and
/// they come back, oldest first; none when none is due.
///
/// It goes on while a checkpoint is due: the store's writer goes on storing while one is built,
/// so once it is written the carried checkpoints are listed again from it, and the next due is
/// built from the state as it stands, with nothing read twice. A store whose writer stores
/// faster than this applies keeps it running; it exits once its checkpoint is the newest due.
/// So the spacing of a live store's checkpoints is one build's, and not a build's plus the
/// reading of the checkpoint before it plus the wait for the next run.
///
/// The bytes are those the publisher's own snapshot at the receipt would be ([`snapshot_with`]).
/// A store's writer may go on storing meanwhile: the records read are those the carried
/// checkpoint names, written before it, and a market record cut off past them is not yet whole.
/// One checkpointer runs on a store at a time; one stopped while it wrote leaves its unfinished
/// file aside, and the next removes it.
pub fn advance(
    dir: &Path,
    blobs: Option<BlobStore>,
    every: NonZeroU64,
    keep: Keep,
    each: &mut dyn FnMut(&Advanced),
) -> Result<Vec<Advanced>, RestoreError> {
    restorable(dir)?;
    // A checkpoint a checkpointer stopped while writing was never renamed into the store; its
    // bytes go. The store's writer writes its carried checkpoints through the same directory,
    // so nothing else of it is touched.
    for (_, path) in marked(&dir.join(WRITING), "checkpoint", "snap")? {
        fs::remove_file(&path)?;
    }
    // Past a gap the store holds no steps to build on: the first checkpoint past it is built by
    // folding the tape across it ([`cross_gap`]), and what is due after that is built from the
    // store as before.
    let mut written = Vec::new();
    while let Some(built) = cross_gap(dir, blobs.clone(), keep)? {
        each(&built);
        written.push(built);
    }
    let base = match checkpoints(dir)?.pop() {
        Some((_, path)) => Some(read_checkpoint(&path)?),
        None => None,
    };
    let from = base.as_ref().map(|(checkpoint, _, _)| &checkpoint.mark);
    let Some(batch) = due_read(dir, from, every.get(), keep)? else { return Ok(written) };

    let (mark, mut replica) = match base {
        Some((checkpoint, file, at)) => {
            let mut publisher = Publisher::resume(&file[at..], blobs.clone())?;
            drop(file);
            let folded = std::mem::take(publisher.fold_mut().folded_mut());
            (Some(checkpoint.mark.clone()), Replica::at(folded, blobs, checkpoint.mark.cut + 1, checkpoint.mark.chain))
        }
        None => {
            let (_, file, at) = &batch.first;
            let mut fold = Fold::start_from_carried(&file[*at..], blobs.clone())?;
            let folded = std::mem::take(fold.folded_mut());
            (None, Replica::at(folded, blobs, 0, [0; 32]))
        }
    };
    let mut steps = Steps::after(dir, mark.as_ref())?;
    let lane = Arc::new(MarketLane::new(replica.take_market(), replica.view(), replica.next()));
    let (to_lane, taken) = mpsc::sync_channel::<Arc<Step>>(LANE_QUEUE);
    let applying = Arc::clone(&lane);
    let thread = thread::Builder::new().name("ops-advance-market".to_owned()).spawn(move || {
        for step in taken {
            applying.apply(&step.transition);
        }
        applying.end();
    })?;
    let mut next = Some(batch);
    let mut walked = Ok(());
    while let Some(due) = next.take() {
        let stands = match advance_to(dir, keep, &mut steps, &mut replica, &lane, &to_lane, due, each) {
            Ok((built, stands)) => {
                written.extend(built);
                stands
            }
            Err(err) => {
                walked = Err(err);
                break;
            }
        };
        // The store's writer went on while these were built, into records and segments the
        // reader had not seen when it opened: what is due since is built on from the state here,
        // at the last checkpoint written, with the reader opened again at its mark.
        match due_read(dir, Some(&stands), every.get(), keep) {
            Ok(Some(due)) => match Steps::after(dir, Some(&stands)) {
                Ok(reopened) => {
                    steps = reopened;
                    next = Some(due);
                }
                Err(err) => walked = Err(err),
            },
            Ok(None) => {}
            Err(err) => walked = Err(err),
        }
    }
    drop(to_lane);
    if thread.join().is_err() {
        return Err(RestoreError::Diverged("the checkpointer's market lane panicked".to_owned()));
    }
    walked.map(|()| written)
}

/// The tape a store belongs to: a store is kept under `<tape>/ops/<identity>/` (a plane's one level
/// further down, [`plane_dir`]), so its tape is the directory that holds its `ops`.
fn tape_dir_of(dir: &Path) -> Option<&Path> {
    dir.ancestors()
        .find(|ancestor| ancestor.file_name().is_some_and(|name| name == DIR))
        .and_then(Path::parent)
}

/// Build a full checkpoint past the store's first gap after its newest checkpoint, at the first
/// carried checkpoint past the gap: from the state a restart takes before the gap ([`restore_dir`],
/// which stops there, or the tape's start where there is no checkpoint), the tape is folded
/// through the carried checkpoint's receipt, and the publisher's chain there must be the one it
/// names. The checkpoint holds the fold's view and market there with the carried checkpoint's
/// carried state, as every checkpoint built from the store does. `None` when the store has no gap
/// after its newest checkpoint, or no carried checkpoint past it yet.
fn cross_gap(dir: &Path, blobs: Option<BlobStore>, keep: Keep) -> Result<Option<Advanced>, RestoreError> {
    let base = checkpoints(dir)?.pop().map(|(cut, _)| cut);
    let Some(gap) = gaps(dir)?.into_iter().find(|gap| base.is_none_or(|base| gap.after >= base)) else {
        return Ok(None);
    };
    let Some((cut, path)) = carried_checkpoints(dir)?.into_iter().find(|(cut, _)| *cut >= gap.resumes) else {
        return Ok(None);
    };
    let tape = tape_dir_of(dir).ok_or_else(|| {
        RestoreError::Diverged(format!(
            "{} has a gap from {} to {} and is under no tape's {DIR} to fold it from",
            dir.display(),
            gap.after + 1,
            gap.resumes - 1
        ))
    })?;
    let (light, bytes, at) = read_checkpoint(&path)?;
    let mut publisher = match restore_dir(dir, blobs.clone(), u64::MAX, |next| begins_run(tape, next))? {
        Some(restored) => restored.publisher,
        None => Publisher::new(Fold::start_from_carried(&bytes[at..], blobs)?),
    };
    let folded_from = publisher.taken();
    let mut reader = tape::store::TapeReader::open_at(tape, tape::record::Seq(folded_from))?;
    while publisher.taken() <= cut {
        let Some(env) = reader.read_next()? else {
            return Err(RestoreError::Diverged(format!(
                "{} ends at {} before {cut}, the carried checkpoint past the gap from {} to {}",
                tape.display(),
                publisher.taken(),
                gap.after + 1,
                gap.resumes - 1
            )));
        };
        publisher.take(&env)?;
    }
    let stands = Mark {
        cut,
        through: light.mark.through,
        chain: publisher.chain(),
        ledger: light.mark.ledger,
        market: light.mark.market,
    };
    if stands.chain != light.mark.chain {
        return Err(RestoreError::Diverged(format!(
            "the tape folded across the gap from {} to {} does not reach the chain {} names",
            gap.after + 1,
            gap.resumes - 1,
            light.path.display()
        )));
    }
    let folded = publisher.fold().folded();
    let mut market = Vec::new();
    folded.market.encode(&mut market);
    let snapshot = snapshot_with(cut + 1, &stands.chain, &folded.view, &market, &bytes[at..]);
    drop(bytes);
    sync_segments(dir, cut)?;
    let mut head = Vec::new();
    stands.encode(&mut head);
    write_whole(dir, &format!("checkpoint_{cut:020}.snap"), &[&head, &snapshot], checkpoints, cut, keep, true)?;
    if let Some(oldest) = oldest_kept(dir, keep, cut)? {
        prune_before(dir, oldest)?;
    }
    Ok(Some(Advanced {
        cut,
        applied: cut + 1 - folded_from,
    }))
}

/// The first due carry and the remaining candidates in receipt order.
struct Due {
    carried: Vec<(u64, PathBuf)>,
    first: (Checkpoint, Vec<u8>, usize),
    every: u64,
}

fn distance(through: u64, previous: u64) -> Result<u64, RestoreError> {
    through.checked_sub(previous).ok_or_else(|| RestoreError::Diverged(format!(
        "carried frontier regressed from {previous} to {through}"
    )))
}

/// A sparse carry's filename identifies the step to resume, while its mark proves how
/// many receipts the publisher has covered. Schedule both retention modes by that proof.
fn due_read(dir: &Path, from: Option<&Mark>, every: u64, keep: Keep) -> Result<Option<Due>, RestoreError> {
    let previous = match from {
        Some(mark) => mark.through,
        None => 0,
    };
    for attempt in 0..2 {
        let mut carried = carried_checkpoints(dir)?;
        if keep.kept().is_some() {
            carried = carried.pop().into_iter().collect();
        }
        let mut retry = false;
        for (index, (cut, path)) in carried.iter().enumerate() {
            if from.is_some_and(|last| *cut <= last.cut) {
                continue;
            }
            let first = match read_checkpoint(path) {
                Ok(read) => read,
                // A live writer can replace the newest carry between listing and reading.
                Err(err) if attempt == 0 && err.kind() == io::ErrorKind::NotFound => {
                    retry = true;
                    break;
                }
                Err(err) => return Err(err.into()),
            };
            if distance(first.0.mark.through, previous)? >= every {
                return Ok(Some(Due { carried: carried.split_off(index), first, every }));
            }
        }
        if !retry {
            break;
        }
    }
    Ok(None)
}

/// [`advance`]'s walk: apply the stored steps through each carried checkpoint due, and write a
/// checkpoint there. The checkpoints written come back with the mark of the last.
#[allow(clippy::too_many_arguments)]
fn advance_to(
    dir: &Path,
    keep: Keep,
    steps: &mut Steps,
    replica: &mut Replica,
    lane: &MarketLane,
    to_lane: &mpsc::SyncSender<Arc<Step>>,
    due: Due,
    each: &mut dyn FnMut(&Advanced),
) -> Result<(Vec<Advanced>, Mark), RestoreError> {
    let Due { carried, first, every } = due;
    let mut written = Vec::new();
    let mut last: Option<Mark> = None;
    let mut read = Some(first);
    for (cut, path) in carried {
        let (light, bytes, at) = match read.take() {
            Some(read) => read,
            None => read_checkpoint(&path)?,
        };
        if let Some(mark) = &last {
            if distance(light.mark.through, mark.through)? < every {
                continue;
            }
        }
        let mut applied = 0u64;
        while replica.next() <= cut {
            let Some(published) = steps.next_step()? else {
                let why = match steps.ended() {
                    Some(why) => why.to_owned(),
                    None => "its end".to_owned(),
                };
                return Err(RestoreError::Diverged(format!(
                    "the store stops before {}, its carried checkpoint's receipt: {why}",
                    light.path.display()
                )));
            };
            let step = Arc::new(published.step);
            let at_cut = step.transition.cut;
            replica
                .advance(&step)
                .map_err(|diverged| RestoreError::Diverged(format!("record {at_cut}: {diverged:?}")))?;
            to_lane
                .send(Arc::clone(&step))
                .map_err(|_| RestoreError::Diverged(format!("the checkpointer's market lane stopped before {at_cut}")))?;
            applied += 1;
        }
        let stands = Mark {
            cut: replica.next().wrapping_sub(1),
            through: light.mark.through,
            chain: steps.chain,
            ledger: steps.ledger_chain,
            market: steps.market_chain,
        };
        if stands != light.mark {
            return Err(RestoreError::Diverged(format!(
                "the store's records through {} are not the ones {} names",
                stands.cut,
                light.path.display()
            )));
        }
        let market = lane.encode_through(cut + 1).map_err(|next| {
            RestoreError::Diverged(format!("the checkpointer's market lane ended at {next}, before {}", cut + 1))
        })?;
        let snapshot = snapshot_with(cut + 1, &stands.chain, replica.view(), &market, &bytes[at..]);
        drop(bytes);
        sync_segments(dir, cut)?;
        let mut head = Vec::new();
        stands.encode(&mut head);
        write_whole(dir, &format!("checkpoint_{cut:020}.snap"), &[&head, &snapshot], checkpoints, cut, keep, true)?;
        if let Some(oldest) = oldest_kept(dir, keep, cut)? {
            prune_before(dir, oldest)?;
        }
        let built = Advanced { cut, applied };
        each(&built);
        written.push(built);
        last = Some(stands);
    }
    match last {
        Some(stands) => Ok((written, stands)),
        None => Err(RestoreError::Diverged("no carried checkpoint was due".to_owned())),
    }
}

/// Keep the two stream predecessors of a recovering replica and their
/// successors readable across checkpoint rotation. The ledger segment's
/// first receipt is a common lower bound, even for a sparse market stream.
pub struct ReadAnchor {
    _segment: fs::File,
}

impl ReadAnchor {
    /// Hold the segment containing the last applied step. If it is already
    /// gone, protect the first retained link while the tape bridges to it.
    pub fn hold(dir: &Path, next: u64) -> io::Result<Option<Self>> {
        use std::os::unix::fs::MetadataExt;
        loop {
            let segments = Stream::segments(dir, "ledger")?;
            let Some((_, path)) = segments.iter().rev().find(|(first, _)| *first < next)
                .or_else(|| segments.first()) else { return Ok(None) };
            let file = match fs::File::open(path) {
                Ok(file) => file,
                Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
                Err(e) => return Err(e),
            };
            file.lock_shared()?;
            // The pruner may have unlinked the file between open and lock.
            // A lock on an unlinked inode would protect nothing.
            let named = match fs::metadata(path) {
                Ok(named) => named,
                Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
                Err(e) => return Err(e),
            };
            let opened = file.metadata()?;
            if (named.dev(), named.ino()) == (opened.dev(), opened.ino()) {
                return Ok(Some(Self { _segment: file }));
            }
        }
    }
}

/// Remove only the prefix before both the newest checkpoint and the
/// earliest active reader. A checkpoint writer never waits on a reader.
/// Keep the market predecessor and gap markers for that same prefix.
fn prune_before(dir: &Path, cut: u64) -> io::Result<()> {
    let ledger = Stream::segments(dir, "ledger")?;
    let Some(holding) = ledger.iter().rposition(|(first, _)| *first <= cut) else {
        return Ok(());
    };
    let mut removed = false;
    let mut remove_segment = |path: &Path| -> io::Result<()> {
        if !removed && !pruned(dir) {
            write_whole(dir, PRUNED, &[], |_| Ok(Vec::new()), cut, Keep::Every, false)?;
        }
        fs::remove_file(path)?;
        removed = true;
        Ok(())
    };
    let mut before = cut;
    let mut boundary = None;
    for (index, (first, path)) in ledger.iter().take(holding + 1).enumerate() {
        let file = fs::File::open(path)?;
        match file.try_lock() {
            Ok(()) if index == holding => {
                // Exclude a reader opening this segment until the paired
                // market stream and the gap markers have been pruned.
                boundary = Some(file);
            }
            Ok(()) => remove_segment(path)?,
            Err(fs::TryLockError::WouldBlock) => {
                before = *first;
                break;
            }
            Err(fs::TryLockError::Error(err)) => return Err(err),
        }
    }
    let market = Stream::segments(dir, "market")?;
    if let Some(holding) = market.iter().rposition(|(first, _)| *first <= before) {
        for (_, path) in market.iter().take(holding) {
            remove_segment(path)?;
        }
    }
    for (after, path) in marked(dir, GAP, GAP)? {
        if after < before {
            fs::remove_file(path)?;
            removed = true;
        }
    }
    drop(boundary);
    if removed {
        sync_parent_dir(&dir.join(PRUNED))?;
    }
    Ok(())
}

/// Sync the segment of each stream of the store `dir` that holds receipt `cut`: the segments
/// before it were synced as they were ended, and the one holding it may still be open.
fn sync_segments(dir: &Path, cut: u64) -> io::Result<()> {
    for name in ["ledger", "market"] {
        let segments = Stream::segments(dir, name)?;
        if let Some((_, path)) = segments.iter().rev().find(|(first, _)| *first <= cut) {
            fs::File::open(path)?.sync_all()?;
        }
    }
    Ok(())
}

/// A publisher resumed at a checkpoint of a store, and the store's steps after it.
pub struct Resumed {
    pub publisher: Publisher,
    /// The receipt the checkpoint is at.
    pub cut: u64,
    /// The store's steps after the checkpoint, checked against it.
    pub steps: Steps,
}

/// The newest checkpoint of the store `dir` at or before receipt `at`, its fold reading governing
/// bodies from `blobs`, with the store's steps after it; `None` when the store has none there.
/// Nothing stored after the checkpoint is applied: a reader of an archived tape's history in
/// shards ([`Keep::Every`]) starts each shard here and folds its own span. The publisher's fold
/// holds the session the checkpoint states, which the steps after it do not carry.
pub fn resume_at(dir: &Path, blobs: Option<BlobStore>, at: u64) -> Result<Option<Resumed>, RestoreError> {
    restorable(dir)?;
    let Some((_, path)) = checkpoints(dir)?.into_iter().rev().find(|(cut, _)| *cut <= at) else {
        return Ok(None);
    };
    let (checkpoint, file, snapshot_at) = read_checkpoint(&path)?;
    let publisher = Publisher::resume(&file[snapshot_at..], blobs)?;
    drop(file);
    let steps = Steps::after(dir, Some(&checkpoint.mark))?;
    Ok(Some(Resumed {
        publisher,
        cut: checkpoint.mark.cut,
        steps,
    }))
}

/// The publisher's history through a receipt a consumer names, opened from a store: the replica,
/// whose chain there is [`Replica::chain`], and the store's steps after it, to read on from.
pub struct Opened {
    pub replica: Replica,
    /// The receipt of the checkpoint it was opened from: the store's newest at or before the one
    /// named.
    pub checkpoint: u64,
    /// The store's steps after the receipt named, each linked to the replica's chain as it is read.
    pub steps: Steps,
    /// Every link of the history opened, from the checkpoint through the receipt named: the
    /// exclusive receipt after each step and the publisher's chain through it, ascending. A
    /// reader that resolves the other plane's references to this one ([`crate::bus::join`]) reads
    /// them here.
    pub links: Vec<(u64, [u8; 32])>,
}

/// The publisher's history through receipt `at`, from the store `dir`: its newest checkpoint at or
/// before `at`, whose fold reads governing bodies from `blobs`, carried through the store's steps
/// to `at`, with the store's steps after it. A consumer that keeps a state of its own beside the
/// publisher's (what it learned from the steps through `at`) names the publisher's chain it
/// recorded there as `paired`, and the two are one history only where the store's chain through
/// `at` is that chain: any other is refused by name, never opened. `None` where the store holds no
/// checkpoint at or before `at`. The store must hold the step at `at` itself; a receipt past its
/// end, where a store stopped behind leaves one, is refused, so the caller opens at an earlier
/// receipt or elsewhere.
pub fn open_at(dir: &Path, blobs: Option<BlobStore>, at: u64, paired: Option<&[u8; 32]>) -> Result<Option<Opened>, RestoreError> {
    open_visiting(dir, blobs, at, paired, |_, _| Ok(()))
}

/// [`open_at`], handing each step carried after the checkpoint, with the replica it reached, to
/// `visit`. A reader that keeps a state of its own from the steps (custody attribution) keeps it
/// across the same steps the replica takes; its refusal stops the opening by name.
fn open_visiting(
    dir: &Path,
    blobs: Option<BlobStore>,
    at: u64,
    paired: Option<&[u8; 32]>,
    mut visit: impl FnMut(&Replica, &Applied) -> Result<(), String>,
) -> Result<Option<Opened>, RestoreError> {
    let Some(Resumed { publisher, cut: checkpoint, mut steps }) = resume_at(dir, blobs.clone(), at)? else {
        return Ok(None);
    };
    let mut links = vec![(checkpoint + 1, steps.chain())];
    let mut replica = Replica::at(publisher.into_folded(), blobs, checkpoint + 1, steps.chain());
    while replica.next() <= at {
        let wanted = replica.next();
        let applied = match steps.next_applied(&mut replica) {
            Ok(Some(applied)) => applied,
            Ok(None) => {
                let why = match steps.ended() {
                    Some(why) => why.to_owned(),
                    None => "its end".to_owned(),
                };
                return Err(RestoreError::Short(format!(
                    "{} holds no step at receipt {wanted}, short of {at}: {why}",
                    dir.display()
                )));
            }
            Err(StepsError::Io(err)) => return Err(RestoreError::Io(err)),
            Err(other) => return Err(RestoreError::Diverged(format!("{}: {other}", dir.display()))),
        };
        let cut = applied.outcome.cut;
        if cut > at {
            return Err(RestoreError::Diverged(format!(
                "{} holds no step at receipt {at}: its steps go from {} to {cut}",
                dir.display(),
                wanted - 1
            )));
        }
        links.push((cut + 1, applied.chain));
        visit(&replica, &applied)
            .map_err(|why| RestoreError::Diverged(format!("{} at receipt {cut}: {why}", dir.display())))?;
    }
    if let Some(paired) = paired {
        if replica.chain() != Some(*paired) {
            return Err(RestoreError::Diverged(format!(
                "{}'s chain through receipt {at} is not the one recorded there: the store and the consumer's state are two histories",
                dir.display()
            )));
        }
    }
    Ok(Some(Opened { replica, checkpoint, steps, links }))
}

/// The exclusive receipt frontier the store `dir` proves complete: its newest carried
/// checkpoint's, before which the publisher passed every receipt and stored every step it
/// published. A plane's last step can be far before it. `None` for a store with no carried
/// checkpoint.
pub fn covered(dir: &Path) -> Result<Option<u64>, RestoreError> {
    let Some((_, path)) = carried_checkpoints(dir)?.into_iter().last() else {
        return Ok(None);
    };
    let (checkpoint, _, _) = read_checkpoint(&path)?;
    Ok(Some(checkpoint.mark.through))
}

/// Whether the store `dir` holds a full checkpoint before `frontier` to open a replica from
/// ([`open_through`], [`open_at`]). A store that carries a frontier may hold none before it: at a
/// recording's start, before a checkpointer has built one from the carried mark ([`advance`]),
/// and in a store that keeps only its newest ([`Keep::Newest`]), whenever that one is past it.
pub fn opens_through(dir: &Path, frontier: u64) -> Result<bool, RestoreError> {
    Ok(checkpoints(dir)?.iter().any(|(cut, _)| *cut < frontier))
}

/// The publisher's history through every receipt before `frontier`, from the store `dir`: its
/// newest checkpoint before the frontier, carried through each stored step before it. Unlike
/// [`open_at`], no step need sit just before the frontier, so two sparse planes open at one
/// frontier each proves complete ([`covered`]), and the slower store cannot leave a step unread.
/// `None` where the store holds no checkpoint before the frontier. Each step carried after the
/// checkpoint goes to `visit` with the replica it reached ([`open_visiting`]).
pub fn open_through(
    dir: &Path,
    blobs: Option<BlobStore>,
    frontier: u64,
    mut visit: impl FnMut(&Replica, &Applied) -> Result<(), String>,
) -> Result<Option<Opened>, RestoreError> {
    let Some(at) = frontier.checked_sub(1) else {
        return Ok(None);
    };
    let Some(Resumed { publisher, cut: checkpoint, mut steps }) = resume_at(dir, blobs.clone(), at)? else {
        return Ok(None);
    };
    let mut links = vec![(checkpoint + 1, steps.chain())];
    let mut replica = Replica::at(publisher.into_folded(), blobs, checkpoint + 1, steps.chain());
    loop {
        let applied = match steps.next_applied_before(&mut replica, frontier) {
            Ok(Some(applied)) => applied,
            Ok(None) => break,
            Err(StepsError::Io(err)) => return Err(RestoreError::Io(err)),
            Err(other) => return Err(RestoreError::Diverged(format!("{}: {other}", dir.display()))),
        };
        let cut = applied.outcome.cut;
        links.push((cut + 1, applied.chain));
        visit(&replica, &applied)
            .map_err(|why| RestoreError::Diverged(format!("{} at receipt {cut}: {why}", dir.display())))?;
    }
    Ok(Some(Opened { replica, checkpoint, steps, links }))
}

/// The receipt of the last whole record of the store `dir`'s ledger stream: one less than the
/// receipts it holds. `None` for a store that holds none.
fn stored_end(dir: &Path) -> io::Result<Option<u64>> {
    let mut records = Records::open_from(dir, "ledger", u64::MAX)?;
    let mut last = None;
    while let Some((bytes, _)) = records.next_record()? {
        last = Some(ledger_cut(&bytes).map_err(|err| invalid(format!("a ledger record: {err}")))?);
    }
    Ok(last)
}

/// Why reading a store's steps into a replica stopped.
#[derive(Debug)]
pub enum StepsError {
    Io(io::Error),
    /// The replica could not apply the step at `cut`.
    Diverged { cut: u64, diverged: Diverged },
    /// The store's step at `cut` is not linked to the history the replica holds: the store's chain
    /// through the step before is not the replica's ([`Replica::chain`]).
    Unlinked { cut: u64 },
}

impl std::fmt::Display for StepsError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            StepsError::Io(err) => write!(f, "reading the store: {err}"),
            StepsError::Diverged { cut, diverged } => write!(f, "applying the step at {cut}: {diverged:?}"),
            StepsError::Unlinked { cut } => {
                write!(f, "the store's step at {cut} does not continue the replica's history: its chain before it is another")
            }
        }
    }
}

impl std::error::Error for StepsError {}

impl From<io::Error> for StepsError {
    fn from(err: io::Error) -> Self {
        StepsError::Io(err)
    }
}

/// A tape's steps as [`Steps::open`] finds them.
pub struct Found {
    /// From the store it reads, if any.
    pub steps: Option<Steps>,
    /// Every store passed over, with why.
    pub passed: Vec<(PathBuf, String)>,
}

/// The published steps of one tape, read back from its store in order from its first receipt:
/// each receipt's step whole, its ledger and market ops in their places, with the publisher's
/// chain through it. Each step's bytes are linked into the publisher's chain as the publisher
/// linked them, so a step read is the step published; reading stops at the first that is not, or
/// at a record that is not whole or whose link does not hold, and says why ([`Self::ended`]).
pub struct Steps {
    dir: PathBuf,
    ledger: LedgerReader,
    /// One ledger record read ahead while checking a frontier bound (`next_applied_before`).
    peeked_ledger: Option<(Entry, [u8; 32])>,
    market: MarketReader,
    /// The next market record, read ahead of the ledger record it belongs to, with the market
    /// stream's chain through it.
    pending: Option<(MarketEntry, [u8; 32])>,
    market_done: bool,
    /// Why the market stream's records ended before its end, where they did: a record cut off
    /// there, in a store still being written, is one not yet whole.
    market_stopped: Option<String>,
    /// The publisher's chain through the last step read.
    chain: [u8; 32],
    /// The ledger stream's chain through the last step read.
    ledger_chain: [u8; 32],
    /// The market stream's chain through its last record merged into a step read.
    market_chain: [u8; 32],
    /// The fold's count after the last step read, as the store holds it.
    count: Option<Counted>,
    bytes: Vec<u8>,
    ended: Option<String>,
    /// The store's gaps: a step after one is refused with the gap named.
    gaps: Vec<Gap>,
}

impl Steps {
    /// The steps of the store `dir`, which must be written in forms this build reads.
    pub fn open_store(dir: &Path) -> io::Result<Steps> {
        Ok(Steps {
            dir: dir.to_path_buf(),
            ledger: LedgerReader::open(dir)?,
            peeked_ledger: None,
            market: MarketReader::open(dir)?,
            pending: None,
            market_done: false,
            market_stopped: None,
            chain: [0; 32],
            ledger_chain: [0; 32],
            market_chain: [0; 32],
            count: None,
            bytes: Vec::new(),
            ended: None,
            gaps: gaps(dir)?,
        })
    }

    /// The steps of the store `dir` from receipt `next` on, for a reader that holds the state
    /// through `next − 1` with the publisher's chain `chain` there: a follower the ring went past,
    /// resuming from the store instead of folding the tape again. The ledger record at `next − 1`
    /// must state `chain`, so a store that does not continue the reader's state is refused by
    /// name, and every step after it is linked into the chain as [`Self::next_step`] reads it.
    /// Each stream is read from the segment holding `next − 1`; where that is not the stream's
    /// first, its own links begin at the first record read, and the publisher's chain anchors
    /// the whole. From receipt 0 it is [`Self::open_store`], with the chain the tape starts at.
    pub fn open_from(dir: &Path, next: u64, chain: [u8; 32]) -> io::Result<Steps> {
        let Some(through) = next.checked_sub(1) else {
            if chain != [0; 32] {
                return Err(invalid("a chain stated before the tape's first receipt".to_owned()));
            }
            return Steps::open_store(dir);
        };
        let mut ledger = LedgerReader::open_from(dir, through)?;
        let ledger_chain = loop {
            let Some((entry, ledger_chain)) = ledger.next_entry()? else {
                let why = match ledger.ended() {
                    Some(why) => why.to_owned(),
                    None => "its end".to_owned(),
                };
                return Err(invalid(format!(
                    "{} holds no record of receipt {through}, where the reader stands: {why}",
                    dir.display()
                )));
            };
            let cut = entry.step.transition.cut;
            if cut < through {
                continue;
            }
            if cut > through {
                return Err(invalid(format!(
                    "{} holds no record of receipt {through}, where the reader stands: its records begin at {cut}",
                    dir.display()
                )));
            }
            if entry.chain != chain {
                return Err(invalid(format!(
                    "{}'s step at {through} is not the reader's: the store does not continue its state",
                    dir.display()
                )));
            }
            break ledger_chain;
        };
        let mut market = MarketReader::open_from(dir, through)?;
        let mut market_chain = [0; 32];
        let mut pending = None;
        let mut market_done = false;
        let mut market_stopped = None;
        loop {
            match market.next_entry()? {
                Some((entry, chain)) if entry.cut <= through => market_chain = chain,
                Some(read) => {
                    pending = Some(read);
                    break;
                }
                None => {
                    market_done = true;
                    market_stopped = market.ended().map(str::to_owned);
                    break;
                }
            }
        }
        Ok(Steps {
            dir: dir.to_path_buf(),
            ledger,
            peeked_ledger: None,
            market,
            pending,
            market_done,
            market_stopped,
            chain,
            ledger_chain,
            market_chain,
            count: None,
            bytes: Vec::new(),
            ended: None,
            gaps: gaps(dir)?,
        })
    }

    /// The steps of the store `dir` after the receipt `mark` is at (from its first receipt
    /// where there is no mark): each stream is read from the segment holding that receipt, and
    /// the publisher's chain and each stream's chain there must be the ones `mark` names, which
    /// anchors the links read after it.
    fn after(dir: &Path, mark: Option<&Mark>) -> Result<Steps, RestoreError> {
        let Some(mark) = mark else { return Ok(Steps::open_store(dir)?) };
        let mut ledger = LedgerReader::open_from(dir, mark.cut)?;
        loop {
            let Some((entry, chain)) = ledger.next_entry()? else {
                return Err(RestoreError::Diverged(format!("the ledger stream ends before its checkpoint {}", mark.cut)));
            };
            let cut = entry.step.transition.cut;
            if cut < mark.cut {
                continue;
            }
            if cut > mark.cut || chain != mark.ledger || entry.chain != mark.chain {
                return Err(RestoreError::Diverged(format!("the ledger stream's record {} is not the one its checkpoint names", mark.cut)));
            }
            break;
        }
        let mut market = MarketReader::open_from(dir, mark.cut)?;
        // With no market record at or before the mark, the stream's chain there is its start.
        let mut market_chain = [0; 32];
        let mut pending = None;
        let mut market_done = false;
        let mut market_stopped = None;
        loop {
            match market.next_entry()? {
                Some((entry, chain)) if entry.cut <= mark.cut => market_chain = chain,
                Some(read) => {
                    pending = Some(read);
                    break;
                }
                None => {
                    market_done = true;
                    market_stopped = market.ended().map(str::to_owned);
                    break;
                }
            }
        }
        if mark.market != market_chain {
            return Err(RestoreError::Diverged(format!("the market stream's chain at {} is not the one its checkpoint names", mark.cut)));
        }
        Ok(Steps {
            dir: dir.to_path_buf(),
            ledger,
            peeked_ledger: None,
            market,
            pending,
            market_done,
            market_stopped,
            chain: mark.chain,
            ledger_chain: mark.ledger,
            market_chain,
            count: None,
            bytes: Vec::new(),
            ended: None,
            gaps: gaps(dir)?,
        })
    }

    /// The steps of `tape_dir` from its store that holds the most receipts among those written in
    /// forms this build reads (a tape has one store for each build that folded it); `None` when it
    /// has none. Each store passed over comes back beside it, with why.
    pub fn open(tape_dir: &Path) -> io::Result<Found> {
        let own = stream_forms();
        let mut passed = Vec::new();
        let mut best: Option<(u64, PathBuf)> = None;
        for (dir, stated) in stores(tape_dir)? {
            let Some(stated) = stated else {
                passed.push((dir, "it states no forms".to_owned()));
                continue;
            };
            if pruned(&dir) {
                passed.push((dir, "it was pruned to what a restart reads, and holds no tape's whole history".to_owned()));
                continue;
            }
            if let Err(why) = own.reads_roots(&stated) {
                passed.push((dir, format!("it holds records in forms this build does not read: {why}")));
                continue;
            }
            let Some(end) = stored_end(&dir)? else {
                passed.push((dir, "it holds no receipt".to_owned()));
                continue;
            };
            match &best {
                Some((longest, _)) if *longest >= end => passed.push((dir, format!("another store holds more receipts than its {}", end + 1))),
                Some(_) | None => {
                    if let Some((longest, shorter)) = best.replace((end, dir)) {
                        passed.push((shorter, format!("another store holds more receipts than its {}", longest + 1)));
                    }
                }
            }
        }
        let steps = match best {
            Some((_, dir)) => Some(Steps::open_store(&dir)?),
            None => None,
        };
        Ok(Found { steps, passed })
    }

    /// The store being read.
    pub fn dir(&self) -> &Path {
        &self.dir
    }

    /// The ledger ran out of visible bytes. A gap or a failed market or
    /// publisher link is never exhaustion, even at the last step.
    pub fn at_visible_end(&self) -> bool {
        self.ledger.at_visible_end()
    }

    /// Why reading stopped before the store's end, if it did.
    pub fn ended(&self) -> Option<&str> {
        self.ended.as_deref()
    }

    /// The publisher's chain through the last step read, or through the receipt the steps were
    /// opened after where none has been read: what a replica holding the publisher's history to
    /// here has as its chain ([`Replica::chain`]).
    pub fn chain(&self) -> [u8; 32] {
        self.chain
    }

    /// The fold's count after the last step read, as the store holds it.
    pub fn count(&self) -> Option<&Counted> {
        self.count.as_ref()
    }

    fn stop(&mut self, why: String) -> io::Result<Option<Published>> {
        self.ended = Some(why);
        Ok(None)
    }

    /// The next published step, with the publisher's chain through it; `None` at the store's
    /// end or where reading stopped ([`Self::ended`]).
    pub fn next_step(&mut self) -> io::Result<Option<Published>> {
        if self.ended.is_some() {
            return Ok(None);
        }
        let read = match self.peeked_ledger.take() {
            Some(peeked) => Some(peeked),
            None => self.ledger.next_entry()?,
        };
        let Some((entry, ledger_chain)) = read else {
            if let Some(why) = self.ledger.ended() {
                let why = format!("the ledger stream: {why}");
                return self.stop(why);
            }
            return Ok(None);
        };
        let cut = entry.step.transition.cut;
        if self.pending.is_none() && !self.market_done {
            match self.market.next_entry()? {
                Some(read) => self.pending = Some(read),
                None => {
                    // The market records end here. A record cut off at the stream's end is one
                    // not yet whole in a store still being written; a step that needed it is
                    // not the step published, and fails its link below.
                    self.market_done = true;
                    self.market_stopped = self.market.ended().map(str::to_owned);
                }
            }
        }
        let mut market_chain = self.market_chain;
        let market = match self.pending.take() {
            Some((market, chain)) if market.cut == cut => {
                market_chain = chain;
                Some(market.ops)
            }
            Some((market, _)) if market.cut < cut => {
                let why = format!("a market record at {} with no ledger record", market.cut);
                return self.stop(why);
            }
            Some(read) => {
                self.pending = Some(read);
                None
            }
            None => None,
        };
        let Entry { mut step, places, chain, count } = entry;
        step.transition.ops = match merge(&places, std::mem::take(&mut step.transition.ops), market) {
            Ok(ops) => ops,
            Err(why) => return self.stop(format!("the record at {cut}: {why}")),
        };
        self.bytes.clear();
        step.encode(&mut self.bytes);
        let linked = link(&self.chain, &self.bytes);
        if linked != chain {
            if let Some(gap) = self.gaps.iter().find(|gap| gap.resumes == cut) {
                let why = format!(
                    "the store holds no step from {} to {}: it resumed at {cut} after a stop, and the tape alone holds them",
                    gap.after + 1,
                    cut - 1
                );
                return self.stop(why);
            }
            let why = match &self.market_stopped {
                Some(stopped) => format!(
                    "the step at {cut} is not the one the publisher published there (the market stream's records end before it: {stopped})"
                ),
                None => format!("the step at {cut} is not the one the publisher published there"),
            };
            return self.stop(why);
        }
        self.chain = chain;
        self.ledger_chain = ledger_chain;
        self.market_chain = market_chain;
        self.count = Some(count);
        Ok(Some(Published { step, chain }))
    }

    /// The next published step applied to `replica`, as a follower of the ring applies it. Where a
    /// chain states the replica's history ([`Replica::chain`]), the step must be linked to it: the
    /// store's chain through the step before is the replica's, and the replica's chain moves to
    /// the step's.
    pub fn next_applied(&mut self, replica: &mut Replica) -> Result<Option<Applied>, StepsError> {
        let before = self.chain;
        let Some(Published { step, chain }) = self.next_step()? else { return Ok(None) };
        let cut = step.cut();
        let held = replica.chain();
        if held.is_some_and(|held| held != before) {
            return Err(StepsError::Unlinked { cut });
        }
        let outcome = replica
            .apply(&step)
            .map_err(|diverged| StepsError::Diverged { cut, diverged })?;
        if held.is_some() {
            replica.linked(chain);
        }
        Ok(Some(Applied { receipt: step.receipt, outcome, chain }))
    }

    fn next_applied_before(
        &mut self,
        replica: &mut Replica,
        frontier: u64,
    ) -> Result<Option<Applied>, StepsError> {
        if self.ended.is_some() {
            return Ok(None);
        }
        if self.peeked_ledger.is_none() {
            match self.ledger.next_entry()? {
                Some(read) => self.peeked_ledger = Some(read),
                None => {
                    if let Some(why) = self.ledger.ended() {
                        let why = format!("the ledger stream: {why}");
                        let _ = self.stop(why)?;
                    }
                    return Ok(None);
                }
            }
        }
        if self.peeked_ledger.as_ref().is_some_and(|(entry, _)| entry.step.transition.cut >= frontier) {
            return Ok(None);
        }
        self.next_applied(replica)
    }
}

/// A checkpoint of a store: the receipt it is at, and where to read it.
struct Checkpoint {
    mark: Mark,
    path: PathBuf,
}

fn checkpoints(dir: &Path) -> io::Result<Vec<(u64, PathBuf)>> {
    marked(dir, "checkpoint", "snap")
}

/// The store's carried checkpoints ([`Store::carry`]), oldest first.
fn carried_checkpoints(dir: &Path) -> io::Result<Vec<(u64, PathBuf)>> {
    marked(dir, "carried", "state")
}

/// The files of `dir` named `<kind>_<receipt>.<extension>`, by receipt, oldest first.
fn marked(dir: &Path, kind: &str, extension: &str) -> io::Result<Vec<(u64, PathBuf)>> {
    let mut found = Vec::new();
    if !dir.is_dir() {
        return Ok(found);
    }
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        let Some(file) = path.file_name().and_then(|f| f.to_str()) else { continue };
        let Some((named, rest)) = file.split_once('_') else { continue };
        let Some((cut, ext)) = rest.split_once('.') else { continue };
        if named != kind || ext != extension {
            continue;
        }
        let cut: u64 = cut.parse().map_err(|_| invalid(format!("{} is not a {kind} name", path.display())))?;
        found.push((cut, path));
    }
    found.sort();
    Ok(found)
}

fn parse_meaning_root_cut(name: &str) -> Option<u64> {
    let mut parts = name.split('.');
    let stem = parts.next()?;
    if parts.next() != Some("zst") || parts.next().is_some() {
        return None;
    }
    let mut segs = stem.split('_');
    if segs.next() != Some("root") {
        return None;
    }
    let second = segs.next()?;
    let raw = match (segs.next(), segs.next()) {
        (None, None) => second,
        (Some(cut), None) => cut,
        _ => return None,
    };
    let Ok(v) = raw.parse::<u64>() else {
        return None;
    };
    Some(v)
}

/// The newest full checkpoint strictly preceding the newest persisted Meaning root under
/// `<dir>/meaning/` (if any): pinning it prevents `--keep N` checkpoint rotation from deleting
/// the exact base checkpoint `catalog::root::restore_latest` needs for fast `ops::open_through`.
fn pinned_meaning_checkpoint(dir: &Path, existing: &[(u64, PathBuf)]) -> Option<u64> {
    let meaning = dir.join("meaning");
    let entries = match fs::read_dir(&meaning) {
        Ok(entries) => entries,
        Err(_) => return None,
    };
    let mut newest_root: Option<u64> = None;
    for entry in entries {
        let Ok(entry) = entry else { continue };
        let Some(name) = entry.file_name().to_str().map(str::to_owned) else {
            continue;
        };
        let Some(root_cut) = parse_meaning_root_cut(&name) else {
            continue;
        };
        newest_root = Some(match newest_root {
            Some(prev) => prev.max(root_cut),
            None => root_cut,
        });
    }
    let root_cut = newest_root?;
    existing
        .iter()
        .rev()
        .find(|(ckpt_cut, _)| *ckpt_cut < root_cut)
        .map(|(ckpt_cut, _)| *ckpt_cut)
}

/// Write `parts` as the file `name` in the store `dir`, whole or not at all: written aside,
/// synced, renamed into place. Then, where the store keeps a number of them ([`Keep::Newest`],
/// [`Keep::Last`]), every file of `older` before the newest that many is removed (except any
/// checkpoint pinned behind the newest persisted Meaning root when `pin_meaning` is true).
fn write_whole(
    dir: &Path,
    name: &str,
    parts: &[&[u8]],
    older: impl Fn(&Path) -> io::Result<Vec<(u64, PathBuf)>>,
    cut: u64,
    keep: Keep,
    pin_meaning: bool,
) -> io::Result<()> {
    let writing = dir.join(WRITING);
    fs::create_dir_all(&writing)?;
    let tmp = writing.join(name);
    {
        let mut file = fs::File::create(&tmp)?;
        for part in parts {
            io::Write::write_all(&mut file, part)?;
        }
        file.sync_all()?;
    }
    let path = dir.join(name);
    fs::rename(&tmp, &path)?;
    sync_parent_dir(&path)?;
    if let Some(kept) = keep.kept() {
        let existing = older(dir)?;
        let pinned = if pin_meaning {
            pinned_meaning_checkpoint(dir, &existing)
        } else {
            None
        };
        for (before, before_path) in existing.iter().rev().skip(kept) {
            if *before < cut && pinned != Some(*before) {
                fs::remove_file(before_path)?;
            }
        }
    }
    sync_parent_dir(&path)
}

/// A checkpoint's mark, and its file's bytes with where the snapshot in them starts.
fn read_checkpoint(path: &Path) -> io::Result<(Checkpoint, Vec<u8>, usize)> {
    let bytes = fs::read(path)?;
    let mut input = Input::new(&bytes);
    let mark = Mark::decode(&mut input).map_err(|err| invalid(format!("{}: {err}", path.display())))?;
    if mark.through <= mark.cut {
        return Err(invalid(format!("{}: checkpoint frontier precedes its step", path.display())));
    }
    let at = bytes.len() - input.remaining();
    Ok((Checkpoint { mark, path: path.to_path_buf() }, bytes, at))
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
    /// The carried checkpoint the fold's carried state was taken from, if one was: the receipt it
    /// was written at, the last one applied.
    pub carried: Option<u64>,
}

/// Why a store could not restart a publisher.
#[derive(Debug)]
pub enum RestoreError {
    Io(io::Error),
    Malformed(Malformed),
    /// A stored record that does not continue from the state before it.
    Diverged(String),
    /// The store's steps end before the receipt asked for: past its end, or pruned while read,
    /// where a store that keeps only its newest checkpoint replaced the one opened from.
    Short(String),
}

impl std::fmt::Display for RestoreError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            RestoreError::Io(err) => write!(f, "reading the store: {err}"),
            RestoreError::Malformed(err) => write!(f, "a checkpoint: {err}"),
            RestoreError::Diverged(why) => write!(f, "the store does not continue its checkpoint: {why}"),
            RestoreError::Short(why) => write!(f, "the store's steps end short: {why}"),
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

/// What a store's ledger stream holds after a checkpoint, read without decoding its steps.
struct Scanned {
    /// The last receipt stored after the checkpoint.
    last: Option<u64>,
    /// The last run start (`Began`) stored after the checkpoint.
    last_began: Option<u64>,
    /// Whether the receipt asked for is stored after the checkpoint.
    holds: bool,
}

/// Read the ledger stream of the store `dir` after `checkpoint` by each record's receipt and cut
/// alone, through receipt `bound` where one is given (a gap's start): the record at the checkpoint
/// must be the one it names, and each record after it says only what it is a receipt of. `holds`
/// asks whether a record of receipt `asked` is among them.
fn scan_after(dir: &Path, checkpoint: &Checkpoint, asked: Option<u64>, bound: Option<u64>) -> Result<Scanned, RestoreError> {
    let from = checkpoint.mark.cut;
    let mut records = Records::open_from(dir, "ledger", from)?;
    let mut reached = false;
    let mut scanned = Scanned { last: None, last_began: None, holds: false };
    while let Some((bytes, chain)) = records.next_record()? {
        let mut input = Input::new(&bytes);
        let receipt = Receipt::decode(&mut input)?;
        let cut = u64::decode(&mut input)?;
        if cut < from {
            continue;
        }
        if cut == from {
            let entry: Entry = decode_all(&bytes)?;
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
        if bound.is_some_and(|bound| cut > bound) {
            break;
        }
        scanned.last = Some(cut);
        if matches!(receipt, Receipt::Began { .. }) {
            scanned.last_began = Some(cut);
        }
        if asked == Some(cut) {
            scanned.holds = true;
        }
    }
    if !reached {
        return Err(RestoreError::Diverged(format!("the ledger stream ends before its checkpoint {from}")));
    }
    Ok(scanned)
}

/// Restart a publisher from the store of `tape_dir` in the forms `identity` names, its fold reading governing
/// bodies from `blobs`. `tape_next` is one past the tape's last record; `begins_run(cut)` says
/// whether the tape's first record at or after `cut` is a run's start (`Began`), and is asked
/// only of the first cut after the store's end, when the tape goes on past it. `None` when the
/// store has no checkpoint.
///
/// The stores' records are read from the segment holding the checkpoint, not from the start: the
/// checkpoint names each stream's chain through its receipt, which is where the links read from
/// there are anchored. They are read twice: once by receipt and cut alone, to say how far they
/// are applied, then as steps, streamed into the state as they are read, so a restart holds the
/// state and not the records (a checkpointer builds full checkpoints millions of receipts apart,
/// [`advance`]). The steps' ledger halves are applied on this thread and their market halves on
/// a lane of their own, as the publisher's state is split.
///
/// The newest carried checkpoint among the records stored after the full one, past where they
/// would be applied anyway, extends them: the records through it are applied and the fold's
/// carried state becomes its ([`Restored::carried`]). It must name its record's chains and count.
pub fn restore(
    tape_dir: &Path,
    identity: &[u8; 32],
    blobs: Option<BlobStore>,
    tape_next: u64,
    begins_run: impl FnOnce(u64) -> io::Result<bool>,
) -> Result<Option<Restored>, RestoreError> {
    restore_dir(&store_dir(tape_dir, identity), blobs, tape_next, begins_run)
}

/// Whether the tape's first record at or after `cut` begins a run (`Began`): what [`restore`]
/// asks of the first receipt past a store's end, the same for every process that restarts a fold
/// from a store (capture, a follower of its ring, a plane's service).
pub fn begins_run(tape_dir: &Path, cut: u64) -> io::Result<bool> {
    let mut reader = tape::store::TapeReader::open_at(tape_dir, tape::record::Seq(cut))?;
    Ok(reader
        .read_next()?
        .is_some_and(|env| matches!(env.record, tape::record::Record::Began { .. })))
}

/// [`restore`] from the store in the directory `dir`: a tape's store for a build ([`store_dir`])
/// or a plane's ([`plane_dir`]).
pub fn restore_dir(
    dir: &Path,
    blobs: Option<BlobStore>,
    tape_next: u64,
    begins_run: impl FnOnce(u64) -> io::Result<bool>,
) -> Result<Option<Restored>, RestoreError> {
    let dir = dir.to_path_buf();
    let Some((_, newest)) = checkpoints(&dir)?.pop() else { return Ok(None) };
    restorable(&dir)?;
    let (checkpoint, file, snapshot_at) = read_checkpoint(&newest)?;
    let from = checkpoint.mark.cut;
    // The store's first gap after the checkpoint bounds what a restart reads of it: the records
    // past the gap are not the fold's from the checkpoint on, so the tape is folded from before
    // the gap instead, and the store, reopened where the fold stands, sets them aside.
    let gap = gaps(&dir)?.into_iter().find(|gap| gap.after >= from);
    let carried_file = carried_checkpoints(&dir)?
        .into_iter()
        .rfind(|(cut, _)| gap.is_none_or(|gap| *cut <= gap.after));
    let scanned = scan_after(&dir, &checkpoint, carried_file.as_ref().map(|(cut, _)| *cut), gap.map(|gap| gap.after))?;
    let stored_next = match scanned.last {
        Some(last) => last + 1,
        None => from + 1,
    };

    // How far to apply, the last receipt applied (`from` for none): to the store's end when the
    // tape ends there or goes on with a new run; otherwise the tape goes on inside the store's
    // last run, which is decoded from that run's start, or from the checkpoint if it is in that
    // run.
    let mut through = if stored_next >= tape_next || begins_run(stored_next)? {
        stored_next - 1
    } else {
        match scanned.last_began {
            Some(began) => began - 1,
            None => from,
        }
    };

    // A carried checkpoint among the records past that point restarts the fold where it was
    // taken: the records through it are applied, the fold's carried state is the one it holds,
    // and the tape is decoded only after it. One past the stored records' end (a crash lost
    // records it was written after) is not among them; one whose record is stored must name
    // that record's chains.
    let mut carried = None;
    if let Some((cut, path)) = carried_file {
        if scanned.holds && cut > through {
            through = cut;
            carried = Some(read_checkpoint(&path)?);
        }
    }

    let mut publisher = Publisher::resume(&file[snapshot_at..], blobs.clone())?;
    drop(file);
    let mut applied = 0u64;
    if through > from {
        let folded = std::mem::take(publisher.fold_mut().folded_mut());
        let mut replica = Replica::at(folded, blobs, from + 1, checkpoint.mark.chain);
        let mut steps = Steps::after(&dir, Some(&checkpoint.mark))?;
        let lane = Arc::new(MarketLane::new(replica.take_market(), replica.view(), replica.next()));
        let (to_lane, taken) = mpsc::sync_channel::<Arc<Step>>(LANE_QUEUE);
        let applying = Arc::clone(&lane);
        let thread = thread::Builder::new().name("ops-restore-market".to_owned()).spawn(move || {
            for step in taken {
                applying.apply(&step.transition);
            }
            applying.end();
        })?;
        let walked = restore_through(&mut publisher, &mut replica, &mut steps, &to_lane, through);
        drop(to_lane);
        let joined = thread.join();
        let (last, chain, count) = walked?;
        if joined.is_err() {
            return Err(RestoreError::Diverged("the restart's market lane panicked".to_owned()));
        }
        applied = count;
        if let Some((light, _, _)) = &carried {
            let stands = Mark {
                cut: last,
                through: light.mark.through,
                chain: steps.chain,
                ledger: steps.ledger_chain,
                market: steps.market_chain,
            };
            if stands != light.mark {
                return Err(RestoreError::Diverged(format!(
                    "the store's records through {last} are not the ones {} names",
                    light.path.display()
                )));
            }
        }
        let mut folded = replica.into_folded();
        folded.market = lane.take_market();
        *publisher.fold_mut().folded_mut() = folded;
        publisher.restore_position(last + 1, chain);
    }
    // The fold's carried state is the carried checkpoint's, which was written at the receipt the
    // view and market now stand at: its count is the one the stored record states.
    let carried = match carried {
        Some((light, bytes, at)) => {
            let counted = publisher.fold().count().clone();
            publisher.fold_mut().resume_carried(&bytes[at..])?;
            if *publisher.fold().count() != counted {
                return Err(RestoreError::Diverged(format!(
                    "the count {} holds is not the one its record {} states",
                    light.path.display(),
                    light.mark.cut
                )));
            }
            Some(light.mark.cut)
        }
        None => None,
    };
    Ok(Some(Restored {
        next: publisher.taken(),
        publisher,
        checkpoint: from,
        applied,
        carried,
    }))
}

/// [`restore`]'s walk: apply the stored steps after the checkpoint through receipt `through`, the
/// ledger halves to `replica` and the market halves on the lane `to_lane` feeds, the fold's count
/// from each record, its history session ended at each run's start and stop. The last receipt
/// applied, the publisher's chain through it and how many were applied come back. The walk stops
/// at `through`, so the stream's chains are at the last receipt applied.
fn restore_through(
    publisher: &mut Publisher,
    replica: &mut Replica,
    steps: &mut Steps,
    to_lane: &mpsc::SyncSender<Arc<Step>>,
    through: u64,
) -> Result<(u64, [u8; 32], u64), RestoreError> {
    let mut last = None;
    let mut applied = 0u64;
    while replica.next() <= through {
        let Some(published) = steps.next_step()? else {
            let why = match steps.ended() {
                Some(why) => why.to_owned(),
                None => "its end".to_owned(),
            };
            return Err(RestoreError::Diverged(format!("the store stops before {through}, which it holds: {why}")));
        };
        let cut = published.step.transition.cut;
        if cut > through {
            break;
        }
        let step = Arc::new(published.step);
        replica
            .advance(&step)
            .map_err(|diverged| RestoreError::Diverged(format!("record {cut}: {diverged:?}")))?;
        to_lane
            .send(Arc::clone(&step))
            .map_err(|_| RestoreError::Diverged(format!("the restart's market lane stopped before {cut}")))?;
        let fold = publisher.fold_mut();
        if let Some(count) = steps.count() {
            count.restore(fold.count_mut());
        }
        if matches!(step.receipt, Receipt::Began { .. } | Receipt::Stopped { .. }) {
            fold.end_history_session();
        }
        last = Some((cut, published.chain));
        applied += 1;
    }
    match last {
        Some((cut, chain)) => Ok((cut, chain, applied)),
        None => Err(RestoreError::Diverged(format!("no stored record to apply through {through}"))),
    }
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

#[cfg(test)]
mod tests {
    use super::*;

    /// A record is framed from its body and chain as they are, frame for frame as framing a copy
    /// of the whole record framed it, wherever a frame's end falls: inside the body, at its end,
    /// inside the chain, or at the record's end.
    #[test]
    fn a_record_is_framed_as_a_copy_of_it_whole_was() {
        let chain: [u8; 32] = core::array::from_fn(|i| u8::try_from(i).expect("a byte") ^ 0xa5);
        let mut frame = Vec::new();
        for chunk in [1usize, 2, 7, 31, 32, 33, 40, 64, 100] {
            for len in [0usize, 1, 5, 6, 7, 30, 31, 32, 33, 64, 95, 99, 100, 101] {
                let body: Vec<u8> = (0..len).map(|i| u8::try_from(i % 251).expect("a byte")).collect();
                let mut record = body.clone();
                record.extend_from_slice(&chain);
                let mut copied: Vec<Vec<u8>> = Vec::new();
                let mut chunks = record.chunks(chunk).peekable();
                while let Some(part) = chunks.next() {
                    let mut framed = vec![u8::from(chunks.peek().is_some())];
                    framed.extend_from_slice(part);
                    copied.push(framed);
                }
                let mut framed: Vec<Vec<u8>> = Vec::new();
                frame_record(&body, &chain, chunk, &mut frame, &mut |part| {
                    framed.push(part.to_vec());
                    Ok(())
                })
                .expect("the record is framed");
                assert_eq!(framed, copied, "{len} bytes in frames of {chunk}");
            }
        }
    }

    #[test]
    fn checkpoint_pruning_pins_base_checkpoint_preceding_newest_meaning_root() {
        let dir = std::env::temp_dir().join(format!("sa-ops-pin-meaning-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let meaning = dir.join("meaning");
        fs::create_dir_all(&meaning).expect("mkdir meaning");
        let keep = Keep::SnapshotsAndAllSteps(std::num::NonZeroU16::new(2).unwrap());

        // Write checkpoints 100, 200, then persist a Meaning root at 250.
        for c in [100u64, 200u64] {
            write_whole(&dir, &format!("checkpoint_{c:020}.snap"), &[b"ckpt"], checkpoints, c, keep, true)
                .expect("write ckpt");
        }
        fs::write(meaning.join("root_bb2c24679b476967_00000000000000000250.zst"), b"root")
            .expect("write meaning root 250");

        // Advance checkpoints 300, 400, 500 past the Meaning root cut (250) with keep=2.
        // Without pinning, checkpoint 200 would be pruned, breaking fast ops::open_through(250).
        for c in [300u64, 400u64, 500u64] {
            write_whole(&dir, &format!("checkpoint_{c:020}.snap"), &[b"ckpt"], checkpoints, c, keep, true)
                .expect("write ckpt");
        }
        let cuts: Vec<u64> = checkpoints(&dir).expect("list").into_iter().map(|(c, _)| c).collect();
        assert_eq!(cuts, vec![200, 400, 500], "checkpoint 200 must remain pinned behind Meaning root 250");

        // Once a newer Meaning root arrives at 450, checkpoint 400 becomes the pinned base and 200 is released.
        fs::write(meaning.join("root_bb2c24679b476967_00000000000000000450.zst"), b"root")
            .expect("write meaning root 450");
        write_whole(&dir, &format!("checkpoint_{:020}.snap", 600u64), &[b"ckpt"], checkpoints, 600, keep, true)
            .expect("write ckpt 600");
        let cuts2: Vec<u64> = checkpoints(&dir).expect("list").into_iter().map(|(c, _)| c).collect();
        assert_eq!(cuts2, vec![400, 500, 600], "old pin 200 releases once Meaning root advances to 450");
        fs::remove_dir_all(&dir).expect("cleanup");
    }
}
