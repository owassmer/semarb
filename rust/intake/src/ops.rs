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
//! Taking one closes both streams' segments, synced, so a checkpoint names only records on disk
//! and the next record begins a segment; only the newest checkpoint is kept. A checkpoint is
//! sealed by the store's writer ([`Store::seal`]) and written by [`Checkpointer`], the follower
//! that holds a replica of the publisher's state on a thread of its own, so neither the publisher
//! nor the store's writer encodes the state or waits while it is encoded.
//!
//! A carried checkpoint ([`Store::carry`]) is the fold's carried state at a receipt (everything
//! but the view and market: its count, session, closed streams, run, history compiler and
//! publications, about a megabyte) with the same chains, and no snapshot. A restart takes the
//! newest full checkpoint, applies the records stored after it through the newest carried
//! checkpoint, takes that one's carried state, and decodes the tape only after it. The records
//! stored after a full checkpoint inside a run are otherwise not enough to restart from, since a
//! run's session is decoded from its frames and a step does not carry it; so carried checkpoints
//! taken often keep a restart's decoding short while full checkpoints stay rare.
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
use std::sync::{mpsc, Arc};
use std::thread;

use tape::blob::BlobStore;
use tape::record::MAX_ENVELOPE_BYTES;
use tape::segment::{sync_parent_dir, SegmentReader, SegmentWriter};
use tape::sha256::Sha256;
use tape::store::{DEFAULT_ROLLING_SEGMENT_BYTES, DEFAULT_SEGMENT_BYTES};
use view::encoding::{decode_all, Encoded, Forms, Input, Malformed};
use view::Op;

use crate::bus::{snapshot_with, Applied, Diverged, Publisher, Published, Receipt, Replica, Step};
use crate::lane::MarketLane;
use crate::fold::{ChannelStats, Count};

/// The directory of a tape's stores, one per build.
pub const DIR: &str = "ops";

/// Where a store's records and checkpoints at or after the receipt it was opened at go.
const SUPERSEDED: &str = "superseded";

/// Where a checkpoint is written before it is renamed into the store.
const WRITING: &str = "writing";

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
            self.close()?;
        }
        if self.writer.is_none() {
            let path = self.dir.join(format!("{}_{cut:020}.zst", self.name));
            self.writer = Some(SegmentWriter::create(&path)?);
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
    /// The segment's readable bytes end inside a record, or hold what no record is.
    Torn(&'static str),
}

fn read_framed(reader: &mut SegmentReader) -> io::Result<Framed> {
    let mut record = Vec::new();
    let mut frames = 0usize;
    loop {
        let Some(framed) = reader.next_raw_body()? else {
            // A segment ends where its readable bytes do; a record cut off there (or bytes left
            // that are not a whole frame) is a torn tail.
            if frames > 0 || reader.has_incomplete_tail() {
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
}

impl Records {
    fn open(dir: &Path, name: &str) -> io::Result<Records> {
        Ok(Records {
            segments: Stream::segments(dir, name)?.into_iter(),
            reader: None,
            chain: Some([0; 32]),
            ended: None,
        })
    }

    /// The stream from the segment that holds its last record at or before `cut`: the last
    /// segment beginning at or before it, or the stream's first if none does.
    fn open_from(dir: &Path, name: &str, cut: u64) -> io::Result<Records> {
        let segments = Stream::segments(dir, name)?;
        // From a later segment the links start at its first record; from the first, at the
        // stream's start.
        let (skip, chain) = match segments.iter().rposition(|(first, _)| *first <= cut) {
            Some(index) if index > 0 => (index, None),
            Some(_) | None => (0, Some([0; 32])),
        };
        Ok(Records {
            segments: segments.into_iter().skip(skip).collect::<Vec<_>>().into_iter(),
            reader: None,
            chain,
            ended: None,
        })
    }

    fn next_record(&mut self) -> io::Result<Option<(Vec<u8>, [u8; 32])>> {
        if self.ended.is_some() {
            return Ok(None);
        }
        loop {
            if self.reader.is_none() {
                let Some((_, path)) = self.segments.next() else { return Ok(None) };
                self.reader = Some(SegmentReader::open(&path)?);
            }
            let reader = self.reader.as_mut().ok_or_else(|| invalid("no segment".into()))?;
            match read_framed(reader)? {
                Framed::End => self.reader = None,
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
        let mut chain = if segments.is_empty() { Some([0u8; 32]) } else { None };
        let mut kept = 0usize;
        let mut last = None;
        let mut whole = true;
        let mut reader = SegmentReader::open(&path)?;
        loop {
            match read_framed(&mut reader)? {
                Framed::End => break,
                Framed::Torn(_) => {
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
    market: Option<Stream>,
    /// One past the last receipt stored.
    next: u64,
}

impl Store {
    /// Open the store of `tape_dir` for `build` to continue at its end, creating it if there is
    /// none: [`Self::open_at`] the store's last whole record.
    pub fn open(tape_dir: &Path, build: &[u8; 32], market: bool) -> io::Result<Store> {
        Self::open_at(tape_dir, build, market, u64::MAX)
    }

    /// Open the store of `tape_dir` for `build` to continue at receipt `from`, creating it if
    /// there is none. Every record at or after `from` (or after a record a crash left torn), every
    /// market record past the ledger's end and every checkpoint past it is moved to
    /// `superseded/`, so the store ends at `from`, or at its last whole receipt where that is
    /// earlier ([`Self::next`]). `market` says whether the market stream is written.
    pub fn open_at(tape_dir: &Path, build: &[u8; 32], market: bool, from: u64) -> io::Result<Store> {
        let dir = store_dir(tape_dir, build);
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
        let chain_of = |kept: Option<(u64, [u8; 32])>| match kept {
            Some((_, chain)) => chain,
            None => [0; 32],
        };
        Ok(Store {
            ledger: Stream { dir: dir.clone(), name: "ledger", roll_bytes: DEFAULT_SEGMENT_BYTES, writer: None, chain: chain_of(ledger) },
            market: market.then(|| Stream {
                dir: dir.clone(),
                name: "market",
                roll_bytes: DEFAULT_ROLLING_SEGMENT_BYTES,
                writer: None,
                chain: chain_of(market_kept),
            }),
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

    /// Store a published step, with what the publishing fold's count is after it. Steps are
    /// stored in order, each once: a step before the store's end is refused.
    pub fn append(&mut self, published: &Published, count: Counted) -> io::Result<()> {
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
            count,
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

    /// Seal a checkpoint at the last stored receipt, `chain` the publisher's chain through it:
    /// both streams' segments end, synced, so the checkpoint names no record that is not on disk
    /// and the next record begins a segment. The checkpoint is written by [`Sealed::write`], with
    /// the snapshot, on whatever thread holds the state; the store goes on storing meanwhile.
    pub fn seal(&mut self, chain: &[u8; 32]) -> io::Result<Sealed> {
        let Some(cut) = self.next.checked_sub(1) else {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "a checkpoint before any stored receipt"));
        };
        self.ledger.close()?;
        if let Some(market) = &mut self.market {
            market.close()?;
        }
        Ok(Sealed {
            dir: self.dir.clone(),
            mark: Mark {
                cut,
                chain: *chain,
                ledger: self.ledger.chain,
                market: self.market.as_ref().map(|m| m.chain),
            },
        })
    }

    /// [`Self::seal`] and [`Sealed::write`] at once: a checkpoint at the last stored receipt with
    /// `snapshot`, the publisher's snapshot there.
    pub fn checkpoint(&mut self, chain: &[u8; 32], snapshot: &[u8]) -> io::Result<()> {
        self.seal(chain)?.write(snapshot)
    }

    /// A carried checkpoint at the last stored receipt: the fold's carried state there
    /// (`carried`, as [`crate::Fold::carried`] writes it), with the publisher's chain `chain` and
    /// each stream's chain through it, and not the view and market, which a restart rebuilds
    /// from the full checkpoint before it and the records stored since ([`restore`]). It is about
    /// a megabyte where a full checkpoint is gigabytes, so a store takes one often and a restart
    /// decodes only the tape after it. The streams are flushed first, so the records it relies
    /// on are readable when it is; the older carried checkpoints are removed once it is in place.
    pub fn carry(&mut self, chain: &[u8; 32], carried: &[u8]) -> io::Result<()> {
        let Some(cut) = self.next.checked_sub(1) else {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "a carried checkpoint before any stored receipt"));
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
        write_whole(&self.dir, &format!("carried_{cut:020}.state"), &[&bytes, carried], carried_checkpoints, cut)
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

/// A checkpoint sealed in its store ([`Store::seal`]) and not yet written: the receipt it is at
/// and the chains there, waiting for the snapshot.
pub struct Sealed {
    dir: PathBuf,
    mark: Mark,
}

impl Sealed {
    /// The receipt the checkpoint is at.
    pub fn cut(&self) -> u64 {
        self.mark.cut
    }

    /// Write the checkpoint with `snapshot`, the publisher's snapshot at its receipt: whole or not
    /// at all (written aside, synced, renamed). Once it is in place the older ones are removed,
    /// since a restart reads only the newest.
    pub fn write(self, snapshot: &[u8]) -> io::Result<()> {
        let Sealed { dir, mark } = self;
        let mut bytes = Vec::new();
        mark.encode(&mut bytes);
        write_whole(&dir, &format!("checkpoint_{:020}.snap", mark.cut), &[&bytes, snapshot], checkpoints, mark.cut)
    }
}

/// The follower that writes a publisher's checkpoints: it holds a replica of the publisher's
/// state, applies each published step, and writes each sealed checkpoint from its replica with
/// the fold's carried state at the same receipt ([`crate::Fold::carried_with`]). The store's
/// writer seals; this encodes the view, nearly all of a checkpoint, so neither the publisher nor
/// the store waits for it.
///
/// The replica is split as the publisher's state is: this follower applies each step's ledger
/// halves, and a lane of its own applies the market halves on a thread of its own. A replica
/// that applied both on one thread, and encoded the whole state there too, fell behind a fold
/// that applies no book, and the steps waiting for it held the memory. A checkpoint holds the
/// lane only while the market encodes; the view encodes beside the lane as it goes on.
pub struct Checkpointer {
    /// The publisher's state but its market.
    replica: Replica,
    /// The replica's market.
    lane: Arc<MarketLane>,
    /// The steps for the lane's thread, and the thread.
    market: Option<(mpsc::Sender<Arc<Published>>, thread::JoinHandle<()>)>,
    /// The publisher's chain through the last step applied.
    chain: [u8; 32],
}

impl Checkpointer {
    /// Follow a publisher whose state is `replica`'s and whose chain through the last receipt
    /// `replica` holds is `chain`. The replica's market goes to a lane with a thread of its own.
    pub fn new(mut replica: Replica, chain: [u8; 32]) -> io::Result<Checkpointer> {
        let market = replica.take_market();
        let lane = Arc::new(MarketLane::new(market, replica.view(), replica.next()));
        let (steps, taken) = mpsc::channel::<Arc<Published>>();
        let applying = Arc::clone(&lane);
        let thread = thread::Builder::new().name("ops-market".to_owned()).spawn(move || {
            for published in taken {
                applying.apply(&published.step.transition);
            }
            applying.end();
        })?;
        Ok(Checkpointer {
            replica,
            lane,
            market: Some((steps, thread)),
            chain,
        })
    }

    /// One past the last step applied.
    pub fn next(&self) -> u64 {
        self.replica.next()
    }

    /// Apply the next published step: its ledger halves here, its market halves on the lane's
    /// thread.
    pub fn step(&mut self, published: &Arc<Published>) -> Result<(), String> {
        let cut = published.step.transition.cut;
        self.replica
            .advance(&published.step)
            .map_err(|diverged| format!("the checkpoints' replica at {cut}: {diverged:?}"))?;
        if let Some((steps, _)) = &self.market {
            steps
                .send(Arc::clone(published))
                .map_err(|_| format!("the checkpoints' market lane stopped before {cut}"))?;
        }
        self.chain = published.chain;
        Ok(())
    }

    /// Write `sealed`, which must be at the last step applied, with the publishing fold's carried
    /// state there.
    pub fn checkpoint(&mut self, sealed: Sealed, carried: &[u8]) -> Result<(), String> {
        let cut = sealed.cut();
        if self.replica.next() != cut + 1 {
            return Err(format!(
                "a checkpoint at {cut} sealed where the replica's last step is {}",
                self.replica.next().wrapping_sub(1)
            ));
        }
        if sealed.mark.chain != self.chain {
            return Err(format!("a checkpoint at {cut} sealed on another chain than the replica's"));
        }
        let market = self.lane.encode_through(cut + 1).map_err(|next| {
            format!("a checkpoint at {cut} where the replica's market lane holds the steps before {next}")
        })?;
        let snapshot = snapshot_with(cut + 1, &self.chain, self.replica.view(), &market, carried);
        sealed.write(&snapshot).map_err(|err| format!("checkpoint at {cut}: {err}"))
    }
}

/// The lane's thread ends with the steps for it, after the last one sent.
impl Drop for Checkpointer {
    fn drop(&mut self) {
        if let Some((steps, thread)) = self.market.take() {
            drop(steps);
            // A lane thread that panicked has poisoned the lane, and the checkpoint that read it
            // has said so.
            let _ = thread.join();
        }
    }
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
}

impl std::fmt::Display for StepsError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            StepsError::Io(err) => write!(f, "reading the store: {err}"),
            StepsError::Diverged { cut, diverged } => write!(f, "applying the step at {cut}: {diverged:?}"),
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
    market: MarketReader,
    /// The next market record, read ahead of the ledger record it belongs to.
    pending: Option<MarketEntry>,
    market_done: bool,
    /// The publisher's chain through the last step read.
    chain: [u8; 32],
    bytes: Vec<u8>,
    ended: Option<String>,
}

impl Steps {
    /// The steps of the store `dir`, which must be written in forms this build reads.
    pub fn open_store(dir: &Path) -> io::Result<Steps> {
        Ok(Steps {
            dir: dir.to_path_buf(),
            ledger: LedgerReader::open(dir)?,
            market: MarketReader::open(dir)?,
            pending: None,
            market_done: false,
            chain: [0; 32],
            bytes: Vec::new(),
            ended: None,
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

    /// Why reading stopped before the store's end, if it did.
    pub fn ended(&self) -> Option<&str> {
        self.ended.as_deref()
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
        let Some((entry, _)) = self.ledger.next_entry()? else {
            if let Some(why) = self.ledger.ended() {
                let why = format!("the ledger stream: {why}");
                return self.stop(why);
            }
            return Ok(None);
        };
        let cut = entry.step.transition.cut;
        if self.pending.is_none() && !self.market_done {
            match self.market.next_entry()? {
                Some((market, _)) => self.pending = Some(market),
                None => {
                    self.market_done = true;
                    if let Some(why) = self.market.ended() {
                        let why = format!("the market stream: {why}");
                        return self.stop(why);
                    }
                }
            }
        }
        let market = match self.pending.take() {
            Some(market) if market.cut == cut => Some(market.ops),
            Some(market) if market.cut < cut => {
                let why = format!("a market record at {} with no ledger record", market.cut);
                return self.stop(why);
            }
            Some(market) => {
                self.pending = Some(market);
                None
            }
            None => None,
        };
        let Entry { mut step, places, chain, count: _ } = entry;
        step.transition.ops = match merge(&places, std::mem::take(&mut step.transition.ops), market) {
            Ok(ops) => ops,
            Err(why) => return self.stop(format!("the record at {cut}: {why}")),
        };
        self.bytes.clear();
        step.encode(&mut self.bytes);
        let linked = link(&self.chain, &self.bytes);
        if linked != chain {
            return self.stop(format!("the step at {cut} is not the one the publisher published there"));
        }
        self.chain = chain;
        Ok(Some(Published { step, chain }))
    }

    /// The next published step applied to `replica`, as a follower of the ring applies it.
    pub fn next_applied(&mut self, replica: &mut Replica) -> Result<Option<Applied>, StepsError> {
        let Some(Published { step, chain }) = self.next_step()? else { return Ok(None) };
        let cut = step.cut();
        let outcome = replica
            .apply(&step)
            .map_err(|diverged| StepsError::Diverged { cut, diverged })?;
        Ok(Some(Applied { receipt: step.receipt, outcome, chain }))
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

/// Write `parts` as the file `name` in the store `dir`, whole or not at all: written aside,
/// synced, renamed into place. Then every file of `older` before `cut` is removed, since a
/// restart reads only the newest.
fn write_whole(dir: &Path, name: &str, parts: &[&[u8]], older: impl Fn(&Path) -> io::Result<Vec<(u64, PathBuf)>>, cut: u64) -> io::Result<()> {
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
    for (before, before_path) in older(dir)? {
        if before < cut {
            fs::remove_file(&before_path)?;
        }
    }
    sync_parent_dir(&path)
}

/// A checkpoint's mark, and its file's bytes with where the snapshot in them starts.
fn read_checkpoint(path: &Path) -> io::Result<(Checkpoint, Vec<u8>, usize)> {
    let bytes = fs::read(path)?;
    let mut input = Input::new(&bytes);
    let mark = Mark::decode(&mut input).map_err(|err| invalid(format!("{}: {err}", path.display())))?;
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
///
/// The stores' records are read from the segment holding the checkpoint, not from the start: the
/// checkpoint names each stream's chain through its receipt, which is where the links read from
/// there are anchored.
///
/// The newest carried checkpoint among the records stored after the full one, past where they
/// would be applied anyway, extends them: the records through it are applied and the fold's
/// carried state becomes its ([`Restored::carried`]). It must name its record's chains and count.
pub fn restore(
    tape_dir: &Path,
    build: &[u8; 32],
    blobs: Option<BlobStore>,
    tape_next: u64,
    begins_run: impl FnOnce(u64) -> io::Result<bool>,
) -> Result<Option<Restored>, RestoreError> {
    let dir = store_dir(tape_dir, build);
    let Some((_, newest)) = checkpoints(&dir)?.pop() else { return Ok(None) };
    restorable(&dir)?;
    let (checkpoint, file, snapshot_at) = read_checkpoint(&newest)?;
    let from = checkpoint.mark.cut;

    // The stored records after the checkpoint, each stream's chain continuing the checkpoint's.
    let mut ledger = LedgerReader::open_from(&dir, from)?;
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
        after.push((entry, chain));
    }
    if !reached {
        return Err(RestoreError::Diverged(format!("the ledger stream ends before its checkpoint {from}")));
    }
    let stored_next = match after.last() {
        Some((entry, _)) => entry.step.transition.cut + 1,
        None => from + 1,
    };

    // How far to apply: to the store's end when the tape ends there or goes on with a new run;
    // otherwise the tape goes on inside the store's last run, which is decoded from that run's
    // start, or from the checkpoint if it is in that run.
    let mut through = if stored_next >= tape_next || begins_run(stored_next)? {
        after.len()
    } else {
        // Up to the last run start among the records (exclusive); none if the run began at or
        // before the checkpoint, which is then where decoding starts.
        let mut through = 0;
        for (index, (entry, _)) in after.iter().enumerate() {
            if matches!(entry.step.receipt, Receipt::Began { .. }) {
                through = index;
            }
        }
        through
    };

    // A carried checkpoint among the records past that point restarts the fold where it was
    // taken: the records through it are applied, the fold's carried state is the one it holds,
    // and the tape is decoded only after it. One past the stored records' end (a crash lost
    // records it was written after) is not among them; one whose record is stored must name
    // that record's chains.
    let mut carried = None;
    if let Some((cut, path)) = carried_checkpoints(&dir)?.pop() {
        if let Some(index) = after.iter().position(|(entry, _)| entry.step.transition.cut == cut) {
            if index >= through {
                let (light, bytes, at) = read_checkpoint(&path)?;
                let (entry, ledger_chain) = &after[index];
                if light.mark.cut != cut || entry.chain != light.mark.chain || *ledger_chain != light.mark.ledger {
                    return Err(RestoreError::Diverged(format!(
                        "the ledger stream's record {cut} is not the one {} names",
                        light.path.display()
                    )));
                }
                through = index + 1;
                carried = Some((light, bytes, at));
            }
        }
    }
    after.truncate(through);

    // The market stream's records for the receipts applied, where it is written. Its chain at
    // the checkpoint is through its last record at or before it.
    let mut market: std::collections::BTreeMap<u64, Vec<(u32, Op)>> = std::collections::BTreeMap::new();
    if let Some(expected) = checkpoint.mark.market {
        let mut reader = MarketReader::open_from(&dir, from)?;
        let mut chain = None;
        let last = after.last().map(|(entry, _)| entry.step.transition.cut);
        // The stream's chain through its last record applied: the checkpoint's where none is.
        let mut through_last = expected;
        while let Some((entry, at)) = reader.next_entry()? {
            if entry.cut > from {
                if last.is_none_or(|last| entry.cut > last) {
                    break;
                }
                market.insert(entry.cut, entry.ops);
                through_last = at;
            } else {
                chain = Some(at);
            }
        }
        // With no market record at or before the checkpoint, the stream's chain there is its start.
        let holds = match chain {
            Some(chain) => chain == expected,
            None => expected == [0; 32],
        };
        if !holds {
            return Err(RestoreError::Diverged(format!(
                "the market stream's chain at {from} is not the one {} names",
                checkpoint.path.display()
            )));
        }
        if let Some((light, _, _)) = &carried {
            if light.mark.market != Some(through_last) {
                return Err(RestoreError::Diverged(format!(
                    "the market stream's chain at {} is not the one {} names",
                    light.mark.cut,
                    light.path.display()
                )));
            }
        }
    }

    let mut publisher = Publisher::resume(&file[snapshot_at..], blobs.clone())?;
    drop(file);
    let applied = u64::try_from(after.len()).map_err(|_| RestoreError::Diverged("too many records".into()))?;
    if let Some((last, _)) = after.last() {
        let mut replica = Replica::of(std::mem::take(publisher.fold_mut().folded_mut()), blobs, from + 1);
        for (entry, _) in &after {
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
        *publisher.fold_mut().folded_mut() = replica.into_folded();
        publisher.restore_position(last.step.transition.cut + 1, last.chain);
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
