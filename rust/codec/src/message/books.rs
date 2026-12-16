//! One socket's books, read from its frames straight to integers.
//!
//! A declared book record says where a frame states a listing's book: the listing, whether the
//! frame states the whole book or changes to it, the venue's sequence, and each level's price and
//! size. `build.rs` writes beside each such record's reader a second reading of the same
//! declaration that keeps nothing but the book ([`BookStatement`]): each figure read from the
//! venue's digits as a whole number of its own decimal units, with no rational in between, and
//! every buffer reused from frame to frame. [`BookReader`] holds one socket's books
//! ([`view::StreamBooks`]) and applies each frame to them by the rules the fold applies the same
//! frame by, so a book it holds is the integer form of the book the fold holds of that socket.
//! It refuses a book record wherever the fold's reader refuses it.

use std::ops::Range;

use std::sync::Arc;

use exact::schema::{BookExtent, Side};
use view::{Event, Figure, LevelOp, OriginState, StreamBooks};

use super::scan::{Buffers, Doc, Kind, Value};
use super::{generated, stated_text, Message};
use crate::num;
use crate::{Codecs, DecodeError};

/// A name a record states: a constant or a word its declaration maps a token to, or a token's
/// own text, kept in the statement's text buffer.
#[derive(Clone, Copy, Debug)]
enum Word {
    Static(&'static str),
    Text(usize, usize),
}

/// What one book record states, as the record is read: each slot's fill with the rank of the
/// place it was read at (a level's rank is its element), so the lowest-ranked fill of a slot
/// stands, as in the full reading.
#[derive(Debug)]
pub struct BookStatement {
    origin: String,
    channel: String,
    venue: &'static str,
    record: &'static str,
    words: String,
    listing: Option<(usize, (&'static str, Word))>,
    book: Option<(usize, Word)>,
    extent: Option<(usize, Word)>,
    sequence: Option<(usize, Word)>,
    bid_price: Vec<(usize, Figure)>,
    bid_size: Vec<(usize, Figure)>,
    ask_price: Vec<(usize, Figure)>,
    ask_size: Vec<(usize, Figure)>,
    side: Vec<(usize, Word)>,
    price: Vec<(usize, Figure)>,
    size: Vec<(usize, Figure)>,
    /// The first member the declaration does not name, where it holds anything.
    unlisted: Option<String>,
    conditions: Vec<(bool, Option<bool>)>,
}

/// Fill a slot that holds one value: the lowest-ranked fill stands, and of fills at one rank the
/// first.
fn fill<T>(slot: &mut Option<(usize, T)>, rank: usize, value: T) {
    if slot.as_ref().is_none_or(|(held, _)| rank < *held) {
        *slot = Some((rank, value));
    }
}

/// Whether a value a declaration does not name holds anything the full reading would keep: a
/// number, a flag or a text with something in it, at any depth.
fn holds_anything(value: Value<'_>) -> bool {
    match value.kind() {
        Kind::Object => value.members().any(holds_anything),
        Kind::Array => value.elements().any(holds_anything),
        Kind::Number | Kind::Flag(_) => true,
        Kind::String => stated_text(value).is_some(),
        Kind::Null => false,
    }
}

impl BookStatement {
    fn new(origin: &str, channel: &str) -> Self {
        Self {
            origin: origin.to_owned(),
            channel: channel.to_owned(),
            venue: "",
            record: "",
            words: String::new(),
            listing: None,
            book: None,
            extent: None,
            sequence: None,
            bid_price: Vec::new(),
            bid_size: Vec::new(),
            ask_price: Vec::new(),
            ask_size: Vec::new(),
            side: Vec::new(),
            price: Vec::new(),
            size: Vec::new(),
            unlisted: None,
            conditions: Vec::new(),
        }
    }

    /// Begin one record of `venue`, every slot empty.
    pub fn begin(&mut self, venue: &'static str, record: &'static str) {
        (self.venue, self.record) = (venue, record);
        self.words.clear();
        (self.listing, self.book, self.extent, self.sequence, self.unlisted) = (None, None, None, None, None);
        for levels in [&mut self.bid_price, &mut self.bid_size, &mut self.ask_price, &mut self.ask_size, &mut self.price, &mut self.size] {
            levels.clear();
        }
        self.side.clear();
        self.conditions.clear();
    }

    fn refused(&self, why: String) -> DecodeError {
        DecodeError::new(&self.origin, &self.channel, format!("a {} {} record {why}", self.venue, self.record))
    }

    /// The refusal of a whole frame its declaration says is no frame of its message.
    pub fn frame_refused(&self, why: &str) -> DecodeError {
        DecodeError::new(&self.origin, &self.channel, why)
    }

    fn word(&self, word: Word) -> &str {
        match word {
            Word::Static(text) => text,
            Word::Text(from, to) => &self.words[from..to],
        }
    }

    fn keep(&mut self, text: &str) -> Word {
        let from = self.words.len();
        self.words.push_str(text);
        Word::Text(from, self.words.len())
    }

    /// A name slot of a book: the book, its extent, its sequence, or a level's side.
    fn name_slot(&mut self, slot: &'static str, rank: usize, word: Word) -> Result<(), DecodeError> {
        match slot {
            "book" => fill(&mut self.book, rank, word),
            "extent" => fill(&mut self.extent, rank, word),
            "sequence" => fill(&mut self.sequence, rank, word),
            "side" => self.side.push((rank, word)),
            other => return Err(self.refused(format!("fills {other} with a name"))),
        }
        Ok(())
    }

    /// A slot's token as a name: a string's text or a number as written. A null and an empty
    /// text fill nothing.
    fn token(&mut self, slot: &'static str, value: Value<'_>) -> Result<Option<Word>, DecodeError> {
        match value.kind() {
            Kind::Null => Ok(None),
            Kind::Number => Ok(Some(self.keep(value.written()))),
            Kind::String => match stated_text(value) {
                Some(text) => Ok(Some(self.keep(&text))),
                None => Ok(None),
            },
            Kind::Object | Kind::Array | Kind::Flag(_) => Err(self.refused(format!("states {slot} as {}", value.written()))),
        }
    }

    /// The conditions under which the record states anything, as its declaration lists them.
    pub fn conditions(&mut self, kinds: &[bool]) {
        self.conditions.clear();
        self.conditions.extend(kinds.iter().map(|must_be| (*must_be, None)));
    }

    /// The token of one declared condition: whether it is one of the condition's values.
    pub fn condition(&mut self, index: usize, value: Value<'_>, values: &[&str]) {
        let listed = match value.kind() {
            Kind::Number => values.contains(&value.written()),
            Kind::String => value.text().is_some_and(|text| values.contains(&&*text)),
            Kind::Null | Kind::Object | Kind::Array | Kind::Flag(_) => false,
        };
        if let Some((_, seen)) = self.conditions.get_mut(index) {
            *seen = Some(listed);
        }
    }

    /// Whether the record states anything, by its conditions.
    pub fn holds(&self) -> bool {
        self.conditions.iter().all(|condition| match condition {
            (true, Some(listed)) => *listed,
            (true, None) => false,
            (false, Some(listed)) => !*listed,
            (false, None) => true,
        })
    }

    /// A name slot the declaration states as a constant.
    pub fn slot_name_code(&mut self, slot: &'static str, code: &'static str) {
        // A constant is declared to a slot of its kind; a book's name slots are these.
        if let Err(why) = self.name_slot(slot, 0, Word::Static(code)) {
            self.unlisted.get_or_insert(why.to_string());
        }
    }

    /// A slot's token, read as the name of an agreement in `registry`: a book's listing.
    pub fn slot_agreement(&mut self, slot: &'static str, registry: &'static str, rank: usize, value: Value<'_>) -> Result<(), DecodeError> {
        if value.kind() == Kind::Null {
            return Ok(());
        }
        let Some(text) = stated_text(value) else {
            return Err(self.refused(format!("states {slot} as {}", value.written())));
        };
        let word = self.keep(&text);
        fill(&mut self.listing, rank, (registry, word));
        Ok(())
    }

    /// A slot's token, read as a name.
    pub fn slot_name(&mut self, slot: &'static str, rank: usize, value: Value<'_>) -> Result<(), DecodeError> {
        match self.token(slot, value)? {
            Some(word) => self.name_slot(slot, rank, word),
            None => Ok(()),
        }
    }

    /// A slot's token in the venue's own words, as the name its declaration maps it to. A word
    /// the map does not name is refused.
    pub fn slot_name_mapped(&mut self, slot: &'static str, rank: usize, value: Value<'_>, table: &[(&str, &'static str)]) -> Result<(), DecodeError> {
        let Some(word) = self.token(slot, value)? else {
            return Ok(());
        };
        let written = self.word(word);
        let Some((_, mapped)) = table.iter().find(|(token, _)| *token == written) else {
            return Err(self.refused(format!("states {slot} as {written:?}, a word its declaration does not map")));
        };
        self.name_slot(slot, rank, Word::Static(mapped))
    }

    /// A slot's token, read as a decimal straight to its figure. A null fills nothing; any other
    /// token that is no numeral is refused.
    pub fn slot_decimal(&mut self, slot: &'static str, rank: usize, value: Value<'_>) -> Result<(), DecodeError> {
        let figure = match value.kind() {
            Kind::Null => return Ok(()),
            Kind::Number => num::read_figure(value.written().as_bytes()),
            Kind::String => value.text().and_then(|text| num::read_figure(text.as_bytes())),
            Kind::Object | Kind::Array | Kind::Flag(_) => None,
        };
        let Some(figure) = figure else {
            return Err(self.refused(format!("states {slot} as {}", value.written())));
        };
        let levels = match slot {
            "bid_price" => &mut self.bid_price,
            "bid_size" => &mut self.bid_size,
            "ask_price" => &mut self.ask_price,
            "ask_size" => &mut self.ask_size,
            "price" => &mut self.price,
            "size" => &mut self.size,
            other => return Err(self.refused(format!("fills {other} with a decimal"))),
        };
        levels.push((rank, figure));
        Ok(())
    }

    /// A member the declaration does not name: the record is refused where it holds anything.
    pub fn unlisted(&mut self, name: &str, value: Value<'_>) {
        if self.unlisted.is_none() && holds_anything(value) {
            self.unlisted = Some(name.to_owned());
        }
    }

    /// The levels of one side, each a price and a size read in one element.
    fn side_levels(&self, prices: &[(usize, Figure)], sizes: &[(usize, Figure)], price: &str, size: &str) -> Result<(), DecodeError> {
        if prices.len() != sizes.len() {
            return Err(self.refused(format!("states {} {price} against {} {size}", prices.len(), sizes.len())));
        }
        if prices.iter().zip(sizes).any(|((at, _), (size_at, _))| at != size_at) {
            return Err(self.refused(format!("states a level's {price} and {size} in different elements")));
        }
        Ok(())
    }

    /// End the statement as one frame's statement of a listing's book, as the full reading ends
    /// it, into `out`.
    pub fn finish(&mut self, out: &mut BookFrame) -> Result<(), DecodeError> {
        if let Some(members) = &self.unlisted {
            return Err(self.refused(format!("states members its declaration does not name: {members}")));
        }
        let Some((_, (registry, listing))) = self.listing else {
            return Err(self.refused("names no listing".into()));
        };
        let Some((_, book)) = self.book else {
            return Err(self.refused("states no book".into()));
        };
        let top = match self.extent.map(|(_, extent)| self.word(extent)) {
            Some("full") => false,
            Some("top") => true,
            Some(other) => return Err(self.refused(format!("states a book's extent {other:?}, neither full nor top"))),
            None => return Err(self.refused("states no book extent".into())),
        };
        let sequence = match self.sequence {
            None => None,
            Some((_, written)) => match self.word(written).parse::<u64>() {
                Ok(sequence) => Some(sequence),
                Err(_) => return Err(self.refused(format!("numbers its frame {:?}, not a whole number", self.word(written)))),
            },
        };
        // A top of book is no socket's full book: nothing here holds it, and its levels, which the
        // full reading states only where a side is quoted whole, are not read further.
        if top {
            return match self.word(book) {
                "snapshot" => {
                    out.push(registry, self.word(listing), sequence, Stated::Top);
                    Ok(())
                }
                "update" => Err(self.refused("states changes to a top of book, which has no levels to change".into())),
                other => Err(self.refused(format!("states a book {other:?}, neither snapshot nor update"))),
            };
        }
        for levels in [&mut self.bid_price, &mut self.bid_size, &mut self.ask_price, &mut self.ask_size, &mut self.price, &mut self.size] {
            levels.sort_by_key(|(rank, _)| *rank);
        }
        self.side.sort_by_key(|(rank, _)| *rank);
        self.side_levels(&self.bid_price, &self.bid_size, "bid_price", "bid_size")?;
        self.side_levels(&self.ask_price, &self.ask_size, "ask_price", "ask_size")?;
        if self.side.len() != self.price.len() || self.price.len() != self.size.len() {
            return Err(self.refused("states a level without its side, price or size".into()));
        }
        let mut sided = Vec::new();
        std::mem::swap(&mut sided, &mut out.scratch);
        sided.clear();
        for (((at, side), (price_at, price)), (size_at, size)) in self.side.iter().zip(&self.price).zip(&self.size) {
            if at != price_at || at != size_at {
                out.scratch = sided;
                return Err(self.refused("states a level's side, price and size in different elements".into()));
            }
            let side = match self.word(*side) {
                "bid" => Side::Buy,
                "ask" => Side::Sell,
                other => {
                    let why = format!("names a level's side {other:?}, neither bid nor ask");
                    out.scratch = sided;
                    return Err(self.refused(why));
                }
            };
            sided.push((side, *price, *size));
        }
        let levels = self
            .bid_price
            .iter()
            .zip(&self.bid_size)
            .map(|((_, price), (_, size))| (Side::Buy, *price, *size))
            .chain(self.ask_price.iter().zip(&self.ask_size).map(|((_, price), (_, size))| (Side::Sell, *price, *size)))
            .chain(sided.iter().copied());
        let code = self.word(listing);
        let outcome = match self.word(book) {
            "snapshot" => {
                let bids = out.pairs.len();
                out.pairs.extend(levels.clone().filter(|(side, _, _)| *side == Side::Buy).map(|(_, price, size)| (price, size)));
                let asks = out.pairs.len();
                out.pairs.extend(levels.filter(|(side, _, _)| *side == Side::Sell).map(|(_, price, size)| (price, size)));
                let end = out.pairs.len();
                out.push(registry, code, sequence, Stated::Snapshot { bids: bids..asks, asks: asks..end });
                Ok(())
            }
            "update" => {
                out.update(registry, code, sequence, levels);
                Ok(())
            }
            other => Err(format!("states a book {other:?}, neither snapshot nor update")),
        };
        out.scratch = sided;
        outcome.map_err(|why| self.refused(why))
    }
}

/// What one book record of a frame states of its listing's book.
#[derive(Clone, Debug)]
enum Stated {
    Snapshot { bids: Range<usize>, asks: Range<usize> },
    Top,
    Update { levels: Range<usize> },
}

#[derive(Clone, Debug)]
struct BookRecord {
    registry: &'static str,
    code: Range<usize>,
    sequence: Option<u64>,
    stated: Stated,
}

/// Every book record of one frame, in order, its levels and codes in buffers kept from frame to
/// frame. Changes one frame states of one listing at one sequence, record after record with no
/// other statement between them, are one atomic batch, as in the full reading.
#[derive(Default)]
pub struct BookFrame {
    codes: String,
    pairs: Vec<(Figure, Figure)>,
    sided: Vec<(Side, Figure, Figure)>,
    scratch: Vec<(Side, Figure, Figure)>,
    records: Vec<BookRecord>,
    /// Whether a statement of another kind was read since the last book record.
    barrier: bool,
    other: bool,
}

impl BookFrame {
    fn clear(&mut self) {
        self.codes.clear();
        self.pairs.clear();
        self.sided.clear();
        self.records.clear();
        self.other = false;
        self.barrier = false;
    }

    /// A record of another kind was read: it ends a batch of updates, as its event does.
    pub fn barrier(&mut self) {
        self.barrier = true;
        self.other = true;
    }

    fn push(&mut self, registry: &'static str, code: &str, sequence: Option<u64>, stated: Stated) {
        let from = self.codes.len();
        self.codes.push_str(code);
        self.records.push(BookRecord { registry, code: from..self.codes.len(), sequence, stated });
        self.barrier = false;
    }

    fn update(&mut self, registry: &'static str, code: &str, sequence: Option<u64>, levels: impl Iterator<Item = (Side, Figure, Figure)>) {
        let batches = !self.barrier
            && self.records.last().is_some_and(|last| {
                matches!(last.stated, Stated::Update { .. })
                    && last.registry == registry
                    && self.codes[last.code.clone()] == *code
                    && last.sequence == sequence
            });
        let from = self.sided.len();
        self.sided.extend(levels);
        let to = self.sided.len();
        if !batches {
            self.push(registry, code, sequence, Stated::Update { levels: from..to });
        } else if let Some(BookRecord { stated: Stated::Update { levels }, .. }) = self.records.last_mut() {
            levels.end = to;
        }
        self.barrier = false;
    }
}

/// A channel's declared message, read for its books alone, straight to integers, with the
/// buffers its reading keeps from frame to frame.
struct Declared {
    codecs: Arc<Codecs>,
    account: String,
    stream_id: u64,
    message: Message,
    statement: BookStatement,
    frame: BookFrame,
    buffers: Buffers,
}

/// The binary schema a socket's binary frames are written in, where the channel's reader reads
/// one: their books are read from the schema's integers straight to figures.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Binary {
    /// Kalshi Predictions SBE (`kalshi.predictions.sbe`).
    KalshiPredictions,
    /// Kalshi Margin SBE (`kalshi.margin.sbe`).
    KalshiMargin,
}

/// Whether one binary frame states a listing's whole book or a change to it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BinaryStated {
    Snapshot,
    Update,
}

/// What one binary frame states of its listing's book, as figures read from the schema's integers:
/// buffers kept from frame to frame.
#[derive(Default)]
pub struct BinaryBook {
    pub(crate) stated: Option<BinaryStated>,
    pub(crate) registry: &'static str,
    pub(crate) code: String,
    pub(crate) sequence: Option<u64>,
    pub(crate) bids: Vec<(Figure, Figure)>,
    pub(crate) asks: Vec<(Figure, Figure)>,
    pub(crate) updates: Vec<(Side, LevelOp, Figure, Figure)>,
}

impl BinaryBook {
    fn clear(&mut self) {
        self.stated = None;
        self.code.clear();
        self.sequence = None;
        self.bids.clear();
        self.asks.clear();
        self.updates.clear();
    }

    /// The frame states `code`'s book in `registry`, numbered `sequence`.
    pub(crate) fn states(&mut self, stated: BinaryStated, registry: &'static str, code: &str, sequence: Option<u64>) {
        self.stated = Some(stated);
        self.registry = registry;
        self.code.push_str(code);
        self.sequence = sequence;
    }
}

/// Where a socket's books are read from.
enum Source {
    /// The channel's declared message, read for its books alone, straight to integers.
    Declared(Box<Declared>),
    /// The reader the channel's declaration binds, whose book events are applied as integers: a
    /// channel whose books no declared record states (Kalshi's SBE books among them).
    Decoded {
        decoder: Box<crate::SessionDecoder>,
        account: String,
        stream_id: u64,
        /// The binary schema the channel's binary frames are written in, where it has one, and
        /// what the last of them stated.
        binary: Option<Box<(Binary, BinaryBook)>>,
    },
}

/// One socket's books, read from its frames: what the fold holds of that socket's books, as
/// integers alone. A channel whose books are declared records reads them straight from the
/// venue's digits, with nothing allocated per frame once its buffers and books have grown; any
/// other channel's books come from the reader its declaration binds. Either way the books change
/// by the rules the fold applies the frame by.
pub struct BookReader {
    origin: String,
    channel: String,
    source: Source,
    books: StreamBooks,
    pairs: Vec<(Figure, Figure)>,
    updates: Vec<(Side, LevelOp, Figure, Figure)>,
    changed: Vec<usize>,
    /// The listings the last frame stated a full book of, or changes to: registry and code, in
    /// `names`.
    stated: Vec<(Range<usize>, Range<usize>)>,
    names: String,
}

/// One observation at the instant the socket applied it. An update of
/// several levels at one venue sequence remains indivisible. Successive
/// records can name the same listing on either side of a print.
pub enum Observation<'a> {
    Book {
        place: usize,
        listing: &'a exact::name::Agreement,
        book: &'a view::StreamBook,
    },
    Event(&'a Event),
}

fn observe_book(books: &StreamBooks, place: usize, emit: &mut impl FnMut(Observation<'_>)) {
    let (listing, book) = books.get(place).expect("changed book has a place");
    emit(Observation::Book { place, listing, book });
}

/// Note a listing the frame states a book of.
fn note(stated: &mut Vec<(Range<usize>, Range<usize>)>, names: &mut String, registry: &[u8], code: &[u8]) {
    let from = names.len();
    names.push_str(&String::from_utf8_lossy(registry));
    let middle = names.len();
    names.push_str(&String::from_utf8_lossy(code));
    stated.push((from..middle, middle..names.len()));
}

/// Note a book the frame changed, once for a run of changes to it.
fn changed_book(changed: &mut Vec<usize>, at_book: usize) {
    if changed.last() != Some(&at_book) {
        changed.push(at_book);
    }
}

fn retire_stream(books: &mut StreamBooks, changed: &mut Vec<usize>) {
    for place in 0..books.len() {
        if let Some(book) = books.book_mut(place).filter(|book| book.held) {
            book.retire();
            changed.push(place);
        }
    }
}

fn retire_listing(
    books: &mut StreamBooks,
    changed: &mut Vec<usize>,
    listing: &exact::name::Agreement,
    extent: BookExtent,
) {
    if extent == BookExtent::Full {
        let id = listing.id();
        if let Some(place) = books.find(id.registry(), id.code()) {
            if let Some(book) = books.book_mut(place).filter(|book| book.held) {
                book.retire();
                changed.push(place);
            }
        }
    }
}

impl BookReader {
    /// A reader of the books `message` states, for one socket of `origin` on `channel`; none
    /// where the message states no book.
    pub(crate) fn declared(codecs: Arc<Codecs>, message: Message, origin: &str, channel: &str, account: &str, stream_id: u64) -> Option<Self> {
        if !generated::states_books(message) {
            return None;
        }
        Some(Self::with(
            origin,
            channel,
            Source::Declared(Box::new(Declared {
                codecs, account: account.to_owned(), stream_id, message,
                statement: BookStatement::new(origin, channel),
                frame: BookFrame::default(),
                buffers: Buffers::default(),
            })),
        ))
    }

    /// A reader of the books the reader `codecs` binds to `channel` states, for the socket
    /// `stream_id` of `origin`, signed in as `account` (empty for a public one).
    pub(crate) fn decoded(codecs: Arc<Codecs>, origin: &str, channel: &str, account: &str, stream_id: u64, binary: Option<Binary>) -> Self {
        let source = Source::Decoded {
            decoder: Box::new(crate::SessionDecoder::with_codecs(codecs)),
            account: account.to_owned(),
            stream_id,
            binary: binary.map(|binary| Box::new((binary, BinaryBook::default()))),
        };
        Self::with(origin, channel, source)
    }

    fn with(origin: &str, channel: &str, source: Source) -> Self {
        Self {
            origin: origin.to_owned(),
            channel: channel.to_owned(),
            source,
            books: StreamBooks::default(),
            pairs: Vec::new(),
            updates: Vec::new(),
            changed: Vec::new(),
            stated: Vec::new(),
            names: String::new(),
        }
    }

    /// Read one frame of the socket and apply it to its books, `at` its origin's state as the
    /// fold holds it for the frame. The books it changed, by their place in [`Self::books`]; a
    /// refused frame changes none.
    pub fn read(&mut self, payload: &[u8], at: OriginState) -> Result<&[usize], DecodeError> {
        self.read_ordered(payload, at, |_| {})
    }

    /// Read the same frame as read(), exposing borrowed revisions before
    /// a later record in the same delivery can replace them.
    pub fn read_ordered(
        &mut self,
        payload: &[u8],
        at: OriginState,
        mut emit: impl FnMut(Observation<'_>),
    ) -> Result<&[usize], DecodeError> {
        self.changed.clear();
        self.stated.clear();
        self.names.clear();
        let Self { origin, channel, source, books, changed, stated, names, pairs, updates } = self;
        let events = match source {
            Source::Declared(declared) => {
                let Declared { message, statement, frame, buffers, codecs, account, stream_id } = &mut **declared;
                if generated::literal(*message, payload) {
                    return Ok(changed);
                }
                let doc = match Doc::scan_in(payload, std::mem::take(buffers)) {
                    Ok(doc) => doc,
                    Err((why, kept)) => {
                        *buffers = kept;
                        return Err(DecodeError::new(origin.as_str(), channel.as_str(), format!("json: {why}")));
                    }
                };
                frame.clear();
                let read = generated::read_books(*message, doc.root(), statement, frame);
                *buffers = doc.into_buffers();
                read?;
                if !frame.other && !frame.records.is_empty() {
                    for record in &frame.records {
                        let code = frame.codes[record.code.clone()].as_bytes();
                        let registry = record.registry.as_bytes();
                        let taken = match &record.stated {
                            Stated::Top => continue,
                            Stated::Snapshot { bids, asks } => {
                                let at_book = books.enter(registry, code);
                                books
                                    .book_mut(at_book)
                                    .is_some_and(|book| book.snapshot(&frame.pairs[bids.clone()], &frame.pairs[asks.clone()], record.sequence, at))
                                    .then_some(at_book)
                            }
                            Stated::Update { levels } => books.find(registry, code).filter(|at_book| {
                                let levels = frame.sided[levels.clone()].iter().map(|(side, price, qty)| (*side, LevelOp::SetLevel, *price, *qty));
                                books.book_mut(*at_book).is_some_and(|book| book.updates(levels, record.sequence, at))
                            }),
                        };
                        note(stated, names, registry, code);
                        if let Some(at_book) = taken {
                            observe_book(books, at_book, &mut emit);
                            changed_book(changed, at_book);
                        }
                    }
                    return Ok(changed);
                }
                // A declaration may mix records. Bind prints, ticks and books
                // from the same ordered reading before changing any ladder.
                codecs.decode(origin, channel, account, *stream_id, payload)?
            }
            Source::Decoded { decoder, account, stream_id, binary } => {
                // A binary frame of a channel whose reader reads a binary schema: its book straight
                // from the schema's integers, as the reader reads the same frame.
                let binary_frame = payload.first().is_some_and(|byte| *byte != b'{');
                if let Some((schema, book)) = binary.as_deref_mut().filter(|_| binary_frame) {
                    book.clear();
                    match schema {
                        Binary::KalshiPredictions => {
                            let yes = matches!(decoder.kalshi_use_yes_price.get(stream_id), Some(true));
                            crate::kalshi_sbe::read_books(channel, payload, yes, book)?;
                            let delivery = decoder.book_delivery(origin, channel, *stream_id, payload, book.stated.is_some())?;
                            if delivery.retire {
                                retire_stream(books, changed);
                                for &place in changed.iter() {
                                    observe_book(books, place, &mut emit);
                                }
                            }
                            if decoder.kalshi_removed.get(stream_id).is_some_and(|removed| removed.contains(&book.code)) {
                                return Ok(changed);
                            }
                        }
                        Binary::KalshiMargin => crate::kalshi_margin_sbe::read_books(channel, payload, book)?,
                    }
                    if book.stated.is_none() {
                        for event in &decoder.codecs().decode(origin, channel, account, *stream_id, payload)? {
                            emit(Observation::Event(event));
                        }
                        return Ok(changed);
                    }
                    let (registry, code) = (book.registry.as_bytes(), book.code.as_bytes());
                    let taken = match book.stated {
                        None => None,
                        Some(BinaryStated::Snapshot) => {
                            let at_book = books.enter(registry, code);
                            note(stated, names, registry, code);
                            books
                                .book_mut(at_book)
                                .is_some_and(|held| held.snapshot(&book.bids, &book.asks, book.sequence, at))
                                .then_some(at_book)
                        }
                        Some(BinaryStated::Update) => {
                            note(stated, names, registry, code);
                            books.find(registry, code).filter(|at_book| {
                                books
                                    .book_mut(*at_book)
                                    .is_some_and(|held| held.updates(book.updates.iter().copied(), book.sequence, at))
                            })
                        }
                    };
                    if let Some(at_book) = taken {
                        observe_book(books, at_book, &mut emit);
                        changed_book(changed, at_book);
                    }
                    return Ok(changed);
                }
                let mut events = decoder.decode_inbound(origin, channel, account, *stream_id, payload)?;
                let delivery = decoder.delivery(origin, channel, *stream_id, payload, &events)?;
                if delivery.retire {
                    retire_stream(books, changed);
                }
                if let Some((listing, extent)) = decoder.take_retired_subscription() {
                    retire_listing(books, changed, &listing, extent);
                }
                decoder.retain_subscribed(*stream_id, &mut events);
                for &place in changed.iter() {
                    observe_book(books, place, &mut emit);
                }
                events
            }
        };
        for event in &events {
            let taken = if let Event::BookSnapshot { listing, extent: BookExtent::Full, bids, asks, sequence, .. } = event {
                pairs.clear();
                pairs.extend(bids.iter().chain(asks).map(|level| (Figure::of(&level.price), Figure::of(&level.qty))));
                let id = listing.id();
                let at_book = books.enter(id.registry(), id.code());
                note(stated, names, id.registry(), id.code());
                books
                    .book_mut(at_book)
                    .is_some_and(|book| book.snapshot(&pairs[..bids.len()], &pairs[bids.len()..], *sequence, at))
                    .then_some(at_book)
            } else if let Event::BookUpdates { listing, updates: stated_updates, sequence, .. } = event {
                updates.clear();
                updates.extend(stated_updates.iter().map(|u| (u.side, u.op, Figure::of(&u.price), Figure::of(&u.qty))));
                let id = listing.id();
                note(stated, names, id.registry(), id.code());
                books.find(id.registry(), id.code()).filter(|at_book| {
                    books.book_mut(*at_book).is_some_and(|book| book.updates(updates.iter().copied(), *sequence, at))
                })
            } else {
                emit(Observation::Event(event));
                None
            };
            if let Some(at_book) = taken {
                observe_book(books, at_book, &mut emit);
                changed_book(changed, at_book);
            }
        }
        Ok(changed)
    }

    /// Bind the stream's native requests and immediately withdraw cancelled
    /// subscriptions. These are the bytes the session decoder sees on tape.
    pub fn outbound(&mut self, payload: &[u8]) -> &[usize] {
        self.changed.clear();
        if let Source::Decoded { decoder, stream_id, .. } = &mut self.source {
            for (listing, extent) in decoder.observe_outbound(&self.origin, &self.channel, *stream_id, payload) {
                retire_listing(&mut self.books, &mut self.changed, &listing, extent);
            }
        }
        &self.changed
    }

    /// The listings the last frame read stated a full book of, or changes to one, in order: each
    /// by its registry and code.
    pub fn stated(&self) -> impl Iterator<Item = (&str, &str)> + '_ {
        self.stated.iter().map(|(registry, code)| (&self.names[registry.clone()], &self.names[code.clone()]))
    }

    pub fn books(&self) -> &StreamBooks {
        &self.books
    }

    pub fn books_mut(&mut self) -> &mut StreamBooks {
        &mut self.books
    }
}
