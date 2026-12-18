//! The immutable grant commits the ordered market dependencies. Its exercise
//! supplies the exact publications observed when the trigger fired.
use std::sync::{Arc, Mutex};

use intake::guards::{book_breached, stream_breached};
use intake::liquidity::{scaled_i64_to_q, CellWitness};
use tape::shm::cells::{CellRead, CellsReader, PreparedBook, PreparedSeries, SweepError, NO_SEQUENCE, NO_STREAM, NO_VALID_TIME};
use view::encoding::{Encoded, Input};
use view::{Act, Exercise, GuardSource, MarketRead, OrderRequest};

pub(super) type Reader = Arc<Mutex<CellsReader>>;

fn requires_quote_reads(request: &OrderRequest) -> bool {
    matches!(request.act, Act::RfqQuote { .. }) && !request.guards.is_empty()
}

/// The order is a prefix of the conditional message. An empty extension
/// cannot represent an exercise and trailing bytes are never ignored.
pub(super) fn decode(payload: &[u8]) -> Option<Exercise> {
    let mut input = Input::new(payload);
    let Ok(request) = OrderRequest::decode(&mut input) else { return None };
    let reads = if input.is_empty() {
        if requires_quote_reads(&request) {
            return None;
        }
        Vec::new()
    } else {
        let Ok(reads) = Vec::<MarketRead>::decode(&mut input) else { return None };
        if reads.is_empty() || !input.is_empty() || request.decision.is_none() {
            return None;
        }
        reads
    };
    Some(Exercise { request, reads })
}

/// Common structural, order and clock checks for live admission and replay.
pub(crate) fn check(exercise: &Exercise, now: u64) -> Result<(), &'static str> {
    structure(exercise)?;
    clocks(exercise, now)
}

fn structure(exercise: &Exercise) -> Result<(), &'static str> {
    let request = &exercise.request;
    if exercise.reads.is_empty() {
        if requires_quote_reads(request) {
            return Err("incomplete_market_reads");
        }
        return Ok(());
    }
    let (listing, immediate) = match &request.act {
        Act::Enter { listing, immediate, .. } => (listing, *immediate),
        Act::RfqQuote { listing, .. } => (listing, false),
        Act::Cancel { .. } => return Err("conditional_cancel"),
    };
    let decision = request.decision.as_ref().ok_or("missing_decision_reference")?;
    if exercise.reads.len() != request.guards.len() + usize::from(immediate) {
        return Err("incomplete_market_reads");
    }
    for (index, read) in exercise.reads.iter().enumerate() {
        // The ledger generation is fixed. A trigger can observe a later
        // publication, whose own receipt and clocks are checked separately.
        if read.generation != decision.cut || read.version != decision.menu {
            return Err("market_decision_mismatch");
        }
        match request.guards.get(index) {
            Some(guard) if read.source == guard.source => {}
            Some(_) => return Err("wrong_guard_read"),
            None => match &read.source {
                GuardSource::Book { origin, listing: target }
                    if origin == &request.origin && target == listing => {}
                GuardSource::Book { .. } | GuardSource::Stream { .. } => return Err("wrong_immediate_book"),
            },
        }
        match read.source {
            GuardSource::Book { .. } => {
                if read.stream_label.is_some() || read.epoch.is_none() || read.valid_ns.is_some() {
                    return Err("invalid_book_identity");
                }
            }
            GuardSource::Stream { .. } => {
                if read.stream_label.is_none() || read.epoch.is_some() {
                    return Err("invalid_series_identity");
                }
            }
        }
    }
    Ok(())
}

pub(super) fn clocks(exercise: &Exercise, now: u64) -> Result<(), &'static str> {
    let request = &exercise.request;
    for read in &exercise.reads {
        if read.cut == 0 || read.cell_sequence == 0 || !read.cell_sequence.is_multiple_of(2) {
            return Err("invalid_market_publication");
        }
        if now < read.stamp.monotonic_ns || now >= request.deadline_monotonic_ns {
            return Err("market_read_expired_or_extended");
        }
        // `u64::MAX` designates a guard- and source-epoch-covered dependency whose liveness is
        // enforced directly at wire time by `Market::validate` (epoch, stream_id, flags, and
        // QuoteGuard / SemanticGuard), with no artificial transport wall-clock cutoff.
        if read.max_age_ns != u64::MAX {
            let valid_until = read.stamp.monotonic_ns.checked_add(read.max_age_ns)
                .ok_or("market_age_overflow")?;
            if request.deadline_monotonic_ns > valid_until {
                return Err("market_read_expired_or_extended");
            }
        }
    }
    Ok(())
}

pub(super) fn target_matches(exercise: &Exercise, witness: Option<&CellWitness>) -> bool {
    if !matches!(exercise.request.act, Act::Enter { immediate: true, .. }) || exercise.reads.is_empty() {
        return true;
    }
    matches!((exercise.reads.last(), witness), (Some(read), Some(w))
        if read.slot == w.slot && Some(read.cut) == w.receipt_seq.checked_add(1)
            && read.epoch == Some(w.epoch))
}

#[cfg(test)]
fn same_read(read: &MarketRead, sequence: u64, receipt: u64, wall: u64, monotonic: u64, stream: Option<u64>) -> bool {
    read.cell_sequence == sequence && receipt.checked_add(1) == Some(read.cut)
        && read.stamp.wall_ns == wall && read.stamp.monotonic_ns == monotonic && read.stream_id == stream
}

pub(super) fn check_book(guard: Option<&view::QuoteGuard>, book: &CellRead) -> Result<(), &'static str> {
    if let Some(guard) = guard {
        let price = |levels: &[(i64, i64)], scale| {
            levels.first().map(|&(p, _)| scaled_i64_to_q(p, scale))
                .transpose().map_err(|_| "invalid_guard_price")
        };
        let bid = price(&book.bids, book.bid_scales.0)?;
        let ask = price(&book.asks, book.ask_scales.0)?;
        if book_breached(guard, bid.as_ref(), ask.as_ref()) {
            return Err("book_guard_breached");
        }
    }
    Ok(())
}

/// The preparation thread alone resolves names and maps files. Each grant
/// owns the exact mappings it was issued against, including the origin mark.
pub(crate) struct Sources {
    path: std::path::PathBuf,
    run: u64,
    reader: Option<CellsReader>,
}

impl Sources {
    pub(crate) fn new(path: std::path::PathBuf, run: u64) -> Self {
        Self { path, run, reader: None }
    }

    pub(crate) fn fork(&self) -> Self {
        Self::new(self.path.clone(), self.run)
    }

    pub(super) fn cells_reader(&mut self) -> Result<(&std::path::Path, u64, &mut CellsReader), &'static str> {
        if self.reader.as_ref().is_none_or(|reader| !reader.current()) {
            self.reader = Some(CellsReader::open(&self.path).map_err(|_| "missing_market_cells")?);
        }
        let reader = self.reader.as_mut().ok_or("missing_market_cells")?;
        if reader.run() != self.run || !reader.current() {
            return Err("foreign_market_run");
        }
        Ok((&self.path, self.run, reader))
    }

    pub(super) fn bind(&mut self, template: &Exercise) -> Result<Market, &'static str> {
        structure(template)?;
        let request = &template.request;
        let target = match &request.act {
            Act::Enter { listing, post_only: false, .. } => Some(listing),
            Act::Enter { .. } | Act::Cancel { .. } | Act::RfqQuote { .. } => None,
        };
        if template.reads.is_empty() && target.is_none() {
            return Ok(Market { inputs: Vec::new(), target: None });
        }
        if self.reader.as_ref().is_none_or(|reader| !reader.current()) {
            self.reader = Some(CellsReader::open(&self.path).map_err(|_| "missing_market_cells")?);
        }
        let reader = self.reader.as_mut().ok_or("missing_market_cells")?;
        if reader.run() != self.run || !reader.current() {
            return Err("foreign_market_run");
        }
        let mut inputs: Vec<_> = template.reads.iter().map(|read| {
            if read.run != self.run {
                return Err("foreign_market_run");
            }
            match &read.source {
                GuardSource::Book { origin, listing } => {
                    let id = listing.id();
                    if reader.slot(origin, id.registry(), id.code()) != Some(read.slot) {
                        return Err("market_book_changed");
                    }
                    pin_book(reader, origin, read.slot, Some(read))
                }
                GuardSource::Stream { party, quantity } => {
                    let label = read.stream_label.as_ref().ok_or("missing_series_label")?;
                    if reader.series(
                        (party.id().registry(), party.id().code()),
                        (quantity.id().registry(), quantity.id().code()), label.as_bytes(),
                    ) != Some(read.slot) {
                        return Err("market_series_changed");
                    }
                    let series = reader.prepare_series(read.slot).ok_or("market_series_changed")?;
                    Ok(Source::Series(series))
                }
            }
        }).collect::<Result<_, _>>()?;
        let target = if let Some(listing) = target {
            let id = listing.id();
            let slot = reader.slot(&request.origin, id.registry(), id.code()).ok_or("market_book_changed")?;
            let index = match template.reads.iter().rposition(|read| matches!(
                &read.source, GuardSource::Book { origin, listing: held }
                    if origin == &request.origin && held == listing
            )) {
                Some(index) => index,
                None => {
                    let index = inputs.len();
                    inputs.push(pin_book(reader, &request.origin, slot, None)?);
                    index
                }
            };
            Some((index, slot))
        } else {
            None
        };
        Ok(Market { inputs, target })
    }
}

fn pin_book(reader: &mut CellsReader, origin: &str, slot: u32, read: Option<&MarketRead>) -> Result<Source, &'static str> {
    let mut image = CellRead::default();
    if !reader.read(slot, &mut image) || image.flags & !(NO_SEQUENCE | NO_STREAM) != 0
        || read.is_some_and(|read| Some(image.epoch) != read.epoch
            || (image.flags & NO_STREAM == 0).then_some(image.stream_id) != read.stream_id)
    {
        return Err("market_book_changed");
    }
    let owner = reader.slot(origin, b"", b"").ok_or("market_book_changed")?;
    let book = reader.prepare_book(slot, owner, image.epoch, image.seq).ok_or("market_book_changed")?;
    Ok(Source::Book(book, Mutex::new(image)))
}

fn book_error(error: SweepError) -> &'static str {
    match error {
        SweepError::Replaced | SweepError::Retired => "market_book_changed",
        SweepError::Moved => "market_ladder_moved",
    }
}

enum Source {
    Book(PreparedBook, Mutex<CellRead>),
    Series(PreparedSeries),
}

pub(super) struct Market {
    inputs: Vec<Source>,
    target: Option<(usize, u32)>,
}

impl Market {
    /// Only the checked slot can supply the exercised target image. Reads the current live book
    /// so non-breaching updates between reactor emission and boundary commit never kill valid orders.
    pub(super) fn target(&self, _exercise: &Exercise) -> Result<Option<(u32, CellRead)>, &'static str> {
        let Some((index, slot)) = self.target else { return Ok(None) };
        let Source::Book(book, image) = &self.inputs[index] else {
            return Err("market_target_mismatch");
        };
        let mut image = image.try_lock().map_err(|_| "market_reader_busy")?;
        let storage = std::mem::take(&mut *image);
        let full = book.copy_current(storage).map_err(book_error)?;
        Ok(Some((slot, full)))
    }

    pub(super) fn verify_target(&self, sequence: Option<u64>) -> Result<(), &'static str> {
        let Some((index, _)) = self.target else { return Ok(()) };
        let Source::Book(book, _) = &self.inputs[index] else {
            return Err("market_target_mismatch");
        };
        book.verify_at(sequence.ok_or("market_target_mismatch")?).map_err(book_error)
    }

    /// Validate against the CURRENT live SHM cells (epoch, stream_id, active flags, QuoteGuard /
    /// stream guard) and refresh `exercise.reads` to the exact live cell witnesses BEFORE WAL
    /// serialization and evidence pinning. Eliminates exact-sequence lockstep between the reactor
    /// and order boundary while preserving 100% deterministic `order_audit` replay parity.
    pub(super) fn refresh_and_validate(
        &self,
        exercise: &mut Exercise,
        target_cell: Option<&CellRead>,
        run: u64,
        now: u64,
    ) -> Result<(), &'static str> {
        if self.inputs.len() < exercise.reads.len() {
            return Err("incomplete_market_reads");
        }
        let target_index = self.target.map(|(idx, _)| idx);
        let mut live_now = now;
        for (index, (source, read)) in self.inputs.iter().zip(&mut exercise.reads).enumerate() {
            if read.run != run {
                return Err("foreign_market_run");
            }
            let guard = exercise.request.guards.get(index);
            match source {
                Source::Book(book, image) => {
                    if read.valid_ns.is_some() {
                        return Err("invalid_book_identity");
                    }
                    let mut image = image.try_lock().map_err(|_| "market_reader_busy")?;
                    let live = if target_index == Some(index) {
                        match target_cell {
                            Some(tc) => tc,
                            None => {
                                *image = book.touch_current(std::mem::take(&mut *image)).map_err(book_error)?;
                                &*image
                            }
                        }
                    } else {
                        *image = book.touch_current(std::mem::take(&mut *image)).map_err(book_error)?;
                        &*image
                    };
                    let stream = (live.flags & NO_STREAM == 0).then_some(live.stream_id);
                    if live.flags & !(NO_SEQUENCE | NO_STREAM) != 0
                        || read.epoch != Some(live.epoch)
                        || read.stream_id != stream
                    {
                        return Err("market_book_changed");
                    }
                    let next_cut = live.receipt.checked_add(1).ok_or("invalid_market_publication")?;
                    if next_cut < read.cut {
                        return Err("market_book_changed");
                    }
                    check_book(guard, live)?;
                    read.cell_sequence = live.seq;
                    read.cut = next_cut;
                    read.stamp = view::Stamp {
                        wall_ns: live.wall_ns,
                        monotonic_ns: live.monotonic_ns,
                    };
                    if live.monotonic_ns > live_now {
                        live_now = live.monotonic_ns;
                    }
                }
                Source::Series(series) => {
                    let tick = series.read_current().map_err(|_| "market_series_changed")?;
                    let stream = (tick.flags & NO_STREAM == 0).then_some(tick.stream_id);
                    if tick.flags & !(tape::shm::cells::BINARY | NO_STREAM | NO_VALID_TIME) != 0
                        || read.stream_id != stream
                    {
                        return Err("market_series_changed");
                    }
                    let next_cut = tick.receipt.checked_add(1).ok_or("invalid_market_publication")?;
                    if next_cut < read.cut {
                        return Err("market_series_changed");
                    }
                    let value = intake::book_cells::series_quantity(tick.value, tick.scale, tick.flags)
                        .ok_or("invalid_series_scale")?;
                    if stream_breached(guard.ok_or("missing_series_guard")?, &value) {
                        return Err("series_guard_breached");
                    }
                    read.cell_sequence = tick.seq;
                    read.cut = next_cut;
                    read.stamp = view::Stamp {
                        wall_ns: tick.wall_ns,
                        monotonic_ns: tick.monotonic_ns,
                    };
                    read.valid_ns = (tick.flags & NO_VALID_TIME == 0).then_some(tick.valid_ns);
                    if tick.monotonic_ns > live_now {
                        live_now = tick.monotonic_ns;
                    }
                }
            }
        }
        clocks(exercise, live_now)
    }

    /// Pre-write live guard check right before socket transmission: checks epoch, stream_id,
    /// active flags, deadline, and QuoteGuard / stream guard against current SHM cells without
    /// rejecting on non-breaching sequence updates during WAL persistence.
    pub(super) fn validate_live(&self, exercise: &Exercise, run: u64, now: u64) -> Result<(), &'static str> {
        if now >= exercise.request.deadline_monotonic_ns {
            return Err("market_read_expired_or_extended");
        }
        if self.inputs.len() < exercise.reads.len() {
            return Err("incomplete_market_reads");
        }
        for (index, (source, read)) in self.inputs.iter().zip(&exercise.reads).enumerate() {
            if read.run != run {
                return Err("foreign_market_run");
            }
            let guard = exercise.request.guards.get(index);
            match source {
                Source::Book(book, image) => {
                    if read.valid_ns.is_some() {
                        return Err("invalid_book_identity");
                    }
                    let mut image = image.try_lock().map_err(|_| "market_reader_busy")?;
                    *image = book.touch_current(std::mem::take(&mut *image)).map_err(book_error)?;
                    let stream = (image.flags & NO_STREAM == 0).then_some(image.stream_id);
                    if image.flags & !(NO_SEQUENCE | NO_STREAM) != 0
                        || read.epoch != Some(image.epoch)
                        || read.stream_id != stream
                    {
                        return Err("market_book_changed");
                    }
                    check_book(guard, &image)?;
                }
                Source::Series(series) => {
                    let tick = series.read_current().map_err(|_| "market_series_changed")?;
                    let stream = (tick.flags & NO_STREAM == 0).then_some(tick.stream_id);
                    if tick.flags & !(tape::shm::cells::BINARY | NO_STREAM | NO_VALID_TIME) != 0
                        || read.stream_id != stream
                    {
                        return Err("market_series_changed");
                    }
                    let value = intake::book_cells::series_quantity(tick.value, tick.scale, tick.flags)
                        .ok_or("invalid_series_scale")?;
                    if stream_breached(guard.ok_or("missing_series_guard")?, &value) {
                        return Err("series_guard_breached");
                    }
                }
            }
        }
        Ok(())
    }

    /// Both compact and complete requests have passed the immutable slot
    /// commitment. Recheck only the actual publication and current clocks.
    #[cfg(test)]
    pub(super) fn validate(&self, exercise: &Exercise, run: u64, now: u64) -> Result<(), &'static str> {
        clocks(exercise, now)?;
        if self.inputs.len() < exercise.reads.len() {
            return Err("incomplete_market_reads");
        }
        for (index, (source, read)) in self.inputs.iter().zip(&exercise.reads).enumerate() {
            if read.run != run {
                return Err("foreign_market_run");
            }
            let guard = exercise.request.guards.get(index);
            match source {
                Source::Book(book, image) => {
                    if read.valid_ns.is_some() {
                        return Err("invalid_book_identity");
                    }
                    let mut image = image.try_lock().map_err(|_| "market_reader_busy")?;
                    *image = book.touch_at(read.cell_sequence, std::mem::take(&mut *image)).map_err(book_error)?;
                    if image.flags & !(NO_SEQUENCE | NO_STREAM) != 0
                        || read.epoch != Some(image.epoch)
                        || !same_read(read, image.seq, image.receipt, image.wall_ns, image.monotonic_ns,
                            (image.flags & NO_STREAM == 0).then_some(image.stream_id))
                    {
                        return Err("market_book_changed");
                    }
                    check_book(guard, &image)?;
                }
                Source::Series(series) => {
                    let tick = series.read_at(read.cell_sequence).map_err(|_| "market_series_changed")?;
                    if tick.flags & !(tape::shm::cells::BINARY | NO_STREAM | NO_VALID_TIME) != 0
                        || read.valid_ns != (tick.flags & NO_VALID_TIME == 0).then_some(tick.valid_ns)
                        || !same_read(read, tick.seq, tick.receipt, tick.wall_ns, tick.monotonic_ns,
                            (tick.flags & NO_STREAM == 0).then_some(tick.stream_id))
                    {
                        return Err("market_series_changed");
                    }
                    let value = intake::book_cells::series_quantity(tick.value, tick.scale, tick.flags)
                        .ok_or("invalid_series_scale")?;
                    if stream_breached(guard.ok_or("missing_series_guard")?, &value) {
                        return Err("series_guard_breached");
                    }
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::name::{Agreement, Party, Quantity, Scoped};
    use exact::num::Q;
    use tape::shm::cells::{CellBook, Cells, SeriesValue};

    fn validate(exercise: &Exercise, reader: &Mutex<Sources>, run: u64, now: u64) -> Result<(), &'static str> {
        let market = reader.lock().unwrap().bind(exercise)?;
        market.validate(exercise, run, now)
    }
    use view::{DecisionRef, OrderIntent, QuoteGuard, Stamp};

    #[test]
    fn a_fresh_series_and_an_executable_book_must_still_be_the_observed_publications() {
        let dir = std::env::temp_dir().join(format!("exercise-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("temporary cells");
        let path = dir.join("cells");
        let cells = Cells::create(&path, 13).expect("cells");
        let source = GuardSource::Stream {
            party: Party::of(Scoped::of(b"party", b"cf benchmarks")),
            quantity: Quantity::of(Scoped::of(b"quantity", b"BRTI")),
        };
        let mut unit = Vec::new();
        view::encoding::Encoded::encode(
            &exact::unit::UnitSpec::of(
                exact::unit::Dimension::Ratio,
                exact::unit::Denominator::One,
                exact::num::PosQ::one(),
            ),
            &mut unit,
        );
        let slot = cells.series((b"party", b"cf benchmarks"), (b"quantity", b"BRTI"), b"BRTI", &unit)
            .expect("tick");
        let tick = SeriesValue { value: 10_123_456, scale: 2, flags: 0, valid_ns: 72,
            receipt: 40, wall_ns: 75, monotonic_ns: 80, stream_id: 69, seq: 0 };
        cells.write_series(slot, &tick);
        let listing = Agreement::of(Scoped::of(b"kalshi market", b"KXBTC"));
        let book = cells.slot("kalshi", b"kalshi market", b"KXBTC").expect("book");
        let snapshot = CellBook {
            book_sequence: 6, receipt: 42, epoch: 9, wall_ns: 77, monotonic_ns: 82, stream_id: 3,
            bid_scales: (2, 0), ask_scales: (2, 0), flags: 0, bids: &[(45, 10)], asks: &[(47, 5)],
        };
        cells.write(book, &snapshot).expect("publish");
        let reader = Mutex::new(Sources::new(path.clone(), 13));
        let upstream = MarketRead {
            source: source.clone(), stream_label: Some("BRTI".into()), run: 13, slot, cell_sequence: 2,
            epoch: None, stream_id: Some(69), generation: 39, version: [7; 32], cut: 41,
            stamp: Stamp { wall_ns: 75, monotonic_ns: 80 }, valid_ns: Some(72), max_age_ns: 20,
        };
        let target = MarketRead {
            source: GuardSource::Book { origin: "kalshi".into(), listing: listing.clone() },
            stream_label: None, slot: book, epoch: Some(9), stream_id: Some(3), cut: 43,
            stamp: Stamp { wall_ns: 77, monotonic_ns: 82 }, valid_ns: None, ..upstream.clone()
        };
        let request = OrderRequest {
            client_order_id: "conditional".into(), origin: "kalshi".into(), account: None,
            act: Act::Enter {
                listing, intent: OrderIntent::BuyLong, quantity: Q::one(),
                limit: scaled_i64_to_q(47, 2).expect("limit"), immediate: true, post_only: false,
            },
            deadline_monotonic_ns: 100,
            decision: Some(DecisionRef { menu: [7; 32], alternative: 0, chain: [9; 32], cut: 39 }),
            guards: vec![QuoteGuard { source, low: Some(Q::from_u64(100_000)), high: None }],
            contingent: None,
            semantic: None,
        };
        let good = Exercise { request, reads: vec![upstream, target] };
        let mut bytes = Vec::new();
        good.encode(&mut bytes);
        assert!(decode(&bytes).is_some_and(|decoded| decoded == good));
        bytes.pop();
        assert!(decode(&bytes).is_none());
        // Exact cold encoding must survive varying LEB lengths and both
        // validity tags, including repeated authorization on the same slot.
        let mut template = good.clone();
        view::encoding::GrantTrigger::reset(&mut template);
        let wal = super::super::GrantBytes::prepare(&template);
        for value in [0, 1, 127, 128, 16_384, u64::MAX] {
            let mut exercise = good.clone();
            exercise.request.deadline_monotonic_ns = value;
            for read in &mut exercise.reads {
                read.cell_sequence = value;
                read.cut = value;
                read.stamp = Stamp { wall_ns: value, monotonic_ns: value };
            }
            exercise.reads[0].valid_ns = (value != 0).then_some(value);
            let mut written = Vec::new();
            wal.write(&mut written, &exercise).unwrap();
            let mut canonical = Vec::new();
            exercise.encode(&mut canonical);
            assert_eq!(written, serde_json::to_vec(&canonical).unwrap());
        }
        assert!(wal.write(&mut Vec::new(), &Exercise {
            request: good.request.clone(), reads: Vec::new(),
        }).is_err());
        let pinned = reader.lock().unwrap().bind(&good).unwrap();
        assert_eq!(pinned.validate(&good, 13, 99), Ok(()));
        assert_eq!(pinned.target(&good).unwrap().unwrap().0, book);
        let mut gtc = good.clone();
        if let Act::Enter { immediate, .. } = &mut gtc.request.act {
            *immediate = false;
        }
        gtc.reads.pop();
        // A GTC can cross even when its independent signal has no book read.
        let mut missing = gtc.clone();
        if let Act::Enter { listing, .. } = &mut missing.request.act {
            *listing = Agreement::of(Scoped::of(b"kalshi market", b"NO-CELL"));
        }
        assert!(matches!(reader.lock().unwrap().bind(&missing), Err("market_book_changed")));
        let resting = reader.lock().unwrap().bind(&gtc).unwrap();
        let (target_slot, admitted) = resting.target(&gtc).unwrap().unwrap();
        assert_eq!(target_slot, book);
        assert_eq!(resting.verify_target(Some(admitted.seq)), Ok(()));
        let mut forged = good.clone();
        forged.reads[1].valid_ns = Some(0);
        assert_eq!(pinned.validate(&forged, 13, 99), Err("invalid_book_identity"));
        let mut quote = good.clone();
        quote.request.act = Act::RfqQuote {
            listing: Agreement::of(Scoped::of(b"kalshi market", b"KXBTC")),
            observed: Stamp { wall_ns: 75, monotonic_ns: 80 },
            rfq_id: "invitation".into(), rfq_cut: 39,
            yes_bid: scaled_i64_to_q(45, 2).unwrap(),
            no_bid: scaled_i64_to_q(53, 2).unwrap(),
            rest_remainder: false,
        };
        assert_eq!(check(&quote, 99), Err("incomplete_market_reads"));
        quote.reads.pop();
        assert_eq!(validate(&quote, &reader, 13, 99), Ok(()));
        assert_eq!(validate(&quote, &reader, 13, 100), Err("market_read_expired_or_extended"));
        let mut payload = Vec::new();
        quote.request.encode(&mut payload);
        assert!(decode(&payload).is_none());
        quote.reads.encode(&mut payload);
        assert!(decode(&payload).is_some_and(|decoded| decoded == quote));
        quote.reads.clear();
        assert_eq!(check(&quote, 99), Err("incomplete_market_reads"));
        assert_eq!(validate(&good, &reader, 13, 100), Err("market_read_expired_or_extended"));
        assert_eq!(validate(&good, &reader, 14, 82), Err("foreign_market_run"));
        let mut forged = good.clone();
        forged.reads[0].generation = 41;
        assert_eq!(validate(&forged, &reader, 13, 83), Err("market_decision_mismatch"));
        let mut forged = good.clone();
        forged.reads[1].version[0] ^= 1;
        assert_eq!(check(&forged, 83), Err("market_decision_mismatch"));
        let mut forged = good.clone();
        forged.reads[0].stream_label = Some("another".into());
        assert_eq!(validate(&forged, &reader, 13, 83), Err("market_series_changed"));
        let mut forged = good.clone();
        forged.reads[1].epoch = Some(8);
        assert_eq!(validate(&forged, &reader, 13, 83), Err("market_book_changed"));
        let mut forged = good.clone();
        forged.reads.swap(0, 1);
        assert_eq!(check(&forged, 83), Err("wrong_guard_read"));
        let mut forged = good.clone();
        forged.request.guards[0].low = Some(Q::from_u64(102_000));
        assert_eq!(validate(&forged, &reader, 13, 83), Err("series_guard_breached"));
        // Same price and same timestamps, another publication. A pre-WAL
        // observation is no longer authority to write.
        cells.write(book, &snapshot).expect("republish");
        assert_eq!(pinned.validate(&good, 13, 83), Err("market_book_changed"));
        assert_eq!(resting.verify_target(Some(admitted.seq)), Err("market_book_changed"));
        assert_eq!(resting.target(&gtc).unwrap().unwrap().1.seq, admitted.seq + 2);
        cells.write_series(slot, &tick);
        assert_eq!(pinned.validate(&good, 13, 83), Err("market_series_changed"));
        std::fs::remove_dir_all(dir).expect("temporary cells");
    }

    #[test]
    fn calm_book_with_stream_continuity_admits_until_deadline_and_rejects_on_retire_or_epoch_gap() {
        let dir = std::env::temp_dir().join(format!("exercise-calm-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("temporary cells");
        let path = dir.join("cells");
        let cells = Cells::create(&path, 21).expect("cells");
        let listing = Agreement::of(Scoped::of(b"kalshi market", b"KXCALM"));
        let slot = cells.slot("kalshi", b"kalshi market", b"KXCALM").expect("book");
        // Calm book last changed at 4s while its contiguous WS stream (stream_id = 3)
        // is verified active at 10s -> continuity max_age = (10 - 4) + 2 = 8s -> valid until 12s.
        let snapshot = CellBook {
            book_sequence: 10, receipt: 100, epoch: 4, wall_ns: 4_000, monotonic_ns: 4_000_000_000,
            stream_id: 3, bid_scales: (2, 0), ask_scales: (2, 0), flags: 0,
            bids: &[(45, 10)], asks: &[(47, 5)],
        };
        cells.write(slot, &snapshot).expect("publish calm book");
        let reader = Mutex::new(Sources::new(path.clone(), 21));
        let target = MarketRead {
            source: GuardSource::Book { origin: "kalshi".into(), listing: listing.clone() },
            stream_label: None, run: 21, slot, cell_sequence: 2, epoch: Some(4),
            stream_id: Some(3), generation: 105, version: [3; 32], cut: 101,
            stamp: Stamp { wall_ns: 4_000, monotonic_ns: 4_000_000_000 },
            valid_ns: None, max_age_ns: 8_000_000_000,
        };
        let request = OrderRequest {
            client_order_id: "calm-take".into(), origin: "kalshi".into(), account: None,
            act: Act::Enter {
                listing, intent: OrderIntent::BuyLong, quantity: Q::one(),
                limit: scaled_i64_to_q(47, 2).expect("limit"), immediate: true, post_only: false,
            },
            deadline_monotonic_ns: 12_000_000_000,
            decision: Some(DecisionRef { menu: [3; 32], alternative: 0, chain: [5; 32], cut: 105 }),
            guards: Vec::new(),
            contingent: None,
            semantic: None,
        };
        let good = Exercise { request, reads: vec![target] };
        // Positive: calm 4s-old book executes cleanly at 10.5s (inside 12s continuity deadline).
        assert_eq!(validate(&good, &reader, 21, 10_500_000_000), Ok(()));
        // Positive + Adversarial: an earlier binding deadline (e.g. fixing/grant at 11s)
        // remains strictly enforced ahead of raw_stamp + max_age_ns (12s).
        let mut earlier = good.clone();
        earlier.request.deadline_monotonic_ns = 11_000_000_000;
        assert_eq!(validate(&earlier, &reader, 21, 10_500_000_000), Ok(()));
        assert_eq!(
            validate(&earlier, &reader, 21, 11_000_000_000),
            Err("market_read_expired_or_extended")
        );
        // Adversarial: extending deadline past raw_stamp + max_age_ns is refused.
        let mut extended = good.clone();
        extended.request.deadline_monotonic_ns = 12_000_000_001;
        assert_eq!(validate(&extended, &reader, 21, 10_500_000_000), Err("market_read_expired_or_extended"));
        // Adversarial: stream disconnect / epoch bump immediately invalidates the calm book.
        let mut bumped = snapshot;
        bumped.epoch = 5;
        cells.write(slot, &bumped).expect("epoch bump");
        assert_eq!(validate(&good, &reader, 21, 10_500_000_000), Err("market_book_changed"));
        // Adversarial: stream retirement clears the book (`NO_BOOK`) and rejects exercise.
        let retired = CellBook {
            book_sequence: 11, receipt: 102, epoch: 6, wall_ns: 11_000,
            monotonic_ns: 11_000_000_000, stream_id: 3, bid_scales: (2, 0), ask_scales: (2, 0),
            flags: tape::shm::cells::NO_BOOK, bids: &[], asks: &[],
        };
        cells.write(slot, &retired).expect("retire");
        assert_eq!(validate(&good, &reader, 21, 11_100_000_000), Err("market_book_changed"));
        std::fs::remove_dir_all(dir).expect("temporary cells");
    }

    #[test]
    fn guard_and_epoch_covered_order_executes_past_60s_and_fences_immediately_on_breach_or_epoch_bump() {
        let dir = std::env::temp_dir().join(format!(
            "semarb-exercise-unguarded-wall-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("temporary cells");
        let path = dir.join("books.cells");
        let cells = Cells::create(&path, 22).expect("cells");
        cells.origin("kalshi", 4, false).expect("open origin");
        let slot = cells.slot("kalshi", b"kalshi market", b"KX-GUARD").expect("book");
        let bids = [(46i64, 5i64)];
        let asks = [(47i64, 5i64)];
        let snapshot = CellBook {
            book_sequence: 10,
            receipt: 100,
            epoch: 4,
            wall_ns: 4_000,
            monotonic_ns: 4_000_000_000,
            stream_id: 3,
            bid_scales: (2, 0),
            ask_scales: (2, 0),
            flags: 0,
            bids: &bids,
            asks: &asks,
        };
        cells.write(slot, &snapshot).expect("publish book");
        let reader = Mutex::new(Sources::new(path, 22));
        let listing = Agreement::of(Scoped::of(b"kalshi market", b"KX-GUARD"));
        let book_source = GuardSource::Book {
            origin: "kalshi".into(),
            listing: listing.clone(),
        };
        let target = MarketRead {
            source: book_source.clone(),
            stream_label: None,
            run: 22,
            slot,
            cell_sequence: 2,
            epoch: Some(4),
            stream_id: Some(3),
            generation: 105,
            version: [3; 32],
            cut: 101,
            stamp: Stamp {
                wall_ns: 4_000,
                monotonic_ns: 4_000_000_000,
            },
            valid_ns: None,
            max_age_ns: u64::MAX,
        };
        let request = OrderRequest {
            client_order_id: "guarded-long-lived".into(),
            origin: "kalshi".into(),
            account: None,
            act: Act::Enter {
                listing,
                intent: OrderIntent::BuyLong,
                quantity: Q::one(),
                limit: scaled_i64_to_q(47, 2).expect("limit"),
                immediate: false,
                post_only: true,
            },
            deadline_monotonic_ns: u64::MAX,
            decision: Some(DecisionRef {
                menu: [3; 32],
                alternative: 0,
                chain: [5; 32],
                cut: 105,
            }),
            guards: vec![QuoteGuard {
                source: book_source,
                low: Some(scaled_i64_to_q(46, 2).expect("low")),
                high: Some(scaled_i64_to_q(47, 2).expect("high")),
            }],
            contingent: None,
            semantic: None,
        };
        let good = Exercise {
            request,
            reads: vec![target],
        };
        // Positive: guarded order executes cleanly 5 minutes (300 s) later while guard + epoch hold.
        assert_eq!(validate(&good, &reader, 22, 304_000_000_000), Ok(()));
        // Adversarial: explicit economic deadline still strictly enforces expiry.
        let mut econ = good.clone();
        econ.request.deadline_monotonic_ns = 200_000_000_000;
        assert_eq!(
            validate(&econ, &reader, 22, 200_000_000_000),
            Err("market_read_expired_or_extended")
        );
        // Adversarial: finite max_age_ns overflow still fails closed.
        let mut overflow = good.clone();
        overflow.reads[0].max_age_ns = u64::MAX - 1;
        assert_eq!(
            validate(&overflow, &reader, 22, 5_000_000_000),
            Err("market_age_overflow")
        );
        // Adversarial: epoch bump / disconnect immediately fences the guarded order.
        let mut bumped = snapshot;
        bumped.epoch = 5;
        cells.write(slot, &bumped).expect("epoch bump");
        assert_eq!(
            validate(&good, &reader, 22, 304_000_000_000),
            Err("market_book_changed")
        );
        std::fs::remove_dir_all(dir).expect("temporary cells");
    }

    #[test]
    fn refresh_and_validate_advances_across_non_breaching_book_updates_and_fences_breach_or_epoch() {
        let dir = std::env::temp_dir().join(format!(
            "semarb-exercise-live-refresh-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("temporary cells");
        let path = dir.join("books.cells");
        let cells = Cells::create(&path, 23).expect("cells");
        cells.origin("polymarket-us", 4, false).expect("open origin");
        let slot = cells.slot("polymarket-us", b"polymarket-us market", b"PM-LIVE").expect("book");
        let snap1 = CellBook {
            book_sequence: 1, receipt: 100, epoch: 4, wall_ns: 10_000,
            monotonic_ns: 10_000_000_000, stream_id: 7, bid_scales: (2, 0), ask_scales: (2, 0),
            flags: tape::shm::cells::NO_SEQUENCE, bids: &[(50, 10)], asks: &[(55, 10)],
        };
        let seq1 = cells.write(slot, &snap1).expect("write 1");
        let listing = Agreement::of(Scoped::of(b"polymarket-us market", b"PM-LIVE"));
        let mut ex = Exercise {
            request: OrderRequest {
                client_order_id: "pm-live-1".into(),
                origin: "polymarket-us".into(),
                account: None,
                act: Act::Enter {
                    listing: listing.clone(),
                    intent: OrderIntent::BuyLong,
                    quantity: Q::one(),
                    limit: Q::from_u64_ratio(exact::num::Sign::Pos, 50, exact::num::PosMag::from_u64(100).unwrap()),
                    immediate: false,
                    post_only: true,
                },
                deadline_monotonic_ns: 100_000_000_000,
                decision: Some(DecisionRef { cut: 50, menu: [1; 32], chain: [2; 32], alternative: 1 }),
                guards: vec![QuoteGuard {
                    source: GuardSource::Book { origin: "polymarket-us".into(), listing: listing.clone() },
                    low: Some(Q::from_u64_ratio(exact::num::Sign::Pos, 48, exact::num::PosMag::from_u64(100).unwrap())),
                    high: None,
                }],
                contingent: None,
                semantic: None,
            },
            reads: vec![MarketRead {
                source: GuardSource::Book { origin: "polymarket-us".into(), listing },
                run: 23, slot, generation: 50, version: [1; 32], cell_sequence: seq1, cut: 101,
                epoch: Some(4), stream_id: Some(7), stream_label: None,
                stamp: Stamp { wall_ns: 10_000, monotonic_ns: 10_000_000_000 },
                valid_ns: None, max_age_ns: u64::MAX,
            }],
        };
        let mut sources = Sources::new(path.clone(), 23);
        let market = sources.bind(&ex).expect("bind");
        // Non-breaching book update arrives between reactor trigger and boundary commit (bid 50 -> 49 >= low 48).
        let snap2 = CellBook {
            receipt: 105, wall_ns: 12_000, monotonic_ns: 12_000_000_000,
            bids: &[(49, 25)], asks: &[(55, 8)], ..snap1
        };
        let seq2 = cells.write(slot, &snap2).expect("write 2");
        assert!(market.refresh_and_validate(&mut ex, None, 23, 13_000_000_000).is_ok());
        assert_eq!(ex.reads[0].cell_sequence, seq2);
        assert_eq!(ex.reads[0].cut, 106);
        assert_eq!(ex.reads[0].stamp.monotonic_ns, 12_000_000_000);
        // Another non-breaching depth update during WAL still passes `validate_live`.
        let snap3 = CellBook {
            receipt: 108, wall_ns: 13_500, monotonic_ns: 13_500_000_000,
            bids: &[(49, 12)], asks: &[(56, 5)], ..snap1
        };
        let _seq3 = cells.write(slot, &snap3).expect("write 3");
        assert!(market.validate_live(&ex, 23, 14_000_000_000).is_ok());
        // Adversarial 1: breaching bid (47 < low 48) fails closed immediately.
        let breach = CellBook {
            receipt: 110, wall_ns: 14_500, monotonic_ns: 14_500_000_000,
            bids: &[(47, 10)], asks: &[(55, 10)], ..snap1
        };
        cells.write(slot, &breach).expect("write breach");
        assert_eq!(market.validate_live(&ex, 23, 15_000_000_000), Err("book_guard_breached"));
        assert_eq!(market.refresh_and_validate(&mut ex, None, 23, 15_000_000_000), Err("book_guard_breached"));
        // Adversarial 2: epoch bump fails closed immediately even if price returns inside band.
        let bumped = CellBook {
            receipt: 112, epoch: 5, wall_ns: 15_500, monotonic_ns: 15_500_000_000,
            bids: &[(50, 10)], asks: &[(55, 10)], ..snap1
        };
        cells.write(slot, &bumped).expect("write epoch bump");
        assert_eq!(market.validate_live(&ex, 23, 16_000_000_000), Err("market_book_changed"));
        assert_eq!(market.refresh_and_validate(&mut ex, None, 23, 16_000_000_000), Err("market_book_changed"));
        std::fs::remove_dir_all(dir).expect("temporary cells");
    }
}
