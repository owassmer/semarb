//! The immutable grant commits the ordered market dependencies. Its exercise
//! supplies the exact publications observed when the trigger fired.
use std::sync::{Arc, Mutex};

use intake::guards::{book_breached, stream_breached};
use intake::liquidity::{scaled_i64_to_q, CellWitness};
use tape::shm::cells::{CellRead, CellsReader, SeriesValue, NO_SEQUENCE, NO_STREAM, NO_VALID_TIME};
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
        if read.cut == 0 || read.cell_sequence == 0 || !read.cell_sequence.is_multiple_of(2) {
            return Err("invalid_market_publication");
        }
        let valid_until = read.stamp.monotonic_ns.checked_add(read.max_age_ns)
            .ok_or("market_age_overflow")?;
        if now < read.stamp.monotonic_ns || now >= request.deadline_monotonic_ns
            || request.deadline_monotonic_ns > valid_until
        {
            return Err("market_read_expired_or_extended");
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

pub(super) fn target_matches(exercise: &Exercise, witness: Option<&CellWitness>) -> bool {
    if !matches!(exercise.request.act, Act::Enter { immediate: true, .. }) || exercise.reads.is_empty() {
        return true;
    }
    matches!((exercise.reads.last(), witness), (Some(read), Some(w))
        if read.slot == w.slot && Some(read.cut) == w.receipt_seq.checked_add(1)
            && read.epoch == Some(w.epoch))
}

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

/// Check both the declared source coordinates and the live cell. A changed
/// publication requires a new reaction even when it would still clear a guard.
pub(super) fn validate(
    exercise: &Exercise,
    reader: &Reader,
    run: u64,
    now: u64,
) -> Result<(), &'static str> {
    check(exercise, now)?;
    let mut cells = reader.try_lock().map_err(|_| "market_reader_busy")?;
    let mut book = CellRead::default();
    let mut tick = SeriesValue::default();
    for (index, read) in exercise.reads.iter().enumerate() {
        if read.run != run || cells.run() != run {
            return Err("foreign_market_run");
        }
        let guard = exercise.request.guards.get(index);
        match &read.source {
            GuardSource::Book { origin, listing } => {
                let id = listing.id();
                if cells.slot(origin, id.registry(), id.code()) != Some(read.slot)
                    || !cells.read(read.slot, &mut book)
                    || book.flags & !(NO_SEQUENCE | NO_STREAM) != 0
                    || read.epoch != Some(book.epoch)
                    || !same_read(read, book.seq, book.receipt, book.wall_ns, book.monotonic_ns,
                        (book.flags & NO_STREAM == 0).then_some(book.stream_id))
                {
                    return Err("market_book_changed");
                }
                check_book(guard, &book)?;
            }
            GuardSource::Stream { party, quantity } => {
                let label = read.stream_label.as_ref().ok_or("missing_series_label")?;
                if cells.series(
                    (party.id().registry(), party.id().code()),
                    (quantity.id().registry(), quantity.id().code()), label.as_bytes(),
                ) != Some(read.slot)
                    || !cells.read_series(read.slot, &mut tick)
                    || tick.flags & !(tape::shm::cells::BINARY | NO_STREAM | NO_VALID_TIME) != 0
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

#[cfg(test)]
mod tests {
    use super::*;
    use exact::name::{Agreement, Party, Quantity, Scoped};
    use exact::num::Q;
    use tape::shm::cells::{CellBook, Cells};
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
        let reader = Arc::new(Mutex::new(CellsReader::open(&path).expect("reader")));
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
        };
        let good = Exercise { request, reads: vec![upstream, target] };
        let mut bytes = Vec::new();
        good.encode(&mut bytes);
        assert!(decode(&bytes).is_some_and(|decoded| decoded == good));
        bytes.pop();
        assert!(decode(&bytes).is_none());
        assert_eq!(validate(&good, &reader, 13, 99), Ok(()));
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
        assert_eq!(validate(&good, &reader, 13, 83), Err("market_book_changed"));
        cells.write_series(slot, &tick);
        assert_eq!(validate(&good, &reader, 13, 83), Err("market_series_changed"));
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
        let reader = Arc::new(Mutex::new(CellsReader::open(&path).expect("reader")));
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
}
