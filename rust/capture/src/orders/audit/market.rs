//! Reproduce exercise prices from their source receipts, without a live
//! catalog or cells file. Walk each increasing prefix once, in cut order.
#[cfg(test)]
mod tests;

use std::path::Path;

use exact::num::Q;
use intake::Fold;
use tape::blob::BlobStore;
use tape::record::Record;
use tape::shm::cells::{CellRead, NO_SEQUENCE};
use tape::store::TapeReader;
use view::{Exercise, GuardSource, MarketRead, QuoteGuard};

#[derive(Default)]
pub(super) struct Replay(Option<Box<Cursor>>);

struct Cursor {
    reader: TapeReader,
    fold: Fold,
    endings: intake::lane::ListingEnds,
    run: Option<u64>,
    stream: Option<u64>,
}

impl Replay {
    fn advance(
        &mut self,
        dir: &Path,
        archive: Option<&Path>,
        blobs: &BlobStore,
        cut: u64,
    ) -> Result<&Cursor, String> {
        if self.0.as_ref().is_none_or(|c| c.reader.next_seq().0 > cut) {
            let reader = match archive {
                Some(path) => TapeReader::open_with_archive(dir, path),
                None => TapeReader::open(dir),
            }.map_err(|err| format!("open market replay at {cut}: {err}"))?;
            self.0 = Some(Box::new(Cursor {
                endings: intake::lane::ListingEnds::default(),
                reader, fold: Fold::with_blob_store(blobs.clone()).for_plane(codec::Plane::Market), run: None, stream: None,
            }));
        }
        let cursor = self.0.as_mut().ok_or("missing market replay")?;
        while cursor.reader.next_seq().0 < cut {
            let at = cursor.reader.next_seq();
            let env = cursor.reader.read_next()
                .map_err(|err| format!("market replay at {at:?}: {err}"))?
                .ok_or_else(|| format!("tape ends at {at:?} before market cut {cut}"))?;
            if let Record::Began { run_id, .. } = &env.record {
                cursor.run = Some(*run_id);
            }
            cursor.stream = if let Record::Frame { stream_id, .. } = &env.record {
                Some(*stream_id)
            } else {
                None
            };
            cursor.fold.take(&env);
            // Finality may be stated only on the catalog plane. Apply it
            // at this receipt, across runs, even for an as-yet unseen book.
            for (registry, code) in cursor.endings.take(&env) {
                let listing = exact::name::Agreement::of(exact::name::Scoped::of(&registry, &code));
                cursor.fold.folded_mut().market.retire_ended_listing(&listing);
            }
        }
        Ok(cursor)
    }

    /// Return the immediate order's book for the independent depth check.
    /// A passive order has only guards.
    pub(super) fn verify(
        &mut self,
        dir: &Path,
        archive: Option<&Path>,
        blobs: &BlobStore,
        exercise: &Exercise,
    ) -> Result<Option<CellRead>, String> {
        let mut reads: Vec<_> = exercise.reads.iter().enumerate().collect();
        reads.sort_by_key(|(_, read)| read.cut);
        let mut target = None;
        for (index, read) in reads {
            let cursor = self.advance(dir, archive, blobs, read.cut)?;
            let guard = exercise.request.guards.get(index);
            if let Some(book) = cursor.check(read, guard)? {
                target = Some(book);
            }
        }
        Ok(target)
    }

    pub(super) fn book(
        &mut self,
        dir: &Path,
        archive: Option<&Path>,
        blobs: &BlobStore,
        origin: &str,
        listing: &exact::name::Agreement,
        receipt: u64,
    ) -> Result<Option<CellRead>, String> {
        let cut = receipt.checked_add(1).ok_or("invalid cell receipt")?;
        let cursor = self.advance(dir, archive, blobs, cut)?;
        Ok(cursor.fold.market().book(origin, listing).map(intake::liquidity::socket_book_to_cell_read))
    }
}

impl Cursor {
    fn check(&self, read: &MarketRead, guard: Option<&QuoteGuard>) -> Result<Option<CellRead>, &'static str> {
        if self.run != Some(read.run) {
            return Err("market_run_disagrees_with_tape");
        }
        let market = self.fold.market();
        match &read.source {
            GuardSource::Book { origin, listing } => {
                let cell = market.cell_of(origin, listing).ok_or("missing_book_on_tape")?;
                let book = cell.book.iter().chain(cell.alternates()).find(|book| {
                    Some(book.stream_id) == read.stream_id && book.cut.checked_add(1) == Some(read.cut)
                }).ok_or("book_source_disagrees_with_tape")?;
                if book.updated_at != read.stamp || Some(book.epoch) != read.epoch {
                    return Err("book_time_or_epoch_disagrees_with_tape");
                }
                let cell = intake::liquidity::socket_book_to_cell_read(book);
                if cell.flags & !NO_SEQUENCE != 0 {
                    return Err("invalid_book_on_tape");
                }
                super::super::exercise::check_book(guard, &cell)?;
                Ok(guard.is_none().then_some(cell))
            }
            GuardSource::Stream { party, quantity } => {
                let label = read.stream_label.clone().ok_or("missing_series_label")?;
                let key = (view::scoped_key(party.id()), view::scoped_key(quantity.id()), label);
                let tick = market.stream_ticks().get(&key).ok_or("missing_series_on_tape")?;
                if tick.cut.checked_add(1) != Some(read.cut) || tick.stamp != read.stamp
                    || read.stream_id.is_some() && read.stream_id != self.stream
                    || tick.valid_at.as_ref().map(|at| at.ticks_ns().to_q()) != read.valid_ns.map(Q::from_u64)
                {
                    return Err("series_source_disagrees_with_tape");
                }
                if intake::guards::stream_breached(guard.ok_or("missing_series_guard")?, &tick.value) {
                    return Err("series_guard_breached_on_tape");
                }
                Ok(None)
            }
        }
    }
}
