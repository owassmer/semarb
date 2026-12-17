//! Exact depth as a book publication left it. A top is enough for some
//! predicates. A size-adjusted reward, queue position or sweep can depend on
//! any number of levels behind it, including on an intermediate revision.
//!
//! The change feed owns a circular array of pages after its fixed entries.
//! Each entry addresses its own extent by an absolute page number. Each page
//! has a single writer and a separate generation word. No reader pins a
//! page on the producer's path. Readers reject replacement during a copy.
use super::{
    invalid, to_u64, Change, ChangesReader, ChangesWriter, Level, Made, Taken, Top, ENTRY, HEADER,
};
use crate::shm::{
    cells::{CellBook, CellRead, NOT_INTEGER, NO_BOOK},
    Map,
};
use std::{
    io,
    sync::atomic::{fence, Ordering},
};

// classified(wire_fact): two independent acquisition and completed-page frontiers.
const RESERVE: usize = 64;
// classified(wire_fact): completed pages up to this absolute address are reusable.
const COMPLETE: usize = 128;
// classified(wire_fact): 256 byte pages with a generation word and 31 data words.
const WORDS: usize = 32;
const DATA: usize = WORDS - 1;
const PAGE: usize = WORDS * size_of::<u64>();

pub(super) fn default_pages(entries: usize) -> usize {
    // The cold decoder sizes its entry ring for a particular drain. Even
    // one entry can name a full ladder from a maximum-sized envelope.
    entries.max(crate::record::MAX_ENVELOPE_BYTES / PAGE)
}

pub(super) fn length(entries: usize, image_pages: usize) -> Option<usize> {
    let end = HEADER.checked_add(entries.checked_mul(ENTRY)?)?;
    end.checked_add(image_pages.checked_mul(PAGE)?)
}
// classified(wire_fact): slot, sequence, exchange sequence, receipt, epoch, clocks, stream, scales and side lengths.
const METADATA: usize = 11;
// classified(wire_fact): slot, cell sequence, shape, byte length and SHA-256.
const VALUE_HEAD: usize = 8;

fn value_digest(change: &Change, value: &[u8]) -> [u8; 32] {
    let mut digest = crate::sha256::Sha256::new();
    digest.update(b"semarb:market:exact-value:v1");
    change.commit_payload(&mut digest);
    digest.update(value);
    digest.finalize()
}

/// Absolute address within this writer's run. Readers of the hot predicate
/// feed need only the fixed entry and never have to touch these pages.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Image {
    pub(super) page: u64,
    pub(super) words: u64,
}

#[derive(Default)]
pub struct Images {
    // Entry number in this publication, first word, exclusive end.
    spans: Vec<(usize, usize, usize)>,
    pub(super) words: Vec<u64>,
    pub(super) locations: Vec<(usize, Image)>,
}

impl Top {
    /// Derive the touch and its depth witness from one selected book.
    pub fn of(book: &CellBook<'_>) -> Self {
        let level = |side: &[(i64, i64)], (price_scale, quantity_scale)| {
            side.first().map(|&(price, quantity)| Level {
                price,
                quantity,
                price_scale,
                quantity_scale,
            })
        };
        Self {
            epoch: book.epoch,
            held: book.flags & (NO_BOOK | NOT_INTEGER) == 0,
            bid: level(book.bids, book.bid_scales),
            ask: level(book.asks, book.ask_scales),
        }
    }
}

impl ChangesWriter {
    /// Publish one selected ladder. Multi-book writers reuse an Images buffer.
    pub fn publish_book(
        &self,
        made: Made,
        slot: u32,
        cell_seq: u64,
        book: &CellBook<'_>,
    ) -> io::Result<()> {
        let mut images = Images::default();
        images.push(0, slot, cell_seq, book);
        self.publish_images(
            made,
            &[Change::Book {
                slot,
                cell_seq,
                top: Top::of(book),
            }],
            &mut images,
        )
    }
}

impl Images {
    /// Size the replay mapping from actual publications, independently
    /// of whether they were taken from the file or the shared mapping.
    pub fn pages_for(book: &CellRead) -> u64 {
        to_u64((METADATA + 2 * (book.bids.len() + book.asks.len())).div_ceil(DATA))
    }

    pub fn clear(&mut self) {
        self.spans.clear();
        self.words.clear();
    }

    /// Record the selected socket, which can differ from the socket that
    /// withdrew its book. Keep the source receipt and both of its clocks.
    pub fn push(&mut self, at: usize, slot: u32, seq: u64, book: &CellBook<'_>) {
        let start = self.words.len();
        let (bp, bq) = book.bid_scales;
        let (ap, aq) = book.ask_scales;
        self.words.extend([
            u64::from(slot),
            seq,
            book.book_sequence,
            book.receipt,
            book.epoch,
            book.wall_ns,
            book.monotonic_ns,
            book.stream_id,
            u64::from_le_bytes([bp, bq, ap, aq, book.flags, 0, 0, 0]),
            to_u64(book.bids.len()),
            to_u64(book.asks.len()),
        ]);
        for &(price, qty) in book.bids.iter().chain(book.asks) {
            self.words
                .extend([price.cast_unsigned(), qty.cast_unsigned()]);
        }
        self.spans.push((at, start, self.words.len()));
    }

    pub fn value_pages(value: &[u8]) -> u64 {
        to_u64((VALUE_HEAD + value.len().div_ceil(size_of::<u64>())).div_ceil(DATA))
    }

    /// The tape layer only transports canonical bytes. The intake layer
    /// encodes and validates the exact trade pair or published quantity.
    pub fn push_value(&mut self, at: usize, change: &Change, value: &[u8]) {
        let start = self.words.len();
        let words = super::words_of(change);
        let shape = super::shape_word(0, words.head);
        self.words.extend([
            u64::from(words.slot),
            words.cell_seq,
            shape,
            to_u64(value.len()),
        ]);
        let digest = value_digest(change, value);
        for &chunk in digest.as_chunks::<8>().0 {
            self.words.push(u64::from_le_bytes(chunk));
        }
        for chunk in value.chunks(size_of::<u64>()) {
            let mut bytes = [0; size_of::<u64>()];
            bytes[..chunk.len()].copy_from_slice(chunk);
            self.words.push(u64::from_le_bytes(bytes));
        }
        self.spans.push((at, start, self.words.len()));
    }

    pub(super) fn check(&self, changes: &[Change]) -> io::Result<()> {
        let mut spans = self.spans.iter();
        for (at, change) in changes.iter().enumerate() {
            if !matches!(change, Change::Book { .. }) && !change.has_value() {
                continue;
            }
            let Some(&(entry, start, end)) = spans.next() else {
                return Err(invalid("missing image for published change"));
            };
            let words = super::words_of(change);
            if entry != at
                || self.words[start] != u64::from(words.slot)
                || self.words[start + 1] != words.cell_seq
            {
                return Err(invalid("image differs from its publication"));
            }
            if let Change::Book { top, .. } = change {
                if end - start < METADATA || self.words[start + 4] != top.epoch {
                    return Err(invalid("depth differs from its publication"));
                }
            } else if end - start <= VALUE_HEAD
                || self.words[start + 2] != super::shape_word(0, words.head)
            {
                return Err(invalid("value differs from its publication"));
            }
        }
        if spans.next().is_some() {
            return Err(invalid("excess market image"));
        }
        Ok(())
    }

    pub(super) fn stage<'a>(
        &mut self,
        writer: &'a ChangesWriter,
    ) -> io::Result<Option<Pending<'a>>> {
        let out = &mut self.locations;
        out.clear();
        if self.spans.is_empty() {
            return Ok(None);
        }
        let arena = Arena::new(&writer.map.0, writer.mask, writer.image_mask);
        let count = self
            .spans
            .iter()
            .map(|(_, start, end)| to_u64((end - start).div_ceil(DATA)))
            .sum();
        let first = arena.reserve(count)?;
        let mut page = first;
        for &(at, begin, end) in &self.spans {
            out.push((
                at,
                Image {
                    page,
                    words: to_u64(end - begin),
                },
            ));
            for chunk in self.words[begin..end].chunks(DATA) {
                let offset = arena.page(page);
                for (i, word) in chunk.iter().enumerate() {
                    arena
                        .map
                        .atomic_u64(offset + (i + 1) * size_of::<u64>())
                        .store(*word, Ordering::Relaxed);
                }
                page += 1;
            }
        }
        Ok(Some(Pending {
            arena,
            first,
            end: page,
        }))
    }
}

/// Cover all of a publication's pages with one completed extent. The
/// release follows the release of the fixed entry, even if another socket
/// finished a later extent first.
pub(super) struct Pending<'a> {
    arena: Arena<'a>,
    first: u64,
    end: u64,
}

impl Drop for Pending<'_> {
    fn drop(&mut self) {
        self.arena
            .map
            .atomic_u64(self.arena.page(self.first))
            .store(self.end, Ordering::Release);
        self.arena.advance();
    }
}

struct Arena<'a> {
    map: &'a Map,
    base: usize,
    mask: u64,
}

impl<'a> Arena<'a> {
    fn new(map: &'a Map, mask: u64, image_mask: u64) -> Self {
        let entries = usize::try_from(mask + 1).expect("a mapped feed fits memory");
        Self {
            map,
            base: HEADER + entries * ENTRY,
            mask: image_mask,
        }
    }

    fn page(&self, at: u64) -> usize {
        self.base + usize::try_from(at & self.mask).expect("page within mapping") * PAGE
    }

    // Only an earlier, still-writing producer can delay reuse. Readers do
    // not participate. A writer completes each generation exactly once.
    fn advance(&self) -> u64 {
        let through = self.map.atomic_u64(COMPLETE);
        loop {
            let p = through.load(Ordering::Acquire);
            let end = self.map.atomic_u64(self.page(p)).load(Ordering::Acquire);
            // Any former occupant of this page ended no later than p.
            if end <= p {
                return p;
            }
            let _ = through.compare_exchange(p, end, Ordering::AcqRel, Ordering::Acquire);
        }
    }

    fn reserve(&self, count: u64) -> io::Result<u64> {
        let capacity = self.mask + 1;
        if count > capacity {
            return Err(invalid("one publication exceeds the depth arena"));
        }
        let reserved = self.map.atomic_u64(RESERVE);
        loop {
            let first = reserved.load(Ordering::Acquire);
            let end = first
                .checked_add(count)
                .ok_or_else(|| invalid("market depth page space exhausted"))?;
            // Never advertise an overwrite while its old writer is still
            // preparing the referencing entry.
            if let Some(need) = end.checked_sub(capacity) {
                if self.map.atomic_u64(COMPLETE).load(Ordering::Acquire) < need
                    && self.advance() < need
                {
                    if self.map.atomic_u64(super::H_MAGIC).load(Ordering::Acquire) != super::MAGIC {
                        return Err(invalid("retired market depth arena"));
                    }
                    std::thread::yield_now();
                    continue;
                }
            }
            if reserved
                .compare_exchange_weak(first, end, Ordering::SeqCst, Ordering::Acquire)
                .is_ok()
            {
                fence(Ordering::SeqCst);
                return Ok(first);
            }
        }
    }

    fn retained(&self, image: Image) -> bool {
        let reserved = self.map.atomic_u64(RESERVE).load(Ordering::SeqCst);
        image
            .page
            .checked_add(image.words.div_ceil(to_u64(DATA)))
            .is_some_and(|end| end <= reserved)
            && reserved - image.page <= self.mask + 1
    }
}

impl ChangesReader {
    /// Copy the exact ladder described by this change. A lost image is
    /// never substituted with a newer cell, even at the same price.
    pub fn book_image(&self, taken: &Taken, out: &mut CellRead) -> io::Result<()> {
        self.copy_image(taken, |words, word| {
            Self::unpack_depth(taken, words, word, out)
        })
    }

    pub fn value_image(&self, taken: &Taken, out: &mut Vec<u8>) -> io::Result<()> {
        self.copy_image(taken, |words, word| {
            Self::unpack_value(taken, words, word, out)
        })
    }

    fn copy_image(
        &self,
        taken: &Taken,
        copy: impl FnOnce(usize, &dyn Fn(usize) -> u64) -> io::Result<()>,
    ) -> io::Result<()> {
        let image = taken
            .image
            .ok_or_else(|| invalid("publication without its image"))?;
        let arena = Arena::new(&self.map, self.mask, self.image_mask);
        let words = usize::try_from(image.words).map_err(|_| invalid("depth image length"))?;
        if words == 0 || to_u64(words.div_ceil(DATA)) > arena.mask + 1 {
            return Err(invalid("invalid market depth length"));
        }
        if !arena.retained(image) {
            return Err(super::history::overwritten(
                "market depth no longer retained",
            ));
        }
        let word = |index: usize| {
            let base = arena.page(image.page + to_u64(index / DATA));
            self.map
                .atomic_u64(base + (index % DATA + 1) * size_of::<u64>())
                .load(Ordering::Relaxed)
        };
        let result = copy(words, &word);
        fence(Ordering::SeqCst);
        if !arena.retained(image) {
            return Err(super::history::overwritten(
                "market depth overwritten during copy",
            ));
        }
        result
    }

    pub(super) fn unpack_value(
        taken: &Taken,
        words: usize,
        word: impl Fn(usize) -> u64,
        out: &mut Vec<u8>,
    ) -> io::Result<()> {
        let expected = super::words_of(&taken.change);
        if !taken.change.has_value()
            || words <= VALUE_HEAD
            || word(0) != u64::from(expected.slot)
            || word(1) != expected.cell_seq
            || word(2) != super::shape_word(0, expected.head)
        {
            return Err(invalid("exact value differs from its change"));
        }
        let n = usize::try_from(word(3)).map_err(|_| invalid("value length overflow"))?;
        if n.div_ceil(size_of::<u64>()) != words - VALUE_HEAD {
            return Err(invalid("incorrect value length"));
        }
        out.clear();
        for i in VALUE_HEAD..words {
            out.extend_from_slice(&word(i).to_le_bytes());
        }
        if out[n..].iter().any(|&byte| byte != 0) {
            return Err(invalid("noncanonical value padding"));
        }
        out.truncate(n);
        let digest = value_digest(&taken.change, out);
        for (i, &chunk) in digest.as_chunks::<8>().0.iter().enumerate() {
            if word(4 + i).to_le_bytes() != chunk {
                return Err(invalid("market value digest mismatch"));
            }
        }
        Ok(())
    }

    pub(super) fn unpack_depth(
        taken: &Taken,
        words: usize,
        word: impl Fn(usize) -> u64,
        out: &mut CellRead,
    ) -> io::Result<()> {
        if words < METADATA {
            return Err(invalid("short depth record"));
        }
        let Change::Book {
            slot,
            cell_seq,
            top,
        } = taken.change
        else {
            return Err(invalid("image of a non-book change"));
        };
        let bids = usize::try_from(word(9)).map_err(|_| invalid("bid count"))?;
        let asks = usize::try_from(word(10)).map_err(|_| invalid("ask count"))?;
        if word(0) != u64::from(slot)
            || word(1) != cell_seq
            || word(4) != top.epoch
            || bids.checked_add(asks).and_then(|n| n.checked_mul(2)) != Some(words - METADATA)
        {
            return Err(invalid("book image differs from its change"));
        }
        out.seq = cell_seq;
        out.book_sequence = word(2);
        out.receipt = word(3);
        out.epoch = top.epoch;
        out.wall_ns = word(5);
        out.monotonic_ns = word(6);
        out.stream_id = word(7);
        let scales = word(8).to_le_bytes();
        out.bid_scales = (scales[0], scales[1]);
        out.ask_scales = (scales[2], scales[3]);
        out.flags = scales[4];
        let level = |i: usize| {
            (
                word(METADATA + 2 * i).cast_signed(),
                word(METADATA + 2 * i + 1).cast_signed(),
            )
        };
        out.bids.clear();
        out.bids.extend((0..bids).map(level));
        out.asks.clear();
        out.asks.extend((bids..bids + asks).map(level));
        if Top::of(&out.as_book()) != top {
            return Err(invalid("market depth and top of book disagree"));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn younger_extent_finishes_first_and_wrap_cannot_reuse_the_older_one() {
        let feed = std::env::temp_dir().join(format!("semarb-depth-wrap-{}", std::process::id()));
        let writer = ChangesWriter::create(&feed, 4, 81).unwrap();
        let map = &writer.map.0;
        // A small arena backed by the same mapping and page protocol.
        let arena = || Arena {
            mask: 3,
            ..Arena::new(map, writer.mask, writer.image_mask)
        };
        let a = arena();
        assert_eq!(a.reserve(3).unwrap(), 0);
        let first = Pending {
            arena: arena(),
            first: 0,
            end: 3,
        };
        assert_eq!(a.reserve(1).unwrap(), 3);
        let later = Pending {
            arena: arena(),
            first: 3,
            end: 4,
        };
        drop(later);
        assert_eq!(a.advance(), 0);
        let old = Image {
            page: 0,
            words: to_u64(DATA * 3),
        };
        assert!(a.retained(old));
        assert!(!a.retained(Image {
            page: 3,
            words: to_u64(DATA + 1)
        }));
        drop(first);
        assert_eq!(a.advance(), 4);
        assert_eq!(a.reserve(2).unwrap(), 4);
        assert!(!a.retained(old));
        assert!(a.retained(Image { page: 3, words: 1 }));
        assert_eq!(
            a.advance(),
            4,
            "previous generation is no seal for its successor"
        );
        drop(Pending {
            arena: arena(),
            first: 4,
            end: 6,
        });
        assert_eq!(a.advance(), 6);
        assert!(a.reserve(5).is_err());
        assert_eq!(a.reserve(4).unwrap(), 6);
        drop(Pending {
            arena: arena(),
            first: 6,
            end: 10,
        });
        assert_eq!(a.advance(), 10);
        std::fs::remove_file(feed).unwrap();
    }

    #[test]
    fn expanded_image_arena_retains_multi_page_books_and_rejects_corrupt_header_pages() {
        let feed = std::env::temp_dir().join(format!("semarb-depth-expanded-{}", std::process::id()));
        // 8 entries with 4x expanded depth-image arena (256 pages vs default 64 pages).
        let default_pages = default_pages(8);
        let expanded_pages = default_pages * 4;
        // Adversarial: non-power-of-two or undersized image_pages rejected.
        assert!(ChangesWriter::create_with_image_pages(&feed, 8, default_pages / 2, 1).is_err());
        assert!(ChangesWriter::create_with_image_pages(&feed, 8, expanded_pages + 1, 1).is_err());

        let writer = ChangesWriter::create_with_image_pages(&feed, 8, expanded_pages, 91).unwrap();
        let mut reader = ChangesReader::open_oldest(&feed).unwrap();
        // Publish 8 multi-page books totaling > default_pages pages so default 1:1 sizing would
        // have overwritten the earliest book images before the entry ring wrapped.
        let levels_per_side = (default_pages / 8) * DATA / 2 + 40;
        let bids: Vec<(i64, i64)> = (0..levels_per_side)
            .map(|i| {
                let n = i64::try_from(i).expect("level index fits i64");
                (100_000 - n, 10 + n)
            })
            .collect();
        let asks: Vec<(i64, i64)> = (0..levels_per_side)
            .map(|i| {
                let n = i64::try_from(i).expect("level index fits i64");
                (100_001 + n, 20 + n)
            })
            .collect();
        for idx in 0..8u64 {
            let book = CellBook {
                book_sequence: idx + 1,
                receipt: idx + 1,
                epoch: 1,
                wall_ns: 1000 + idx,
                monotonic_ns: 2000 + idx,
                stream_id: 7,
                bid_scales: (2, 0),
                ask_scales: (2, 0),
                flags: 0,
                bids: &bids,
                asks: &asks,
            };
            let made = Made {
                receipt: idx + 1,
                stream_id: 7,
                wall_ns: 1000 + idx,
                monotonic_ns: 2000 + idx,
            };
            let slot = u32::try_from(idx).expect("slot fits u32");
            writer.publish_book(made, slot, idx + 1, &book).unwrap();
        }
        let mut read = CellRead::default();
        let mut taken = Vec::new();
        for idx in 0..8u64 {
            assert!(reader.next(&mut taken).unwrap(), "expected retained entry {idx}");
            assert_eq!(taken.len(), 1);
            reader.book_image(&taken[0], &mut read).expect("expanded image arena retains all 8 multi-page books");
            assert_eq!(read.receipt, idx + 1);
            assert_eq!(read.bids.len(), levels_per_side);
            assert_eq!(read.asks.len(), levels_per_side);
        }

        // Adversarial: corrupting H_IMAGE_PAGES in the header causes ChangesReader::open to fail closed.
        writer.map.0.atomic_u64(super::super::H_IMAGE_PAGES).store(to_u64(default_pages), Ordering::Release);
        assert!(ChangesReader::open(&feed).is_err());
        writer.map.0.atomic_u64(super::super::H_IMAGE_PAGES).store(to_u64(expanded_pages + 1), Ordering::Release);
        assert!(ChangesReader::open(&feed).is_err());
        drop(reader);
        drop(writer);
        std::fs::remove_file(feed).unwrap();
    }
}
