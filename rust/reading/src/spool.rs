//! Bounded-memory disk-spooled projector for listings, parent agreements, and determinations.
//!
//! Holding every historical listing and agreement event from a multi-hundred-segment tape
//! simultaneously in one `View` exceeds workstation/build-host RAM (64+ GiB on 835 ledgers).
//! `SpoolIndex` spills only public listing, agreement-term, determination, and settlement
//! events to one scratch file during a single streaming pass, then reconstructs exact
//! per-partition `View`s on top of the shared base `View` (venue terms + retained sources)
//! with full transitive parent-agreement closure — guaranteed invariant to partition batch
//! size.
//!
//! Shared as one canonical mechanism by both `desk/examples/settlement_census` and the
//! universal corpus generator's determination-vs-program channel.

use std::collections::{HashMap, HashSet};
use std::fs::{File, OpenOptions};
use std::io::{BufReader, BufWriter, Read, Seek, SeekFrom, Write};
use std::path::Path;

use exact::schema::ParamValue;
use view::encoding::{decode_all, Encoded};
use view::{scoped_key, Event, Key, Stamp, View};

/// Event-filter predicate selecting the low-cardinality base events retained directly in
/// `Fold::take_projected` while high-cardinality listings/agreements/determinations spool.
pub fn is_base_public_event(event: &Event) -> bool {
    matches!(
        event,
        Event::VenueTermDeclared(_) | Event::SourceServed { .. } | Event::SourceUnavailable { .. }
    )
}

#[derive(Default)]
struct SpoolMeta {
    offsets: HashMap<Key, Vec<u64>>,
    listings: Vec<Key>,
    bytes: u64,
    finalized: bool,
}

/// Bounded-memory disk-spooled index of public listing, agreement, and determination events.
pub struct SpoolIndex {
    file: File,
    meta: SpoolMeta,
}

/// Streaming writer borrowing a [`SpoolIndex`] during the single tape pass.
pub struct SpoolWriter<'a> {
    meta: &'a mut SpoolMeta,
    out: BufWriter<&'a mut File>,
    buf: Vec<u8>,
}

impl SpoolIndex {
    /// Create a new unlinked temporary scratch file at `scratch_path`.
    /// Unlinking immediately ensures zero leftover disk files even on abrupt termination.
    pub fn create(scratch_path: &Path) -> Result<Self, String> {
        let file = OpenOptions::new()
            .create_new(true)
            .read(true)
            .write(true)
            .open(scratch_path)
            .map_err(|e| format!("{}: {e}", scratch_path.display()))?;
        std::fs::remove_file(scratch_path)
            .map_err(|e| format!("{}: {e}", scratch_path.display()))?;
        Ok(Self {
            file,
            meta: SpoolMeta::default(),
        })
    }

    /// Begin streaming events into the spool file. Call [`SpoolWriter::finish`] before loading.
    pub fn writer(&mut self) -> Result<SpoolWriter<'_>, String> {
        if self.meta.finalized {
            return Err("spool index already finalized".into());
        }
        Ok(SpoolWriter {
            meta: &mut self.meta,
            out: BufWriter::new(&mut self.file),
            buf: Vec::new(),
        })
    }

    /// Sorted, deduplicated list of every declared listing key seen during the pass.
    pub fn listings(&self) -> Result<&[Key], String> {
        if !self.meta.finalized {
            return Err("spool index not finalized".into());
        }
        Ok(&self.meta.listings)
    }

    /// Total bytes written to the scratch spool.
    pub fn spooled_bytes(&self) -> u64 {
        self.meta.bytes
    }

    /// Reconstruct an exact `View` for `keys` (plus every transitively referenced parent
    /// agreement) layered onto `base` (which carries all venue terms, sources, and the final cut).
    pub fn load_partition(&mut self, base: &View, keys: &[Key]) -> Result<View, String> {
        if !self.meta.finalized {
            return Err("spool index not finalized".into());
        }
        let mut result = view::Folded { view: base.clone(), market: view::Market::default() };
        let mut seen = HashSet::new();
        let mut queue = keys.to_vec();
        let mut buf = Vec::new();
        // classified(measured_machine): 1 MiB sequential spool read buffer
        let mut reader = BufReader::with_capacity(1 << 20, &mut self.file);
        let mut cursor: Option<u64> = None;
        while !queue.is_empty() {
            let mut offsets = Vec::new();
            for key in std::mem::take(&mut queue) {
                if seen.insert(key.clone()) {
                    if let Some(entries) = self.meta.offsets.get(&key) {
                        offsets.extend_from_slice(entries);
                    }
                }
            }
            // Preserve exact tape order across all events loaded in this wave.
            offsets.sort_unstable();
            for pos in offsets {
                match cursor {
                    Some(cur) if cur == pos => {}
                    Some(cur) if pos > cur => {
                        match i64::try_from(pos - cur) {
                            Ok(delta) => reader.seek_relative(delta).map_err(|e| e.to_string())?,
                            Err(_) => {
                                reader
                                    .seek(SeekFrom::Start(pos))
                                    .map_err(|e| e.to_string())?;
                            }
                        }
                    }
                    Some(_) | None => {
                        reader
                            .seek(SeekFrom::Start(pos))
                            .map_err(|e| e.to_string())?;
                    }
                }
                let mut prefix = [0u8; 8];
                reader.read_exact(&mut prefix).map_err(|e| e.to_string())?;
                let n = u64::from_le_bytes(prefix);
                let remaining = self
                    .meta
                    .bytes
                    .checked_sub(pos)
                    .and_then(|x| x.checked_sub(8))
                    .ok_or("spool offset past EOF")?;
                if n > remaining {
                    return Err("spool length past EOF".into());
                }
                let len = usize::try_from(n).map_err(|_| "unaddressable spool record")?;
                buf.resize(len, 0);
                reader.read_exact(&mut buf).map_err(|e| e.to_string())?;
                cursor = pos.checked_add(8).and_then(|x| x.checked_add(n));
                let (cut, stamp, ev): (u64, Stamp, Event) =
                    decode_all(&buf).map_err(|e| e.reading.to_string())?;
                if cut >= base.cut_u64() {
                    return Err("noncausal spill record".into());
                }
                if let Event::ListingDeclared { params, .. }
                | Event::AgreementTerms { params, .. } = &ev
                {
                    for p in params {
                        if let ParamValue::Agreement { agreement } = &p.value {
                            let k = scoped_key(agreement.id());
                            if !seen.contains(&k) {
                                queue.push(k);
                            }
                        }
                    }
                }
                result.apply(cut, stamp, &ev);
            }
        }
        Ok(result.view)
    }
}

impl SpoolWriter<'_> {
    /// Record one projected event into the spool ONLY when the caller's canonical
    /// declared-reader visibility classifier (backed by `rows/sources`) classified the
    /// source frame as public (`public_frame == true`). Never infer visibility from socket
    /// credentials or `Frame.account.is_empty()` — authenticated sessions record public
    /// catalogs under an account while private frames can also arrive with empty `account`
    /// or emit `Event::Determination`.
    pub fn record(
        &mut self,
        cut: u64,
        stamp: Stamp,
        public_frame: bool,
        event: Event,
    ) -> Result<(), String> {
        if !public_frame {
            return Ok(());
        }
        let key = match &event {
            Event::ListingDeclared { listing, .. }
            | Event::Determination { listing, .. }
            | Event::SettlementFinalized { listing } => scoped_key(listing.id()),
            Event::AgreementTerms { agreement, .. } => scoped_key(agreement.id()),
            Event::VenueTermDeclared(_)
            | Event::SourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::AccountTerms { .. }
            | Event::AccountLifecycle { .. }
            | Event::BookSnapshot { .. }
            | Event::BookUpdates { .. }
            | Event::TradePrint { .. }
            | Event::RfqSignal { .. }
            | Event::StreamTick { .. }
            | Event::OfficialRelease { .. }
            | Event::LifecycleSignal { .. }
            | Event::ClockReading { .. }
            | Event::BalanceAttested { .. }
            | Event::PositionAttested { .. }
            | Event::CashPosting { .. }
            | Event::AccountEvidence { .. }
            | Event::PositionEvidence { .. }
            | Event::Fill { .. }
            | Event::OrderState { .. }
            | Event::AccountSourceServed { .. }
            | Event::Maintenance { .. }
            | Event::WordStated { .. }
            | Event::OrderSubmitted { .. }
            | Event::OrderDispatched { .. }
            | Event::ForecastIssued { .. } => return Ok(()),
        };
        if matches!(event, Event::ListingDeclared { .. }) {
            self.meta.listings.push(key.clone());
        }
        self.buf.clear();
        (cut, stamp, event).encode(&mut self.buf);
        let len = u64::try_from(self.buf.len()).map_err(|_| "spool record too large")?;
        self.out
            .write_all(&len.to_le_bytes())
            .and_then(|_| self.out.write_all(&self.buf))
            .map_err(|e| e.to_string())?;
        self.meta
            .offsets
            .entry(key)
            .or_default()
            .push(self.meta.bytes);
        self.meta.bytes = self
            .meta
            .bytes
            .checked_add(8)
            .and_then(|x| x.checked_add(len))
            .ok_or("spool overflow")?;
        Ok(())
    }

    /// Flush all buffered records and deduplicate the listing inventory, ordering listings
    /// by their first byte offset in the scratch spool so chunked partition reads execute in
    /// one sequential forward pass instead of random seeks across multi-GB spools.
    pub fn finish(mut self) -> Result<(), String> {
        self.out.flush().map_err(|e| e.to_string())?;
        self.meta.listings.sort_unstable();
        self.meta.listings.dedup();
        let offsets = &self.meta.offsets;
        self.meta.listings.sort_unstable_by(|a, b| {
            let oa = offsets.get(a).and_then(|v| v.first().copied());
            let ob = offsets.get(b).and_then(|v| v.first().copied());
            oa.cmp(&ob).then_with(|| a.cmp(b))
        });
        self.meta.finalized = true;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::Compiler;
    use exact::name::{Agreement, Scoped};
    use std::time::{SystemTime, UNIX_EPOCH};

    fn scratch_path(label: &str) -> std::path::PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock")
            .as_nanos();
        std::env::temp_dir().join(format!(
            "semarb-spool-{label}-{}-{nanos}.bin",
            std::process::id()
        ))
    }

    #[test]
    fn spooled_partitions_match_full_view_and_are_invariant_to_batch_size() -> Result<(), String> {
        let dir = codec::terms::locate_sources_dir().ok_or("missing sources directory")?;
        let bundle =
            codec::provenance::load_scoped_bundle(&dir, |_| false).map_err(|e| e.to_string())?;
        let mut full = view::Folded::default();
        let mut base = view::Folded::default();
        let mut spool = SpoolIndex::create(&scratch_path("inv"))?;
        {
            let mut writer = spool.writer()?;
            let mut feed = |origin: &str, channel: &str, payload: &[u8]| -> Result<(), String> {
                let seq = full.view.cut_u64();
                let stamp = Stamp {
                    monotonic_ns: seq,
                    wall_ns: 1_797_134_400_000_000_000 + seq,
                };
                for ev in codec::declared_frame(origin, channel, "", 1, payload)
                    .map_err(|e| e.to_string())?
                {
                    full.apply(seq, stamp, &ev);
                    if is_base_public_event(&ev) {
                        base.apply(seq, stamp, &ev);
                    } else {
                        base.view.advance(seq, stamp);
                        writer.record(seq, stamp, true, ev)?;
                    }
                }
                Ok(())
            };
            for f in &bundle.frames {
                feed(&f.origin, &f.channel, &f.payload)?;
            }
            feed(
                "kalshi",
                "rest/markets",
                include_bytes!("../tests/fixtures/kalshi_settled_markets.json"),
            )?;
            writer.finish()?;
        }

        let keys = spool.listings()?.to_vec();
        assert_eq!(keys.len(), 3);

        // Compile directly on full View as ground truth.
        let mut full_compiler = Compiler::default();
        let mut expected = Vec::new();
        for k in &keys {
            let id = Agreement::of(Scoped::of(&k.0, &k.1));
            let listing = full.view.listing(&id).ok_or("missing full listing")?;
            let law = full_compiler.compile(&full.view, &listing)?;
            expected.push((law.listing, law.asset, law.law, law.schedule));
        }

        // Batch sizes 1, 2, and 3 must reproduce the full-View compilations identically.
        for batch in [1usize, 2, 3] {
            let mut part_compiler = Compiler::default();
            let mut got = Vec::new();
            for chunk in keys.chunks(batch) {
                let state = spool.load_partition(&base.view, chunk)?;
                for k in chunk {
                    let id = Agreement::of(Scoped::of(&k.0, &k.1));
                    let listing = state.listing(&id).ok_or("missing spooled listing")?;
                    let law = part_compiler.compile(&state, &listing)?;
                    got.push((law.listing, law.asset, law.law, law.schedule));
                }
            }
            assert!(
                got == expected,
                "batch size {batch} diverged from full View"
            );
        }

        // Adversarial control: a non-public frame (`public_frame == false`, e.g. a private
        // portfolio settlement classified by declared reader visibility) must never enter the spool.
        let mut private_spool = SpoolIndex::create(&scratch_path("private-gate"))?;
        {
            let mut w = private_spool.writer()?;
            let listing = Agreement::of(Scoped::of(b"kalshi", b"KXTEST-PRIVATE"));
            w.record(
                1,
                Stamp {
                    monotonic_ns: 1,
                    wall_ns: 1_797_134_400_000_000_001,
                },
                false,
                Event::SettlementFinalized { listing },
            )?;
            w.finish()?;
        }
        assert_eq!(private_spool.spooled_bytes(), 0);
        assert!(private_spool.listings()?.is_empty());
        Ok(())
    }
}
