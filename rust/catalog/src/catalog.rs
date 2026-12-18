//! The catalog applies each transition once. Client threads encode the
//! immutable relation or the projected component for their paired prefix.
use reading::semantic::{egraph::ClauseId, live::SystemOne, publication::Publication, wire};
use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, Read, Write},
    os::unix::net::UnixStream,
    ops::Bound::{Excluded, Unbounded},
    sync::Arc,
};
use view::custody::{CatalogReply, CatalogRequest, SemanticCursor};

/// A frame: its byte count as a u32, little-endian, then its bytes.
pub fn write_frame(stream: &mut UnixStream, bytes: &[u8]) -> io::Result<()> {
    let count = u32::try_from(bytes.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "a frame longer than a u32 counts"))?;
    stream.write_all(&count.to_le_bytes())?;
    stream.write_all(bytes)
}

/// The next frame, or none where the client closed the connection between frames.
pub fn read_frame(stream: &mut UnixStream) -> io::Result<Option<Vec<u8>>> {
    let mut count = [0u8; std::mem::size_of::<u32>()];
    match stream.read_exact(&mut count) {
        Ok(()) => (),
        Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => return Ok(None),
        Err(e) => return Err(e),
    }
    let length = u32::from_le_bytes(count);
    let count = usize::try_from(length)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "a frame longer than this machine addresses"))?;
    // A torn or invalid length must not allocate the advertised frame.
    let mut bytes = Vec::new();
    stream.take(u64::from(length)).read_to_end(&mut bytes)?;
    if bytes.len() != count {
        return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "short catalog frame"));
    }
    Ok(Some(bytes))
}

mod documents;
pub mod root;
pub use documents::Documents;

pub type Reply = Box<dyn FnOnce() -> CatalogReply + Send>;

pub struct Book {
    epoch: [u8; 32],
    generation: [u8; 32],
    chain: Option<[u8; 32]>,
    pub one: SystemOne,
    kept: Publication,
    published: u64,
    // Empty receipt steps can move the publication without changing a clause.
    revision: u64,
    // A clause last changed after a client's cut iff at least one of its
    // changes is in the interval. This also holds for withdrawn clauses.
    latest: BTreeMap<ClauseId, u64>,
    by_cut: BTreeMap<u64, BTreeSet<ClauseId>>,
}

/// Incremental state tracking which claims were last published to `catalog.semgen` by clause
/// so withdrawn or refuted claims are immediately zeroed in SHM.
#[derive(Default)]
pub struct SemGenSync {
    seeded: bool,
    by_clause: BTreeMap<ClauseId, Vec<(reading::semantic::egraph::ClaimKey, u64)>>,
}

impl Book {
    pub fn open(tape: &std::path::Path, bodies: reading::corpus::Bodies) -> Result<Self, String> {
        let documents = Documents::at(tape)?;
        let epoch = documents.epoch(tape)?;
        let one = documents.reader(bodies)?;
        Self::from_restored(epoch, one)
    }

    /// Build a semantic publication book from an already-opened or warm-restored `SystemOne`.
    pub fn from_restored(epoch: [u8; 32], mut one: SystemOne) -> Result<Self, String> {
        let mut generation = [0; 32];
        std::fs::File::open("/dev/urandom")
            .and_then(|mut file| file.read_exact(&mut generation))
            .map_err(|error| format!("semantic publisher generation: {error}"))?;
        let kept = Publication::start(&mut one)?;
        Ok(Self {
            epoch,
            generation,
            chain: None,
            one,
            kept,
            published: 0,
            revision: 0,
            latest: BTreeMap::new(),
            by_cut: BTreeMap::new(),
        })
    }

    pub fn epoch(&self) -> [u8; 32] {
        self.epoch
    }

    /// Coverage already served, including any verified sparse tail.
    pub fn published(&self) -> u64 {
        self.published
    }

    // Fixed-width prefix witness. Keep no per-request history. Every client
    // can resume independently until a publisher restart forces attachment.
    fn cursor(&self, next: u64, chain: [u8; 32], revision: u64) -> SemanticCursor {
        use sha2::{Digest, Sha256};
        let continuation = Sha256::new()
            .chain_update(self.generation)
            .chain_update(self.epoch)
            .chain_update(next.to_le_bytes())
            .chain_update(chain)
            .chain_update(revision.to_le_bytes())
            .finalize().into();
        SemanticCursor { epoch: self.epoch, next, chain, revision, continuation }
    }

    fn index_changes(&mut self, cut: u64, changed: BTreeSet<ClauseId>) {
        for clause in changed {
            if let Some(old) = self.latest.insert(clause.clone(), cut) {
                if let Some(set) = self.by_cut.get_mut(&old) {
                    set.remove(&clause);
                    if set.is_empty() {
                        self.by_cut.remove(&old);
                    }
                }
            }
            self.by_cut.entry(cut).or_default().insert(clause);
        }
    }

    #[cfg(test)]
    pub fn answer(&mut self, request: &CatalogRequest, cut: u64, chain: [u8; 32]) -> Result<CatalogReply, String> {
        Ok(self.prepare(request, cut, chain)?())
    }

    fn advance_to(&mut self, cut: u64, chain: [u8; 32]) -> Result<BTreeSet<ClauseId>, String> {
        if self.published >= cut {
            return Ok(BTreeSet::new());
        }
        let changed = self.kept.update(&mut self.one)?;
        if !changed.is_empty() {
            self.revision = cut;
        }
        // Before the first publication there is no earlier cursor to
        // repair. The root already owns every initial clause.
        if self.published != 0 {
            self.index_changes(cut, changed.clone());
        }
        self.published = cut;
        self.chain = Some(chain);
        Ok(changed)
    }

    /// Publish initial or incremental per-claim `SemGen` digests to shared memory (`catalog.semgen`),
    /// zeroing any withdrawn or refuted claims immediately and bumping the SHM header revision.
    pub fn sync_semgen(
        &mut self,
        writer: &mut tape::shm::semgen::SemGenWriter,
        cut: u64,
        chain: [u8; 32],
        state: &mut SemGenSync,
    ) -> Result<(), String> {
        if cut == 0 || (cut == self.published && self.chain != Some(chain)) || cut < self.published {
            return Ok(());
        }
        let changed = self.advance_to(cut, chain)?;
        if !state.seeded {
            let snapshot = self.kept.snapshot();
            let all = reading::semantic::depends::semgen_for_claims(snapshot, None);
            state.by_clause.clear();
            for row in &snapshot.claims {
                if let Some(&(key_hash, _)) = all.get(&row.claim) {
                    state
                        .by_clause
                        .entry(row.clause.clone())
                        .or_default()
                        .push((row.claim.clone(), key_hash));
                }
            }
            for &(key_hash, state_digest) in all.values() {
                writer
                    .set(key_hash, state_digest)
                    .map_err(|e| format!("write initial catalog.semgen: {e}"))?;
            }
            writer.commit(cut, self.one.origin_cut(), chain);
            state.seeded = true;
            return Ok(());
        }
        if !changed.is_empty() {
            let mut scope = changed;
            self.one.expand_scope(&mut scope);
            let mut previous: BTreeMap<reading::semantic::egraph::ClaimKey, u64> = BTreeMap::new();
            for clause in &scope {
                if let Some(entries) = state.by_clause.remove(clause) {
                    for (claim, key_hash) in entries {
                        previous.insert(claim, key_hash);
                    }
                }
            }
            let projected = self.kept.project(&scope);
            let fresh = reading::semantic::depends::semgen_for_claims(&projected, None);
            for &(key_hash, state_digest) in fresh.values() {
                writer
                    .set(key_hash, state_digest)
                    .map_err(|e| format!("update catalog.semgen: {e}"))?;
            }
            for (old_claim, old_key) in previous {
                if !fresh.contains_key(&old_claim) {
                    writer
                        .set(old_key, 0)
                        .map_err(|e| format!("withdraw catalog.semgen: {e}"))?;
                }
            }
            for row in &projected.claims {
                if let Some(&(key_hash, _)) = fresh.get(&row.claim) {
                    state
                        .by_clause
                        .entry(row.clause.clone())
                        .or_default()
                        .push((row.claim.clone(), key_hash));
                }
            }
            writer.commit(cut, self.one.origin_cut(), chain);
        }
        Ok(())
    }

    pub fn prepare(&mut self, request: &CatalogRequest, cut: u64, chain: [u8; 32]) -> Result<Reply, String> {
        if cut < request.at_least() {
            return Err("semantic prefix short of requested coverage".into());
        }
        if cut == 0 || (cut == self.published && self.chain != Some(chain)) {
            return Err("empty or conflicting semantic prefix".into());
        }
        if let CatalogRequest::FactorsSince { from, .. } = request {
            if from.next > self.published || *from != self.cursor(from.next, from.chain, from.revision) {
                return Err("semantic predecessor unavailable, reattach Factors".into());
            }
        }
        if cut < self.published {
            return Err("semantic frontier regressed".into());
        }
        let _ = self.advance_to(cut, chain)?;
        let cursor = self.cursor(cut, chain, self.revision);
        let form = wire::form();
        let census = wire::census_bytes(self.one.decision_census());
        match request {
            CatalogRequest::Factors { claims, .. } => {
                let relation = if claims.is_empty() {
                    Arc::clone(self.kept.snapshot())
                } else {
                    let scope = self.one.factor_scope(claims)?;
                    Arc::new(self.kept.project(&scope))
                };
                let complete = claims.is_empty();
                let mut cursor = cursor;
                if !complete {
                    cursor.continuation = [0; 32];
                }
                Ok(Box::new(move || {
                    let relation = wire::relation_bytes(&relation);
                    CatalogReply::Lowered {
                        cursor,
                        complete,
                        digest: wire::publication_digest(None, &cursor, complete, &form, &census, &[], &relation),
                        form,
                        census,
                        relation,
                    }
                }))
            }
            CatalogRequest::FactorsSince { from, .. } => {
                let mut scope = self
                    .by_cut
                    .range((Excluded(from.next), Unbounded))
                    .flat_map(|(_, clauses)| clauses.iter().cloned())
                    .collect();
                self.one.expand_scope(&mut scope);
                let changed = self.kept.project(&scope);
                let from = *from;
                Ok(Box::new(move || {
                    let removed = wire::scope_bytes(&scope);
                    let replaced = wire::relation_bytes(&changed);
                    CatalogReply::Changes {
                        from,
                        to: cursor,
                        digest: wire::publication_digest(Some(&from), &cursor, false, &form, &census, &removed, &replaced),
                        form,
                        census,
                        removed,
                        replaced,
                    }
                }))
            }
            CatalogRequest::Pin { .. } | CatalogRequest::Search { .. } => {
                Err("metadata request sent to semantic follower".into())
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;
    use intake::Fold;
    use reading::semantic::wire::{relation_of, Subscriber};
    use tape::{
        clock::Stamp,
        record::{Direction, Record},
        retention::StorageClass,
        store::{TapeConfig, TapeReader, TapeWriter},
    };

    #[test]
    fn changes_restore_the_recorded_settlements_at_the_semantic_cut(
    ) -> Result<(), Box<dyn std::error::Error>> {
        let tape = std::env::temp_dir().join(format!(
            "semantic-catalog-{}",
            tape::clock::now().monotonic_ns
        ));
        let writer = TapeWriter::open(&tape, TapeConfig::unbounded())?;
        intake::declarations::declare(&writer, &["kalshi", "governing-document"]);
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
        let bundle = intake::provenance::load_scoped_bundle(&dir, |origin| origin == "kalshi")
            .map_err(|e| format!("kalshi evidence: {e}"))?;
        let mut frames: Vec<_> = bundle
            .frames
            .into_iter()
            .map(|frame| (frame.origin, frame.channel, frame.payload))
            .collect();
        frames.push((
            "kalshi".into(),
            "rest/markets".into(),
            include_bytes!("../../reading/tests/fixtures/kalshi_kxhighny_markets_reply.json")
                .to_vec(),
        ));
        for (index, (origin, channel, payload)) in frames.into_iter().enumerate() {
            let wall_ns = 1_797_134_400_000_000_000 + u64::try_from(index)?;
            writer.append_batch_stamped(vec![(
                Stamp {
                    wall_ns,
                    monotonic_ns: wall_ns,
                },
                Record::Frame {
                    stream_id: 1,
                    origin,
                    channel,
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload,
                },
                StorageClass::Permanent,
            )])?;
        }
        writer.close("completed")?;
        let mut reader = TapeReader::open(&tape)?;
        let mut fold = intake::bus::Publisher::new(Fold::exact_with_blob_store(reader.blob_store()));
        let epoch = crate::source_epoch(&tape)?;
        let mut book = Book::open(&tape, crate::tape_bodies(reader.blob_store()))?;
        let all = CatalogRequest::Factors { claims: Vec::new(), at_least: 1 };
        assert!(book.answer(&all, 0, fold.chain()).is_err());
        let mut attached = None;
        while let Some(env) = reader.read_next()? {
            if let Some(step) = fold.take(&env)? {
                book.one.apply_transition(fold.view(), step.step.transition.events())?;
            }
            if attached.is_none() {
                let reply = book.answer(&all, fold.taken(), fold.chain())?;
                assert!(Subscriber::attach(&reply, epoch, fold.taken(), [7; 32]).is_err());
                attached = Some(Subscriber::attach(&reply, epoch, fold.taken(), fold.chain())?);
            } else if book.one.decision_census().listings > 0 && book.revision == 0 {
                // Another subscriber requested a publication before the
                // final unrelated receipt. Both must name the same edit.
                drop(book.answer(&all, fold.taken(), fold.chain())?);
            }
        }
        let mut subscriber = attached.ok_or("empty recording")?;
        assert_eq!(subscriber.publication().delta().revision, subscriber.cursor().revision);
        assert_eq!(subscriber.cursor().revision, 0);
        let mut restarted = Book::open(&tape, crate::tape_bodies(reader.blob_store()))?;
        let stale = CatalogRequest::FactorsSince { from: subscriber.cursor(), at_least: fold.taken() };
        assert!(restarted.answer(&stale, fold.taken(), fold.chain()).is_err());
        let cut = fold.taken();
        let chain = fold.chain();
        let from = subscriber.cursor();
        for future in [
            CatalogRequest::Factors { claims: Vec::new(), at_least: cut + 1 },
            CatalogRequest::FactorsSince { from, at_least: cut + 1 },
        ] {
            let previous = book.published();
            assert!(book.answer(&future, cut, chain).is_err());
            assert_eq!(book.published(), previous);
        }
        let request = CatalogRequest::FactorsSince { from, at_least: cut };
        let reply = book.answer(&request, cut, chain)?;
        let mut corrupted = reply.clone();
        if let CatalogReply::Changes { replaced, .. } = &mut corrupted {
            replaced.push(0);
        }
        assert!(subscriber.advance(&corrupted, cut, chain).is_err());
        // A consistently hashed response can still name an edit before
        // this interval, or claim one that the source has yet to reach.
        for outside in [from.next, cut + 1] {
            let mut invalid = reply.clone();
            let CatalogReply::Changes { to, digest, form, census, removed, replaced, .. } = &mut invalid else {
                return Err("missing changes".into());
            };
            to.revision = outside;
            *digest = wire::publication_digest(Some(&from), to, false, form, census, removed, replaced);
            assert!(subscriber.advance(&invalid, cut, chain).is_err());
        }
        assert_eq!(subscriber.cursor(), from);
        subscriber.advance(&reply, cut, chain)?;
        assert!(subscriber.advance(&reply, cut, chain).is_err());
        assert!(subscriber.decision_census() == book.one.decision_census());
        let current = subscriber.cursor();
        assert!(current.revision > from.next && current.revision < current.next);
        assert_eq!(subscriber.publication().delta().revision, current.revision);
        let fresh = Subscriber::attach(&book.answer(&all, cut, chain)?, epoch, cut, chain)?;
        assert_eq!(fresh.publication().delta().revision, current.revision);
        assert_eq!(fresh.publication().through(), cut);
        assert_eq!(fresh.publication().totals(), subscriber.publication().totals());
        let repeat = book.answer(&CatalogRequest::FactorsSince { from: current, at_least: cut }, cut, chain)?;
        subscriber.advance(&repeat, cut, chain)?;
        assert_eq!(subscriber.cursor(), current);
        let held = subscriber.publication().snapshot();
        assert_eq!(held.claims.len(), 120);
        assert_eq!(held.credal_factors.len(), 40);
        assert!(wire::relation_bytes(held) == wire::relation_bytes(&book.one.lowered()?));
        let rival = SemanticCursor { chain: [9; 32], ..current };
        assert!(book.answer(&CatalogRequest::FactorsSince { from: rival, at_least: cut }, cut, chain).is_err());
        let first = fold
            .view()
            .resolved_listings()
            .next()
            .ok_or("no recorded market")?;
        let ask = CatalogRequest::Factors {
            claims: vec![first.agreement],
            at_least: cut,
        };
        let CatalogReply::Lowered {
            cursor,
            complete: false,
            digest: _,
            census: _,
            relation,
            form,
        } = book.answer(&ask, cut, chain)?
        else {
            return Err("missing contract component".into());
        };
        assert_eq!(cursor.next, cut);
        let component = relation_of(&relation, &form)?;
        assert_eq!(component.claims.len(), 6);
        // Publish Book's lowered claims into SHM `catalog.semgen` and verify exact parity with
        // `semgen_for_claims(&book.one.lowered()?, None)` across every lowered claim.
        let semgen_path = tape::shm::semgen::path_for_tape(&tape);
        let mut semgen_writer = tape::shm::semgen::SemGenWriter::create(
            &semgen_path,
            epoch,
            book.one.origin_cut(),
            1024,
        )?;
        let mut semgen_sync = SemGenSync::default();
        book.sync_semgen(&mut semgen_writer, cut, chain, &mut semgen_sync)?;
        let semgen_reader = tape::shm::semgen::SemGenReader::open(&semgen_path)?;
        let hdr = semgen_reader.header().ok_or("missing semgen header")?;
        assert_eq!((hdr.epoch, hdr.published_cut, hdr.chain), (epoch, cut, chain));
        let expected_semgen = reading::semantic::depends::semgen_for_claims(&book.one.lowered()?, None);
        assert_eq!(expected_semgen.len(), 120);
        let pairs: Vec<(u64, u64)> = expected_semgen.values().copied().collect();
        assert!(semgen_reader.verify(&pairs), "all 120 SHM SemGen entries must verify");
        // The exact same receipt chain must not accept a projection
        // generated with a different native document edition.
        let root = tape.join("system-one");
        std::fs::create_dir(&root)?;
        assert!(Documents::at(&tape).is_err());
        let manifest = root.join("manifest.json");
        std::fs::write(&manifest, b"{}")?;
        let other = Documents::at(&tape)?;
        assert_ne!(other.epoch(&tape)?, epoch);
        let full = book.answer(&all, cut, chain)?;
        assert!(Subscriber::attach(&full, other.epoch(&tape)?, cut, chain).is_err());
        assert!(other.reader(crate::tape_bodies(reader.blob_store())).is_err());
        std::fs::write(&manifest, b"not a document index")?;
        assert_ne!(Documents::at(&tape)?.epoch(&tape)?, other.epoch(&tape)?);
        assert!(Book::open(&tape, crate::tape_bodies(reader.blob_store())).is_err());
        std::fs::remove_dir_all(tape)?;
        Ok(())
    }
}
