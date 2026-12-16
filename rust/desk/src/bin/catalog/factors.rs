//! The semantic reader has its own cursor. No document parsing, lowering or
//! serialization runs on the catalog's custody and listing thread.
use super::{attach, ring_identity, Asked, History, IDLE, RETRY, SLICE};
use intake::bus::Followed;
use reading::semantic::{egraph::ClauseId, live::SystemOne, publication::Publication, wire};
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Bound::{Excluded, Unbounded},
    path::{Path, PathBuf},
    sync::mpsc,
    thread,
    time::Instant,
};
use view::custody::{CatalogReply, CatalogRequest, SemanticCursor};

pub(super) fn start(ring: PathBuf, mut history: History) -> Result<mpsc::Sender<Asked>, String> {
    let (send, receive) = mpsc::channel();
    thread::Builder::new()
        .name("catalog-factors".into())
        .spawn(move || loop {
            match follow(&ring, &mut history, &receive) {
                Ok(()) => break,
                Err(why) => {
                    history.anchor = None;
                    eprintln!("catalog: restarting semantic follower: {why}");
                    for asked in receive.try_iter() {
                        respond(
                            asked,
                            CatalogReply::Unknown {
                                cut: 0,
                                why: why.clone(),
                            },
                        );
                    }
                    thread::sleep(RETRY);
                }
            }
        })
        .map_err(|e| format!("start semantic follower: {e}"))?;
    Ok(send)
}

fn respond(asked: Asked, reply: CatalogReply) {
    if asked.reply_to.send((asked.stream, reply)).is_err() {
        eprintln!("catalog: semantic client left before its reply");
    }
}

fn follow(
    ring: &Path,
    history: &mut History,
    receive: &mpsc::Receiver<Asked>,
) -> Result<(), String> {
    let identity = ring_identity(ring)?;
    let mut follower = attach(ring, &history.blobs)?;
    let mut book = Book::new(desk::tape_bodies(history.blobs.clone()), source_epoch(&history.tape)?)?;
    loop {
        let began = Instant::now();
        let mut idle = false;
        while began.elapsed() < SLICE {
            match follower
                .poll_transition()
                .map_err(|e| format!("semantic ring: {e:?}"))?
            {
                Followed::Step((transition, _)) => {
                    history.anchor = None;
                    book.one
                        .apply_transition(follower.view(), transition.events())?;
                }
                Followed::Level if follower.covered() >= follower.resumes_at() => {
                    history.anchor = None;
                    idle = true;
                    break;
                }
                Followed::Level | Followed::Gap { .. } => {
                    history.recover_with(&mut follower, Some(&mut book.one))?;
                }
            }
        }
        if ring_identity(ring)? != identity {
            return Err("capture replaced its exact ring".into());
        }
        let request = if idle {
            match receive.recv_timeout(IDLE) {
                Ok(asked) => Some(asked),
                Err(mpsc::RecvTimeoutError::Timeout) => None,
                Err(mpsc::RecvTimeoutError::Disconnected) => return Ok(()),
            }
        } else {
            match receive.try_recv() {
                Ok(asked) => Some(asked),
                Err(mpsc::TryRecvError::Empty) => None,
                Err(mpsc::TryRecvError::Disconnected) => return Ok(()),
            }
        };
        if let Some(asked) = request {
            if asked.withdrawn() {
                continue;
            }
            let cut = follower.covered();
            let reply = match book.answer(&asked.request, cut, follower.chain().ok_or("unlinked semantic prefix")?) {
                Ok(reply) => reply,
                Err(why) => CatalogReply::Unknown { cut, why },
            };
            respond(asked, reply);
        }
    }
}

fn source_epoch(tape: &Path) -> Result<[u8; 32], String> {
    let first = tape::store::TapeReader::open(tape)
        .and_then(|mut reader| reader.read_next())
        .map_err(|error| error.to_string())?
        .ok_or("semantic tape has no genesis")?;
    let bytes = tape::record::encode_envelope(&first).map_err(|error| error.to_string())?;
    Ok(tape::blob::sha256_bytes(&bytes))
}

struct Book {
    epoch: [u8; 32],
    generation: [u8; 32],
    chain: Option<[u8; 32]>,
    one: SystemOne,
    kept: Publication,
    published: u64,
    // A clause last changed after a client's cut iff at least one of its
    // changes is in the interval. This also holds for withdrawn clauses.
    latest: BTreeMap<ClauseId, u64>,
    by_cut: BTreeMap<u64, BTreeSet<ClauseId>>,
}

impl Book {
    fn new(bodies: reading::corpus::Bodies, epoch: [u8; 32]) -> Result<Self, String> {
        use std::io::Read;
        let mut generation = [0; 32];
        std::fs::File::open("/dev/urandom")
            .and_then(|mut file| file.read_exact(&mut generation))
            .map_err(|error| format!("semantic publisher generation: {error}"))?;
        let mut one = SystemOne::new("decide")?.with_bodies(bodies);
        let kept = Publication::start(&mut one)?;
        Ok(Self {
            epoch,
            generation,
            chain: None,
            one,
            kept,
            published: 0,
            latest: BTreeMap::new(),
            by_cut: BTreeMap::new(),
        })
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

    fn answer(&mut self, request: &CatalogRequest, cut: u64, chain: [u8; 32]) -> Result<CatalogReply, String> {
        if cut == 0 || (cut == self.published && self.chain != Some(chain)) {
            return Err("empty or conflicting semantic prefix".into());
        }
        if let CatalogRequest::FactorsSince { from } = request {
            if from.next > self.published || *from != self.cursor(from.next, from.chain, from.revision) {
                return Err("semantic predecessor unavailable, reattach Factors".into());
            }
        }
        if cut < self.published {
            return Err("semantic frontier regressed".into());
        }
        if self.published < cut {
            let changed = self.kept.update(&mut self.one)?;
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
            self.published = cut;
            self.chain = Some(chain);
        }
        let cursor = self.cursor(cut, chain, self.by_cut.last_key_value().map_or(0, |(&at, _)| at));
        let form = wire::form();
        match request {
            CatalogRequest::Factors { claims } => {
                let relation = if claims.is_empty() {
                    wire::relation_bytes(self.kept.snapshot())
                } else {
                    let scope = self.one.factor_scope(claims)?;
                    wire::relation_bytes(&self.kept.project(&scope))
                };
                let complete = claims.is_empty();
                let mut cursor = cursor;
                if !complete {
                    cursor.continuation = [0; 32];
                }
                Ok(CatalogReply::Lowered {
                    cursor,
                    complete,
                    digest: wire::publication_digest(None, &cursor, complete, &form, &[], &relation),
                    form,
                    relation,
                })
            }
            CatalogRequest::FactorsSince { from } => {
                let mut scope = self
                    .by_cut
                    .range((Excluded(from.next), Unbounded))
                    .flat_map(|(_, clauses)| clauses.iter().cloned())
                    .collect();
                self.one.expand_scope(&mut scope);
                let changed = self.kept.project(&scope);
                let removed = wire::scope_bytes(&scope);
                let replaced = wire::relation_bytes(&changed);
                Ok(CatalogReply::Changes {
                    from: *from,
                    to: cursor,
                    digest: wire::publication_digest(Some(from), &cursor, false, &form, &removed, &replaced),
                    form,
                    removed,
                    replaced,
                })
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
            include_bytes!("../../../../reading/tests/fixtures/kalshi_kxhighny_markets_reply.json")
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
        let epoch = source_epoch(&tape)?;
        let mut book = Book::new(desk::tape_bodies(reader.blob_store()), epoch)?;
        let all = CatalogRequest::Factors { claims: Vec::new() };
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
            }
        }
        let mut subscriber = attached.ok_or("empty recording")?;
        let mut restarted = Book::new(desk::tape_bodies(reader.blob_store()), epoch)?;
        let stale = CatalogRequest::FactorsSince { from: subscriber.cursor() };
        assert!(restarted.answer(&stale, fold.taken(), fold.chain()).is_err());
        let cut = fold.taken();
        let chain = fold.chain();
        let from = subscriber.cursor();
        let request = CatalogRequest::FactorsSince { from };
        let reply = book.answer(&request, cut, chain)?;
        let mut corrupted = reply.clone();
        if let CatalogReply::Changes { replaced, .. } = &mut corrupted {
            replaced.push(0);
        }
        assert!(subscriber.advance(&corrupted, cut, chain).is_err());
        assert_eq!(subscriber.cursor(), from);
        subscriber.advance(&reply, cut, chain)?;
        assert!(subscriber.advance(&reply, cut, chain).is_err());
        let current = subscriber.cursor();
        let repeat = book.answer(&CatalogRequest::FactorsSince { from: current }, cut, chain)?;
        subscriber.advance(&repeat, cut, chain)?;
        assert_eq!(subscriber.cursor(), current);
        let held = subscriber.publication().snapshot();
        assert_eq!(held.claims.len(), 120);
        assert_eq!(held.credal_factors.len(), 40);
        assert!(wire::relation_bytes(held) == wire::relation_bytes(&book.one.lowered()?));
        let rival = SemanticCursor { chain: [9; 32], ..current };
        assert!(book.answer(&CatalogRequest::FactorsSince { from: rival }, cut, chain).is_err());
        let first = fold
            .view()
            .resolved_listings()
            .next()
            .ok_or("no recorded market")?;
        let ask = CatalogRequest::Factors {
            claims: vec![first.agreement],
        };
        let CatalogReply::Lowered {
            cursor,
            complete: false,
            digest: _,
            relation,
            form,
        } = book.answer(&ask, cut, chain)?
        else {
            return Err("missing contract component".into());
        };
        assert_eq!(cursor.next, cut);
        let component = relation_of(&relation, &form)?;
        assert_eq!(component.claims.len(), 6);
        std::fs::remove_dir_all(tape)?;
        Ok(())
    }
}
