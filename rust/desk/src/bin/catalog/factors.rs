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
use view::custody::{CatalogReply, CatalogRequest};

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
    let mut book = Book::new(desk::tape_bodies(history.blobs.clone()))?;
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
            let reply = match book.answer(&asked.request, cut) {
                Ok(reply) => reply,
                Err(why) => CatalogReply::Unknown { cut, why },
            };
            respond(asked, reply);
        }
    }
}

struct Book {
    one: SystemOne,
    kept: Publication,
    published: u64,
    // A clause last changed after a client's cut iff at least one of its
    // changes is in the interval. This also holds for withdrawn clauses.
    latest: BTreeMap<ClauseId, u64>,
    by_cut: BTreeMap<u64, BTreeSet<ClauseId>>,
}

impl Book {
    fn new(bodies: reading::corpus::Bodies) -> Result<Self, String> {
        let mut one = SystemOne::new("decide")?.with_bodies(bodies);
        let kept = Publication::start(&mut one)?;
        Ok(Self {
            one,
            kept,
            published: 0,
            latest: BTreeMap::new(),
            by_cut: BTreeMap::new(),
        })
    }

    fn answer(&mut self, request: &CatalogRequest, cut: u64) -> Result<CatalogReply, String> {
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
        }
        let form = wire::form();
        match request {
            CatalogRequest::Factors { claims } => {
                let relation = if claims.is_empty() {
                    wire::relation_bytes(self.kept.snapshot())
                } else {
                    let scope = self.one.factor_scope(claims)?;
                    wire::relation_bytes(&self.kept.project(&scope))
                };
                Ok(CatalogReply::Lowered {
                    cut,
                    form,
                    relation,
                })
            }
            CatalogRequest::FactorsSince { cut: from } => {
                if *from > cut {
                    return Err(format!(
                        "requested cut {from} is ahead of semantic cut {cut}"
                    ));
                }
                let mut scope = self
                    .by_cut
                    .range((Excluded(*from), Unbounded))
                    .flat_map(|(_, clauses)| clauses.iter().cloned())
                    .collect();
                self.one.expand_scope(&mut scope);
                let changed = self.kept.project(&scope);
                Ok(CatalogReply::Changes {
                    from: *from,
                    to: cut,
                    form,
                    removed: wire::scope_bytes(&scope),
                    replaced: wire::relation_bytes(&changed),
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
    use reading::semantic::wire::{relation_of, scope_of};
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
        let mut fold = Fold::exact_with_blob_store(reader.blob_store());
        let mut book = Book::new(desk::tape_bodies(reader.blob_store()))?;
        let all = CatalogRequest::Factors { claims: Vec::new() };
        let CatalogReply::Lowered {
            relation,
            form,
            cut: from,
        } = book.answer(&all, 0)?
        else {
            return Err("opening lowering".into());
        };
        let mut subscriber = Publication::attach(from, relation_of(&relation, &form)?);
        while let Some(env) = reader.read_next()? {
            let step = fold.take(&env);
            assert!(step.decode_error.is_none(), "{:?}", step.decode_error);
            book.one
                .apply_transition(fold.view(), step.transition.events())?;
        }
        let cut = fold.view().cut_u64();
        let CatalogReply::Changes {
            to,
            removed,
            replaced,
            form,
            ..
        } = book.answer(&CatalogRequest::FactorsSince { cut: from }, cut)?
        else {
            return Err("expected changes".into());
        };
        assert_eq!(to, cut);
        subscriber.advance(from, to, &scope_of(&removed, &form)?, relation_of(&replaced, &form)?)?;
        assert_eq!(subscriber.through(), cut);
        let held = subscriber.snapshot();
        assert_eq!(held.claims.len(), 120);
        assert_eq!(held.credal_factors.len(), 40);
        assert!(wire::relation_bytes(held) == wire::relation_bytes(&book.one.lowered()?));
        assert!(book
            .answer(&CatalogRequest::FactorsSince { cut: cut + 1 }, cut)
            .is_err());
        let first = fold
            .view()
            .resolved_listings()
            .next()
            .ok_or("no recorded market")?;
        let ask = CatalogRequest::Factors {
            claims: vec![first.agreement],
        };
        let CatalogReply::Lowered {
            cut: at,
            relation,
            form,
        } = book.answer(&ask, cut)?
        else {
            return Err("missing contract component".into());
        };
        assert_eq!(at, cut);
        let component = relation_of(&relation, &form)?;
        assert_eq!(component.claims.len(), 6);
        std::fs::remove_dir_all(tape)?;
        Ok(())
    }
}
