//! Pricing subscribes to the catalog. Only offline reconstruction interprets
//! the receipt stream. A socket reply is provisional until its exact prefix
//! matches the independently applied evidence, including sparse tails.

use desk::catalog::{read_frame, write_frame};
use reading::semantic::{
    live::{DecisionCensus, SystemOne},
    publication::Publication,
    wire::Subscriber,
};
use std::{
    collections::VecDeque,
    os::unix::net::UnixStream,
    path::Path,
    sync::mpsc::{self, Receiver, SyncSender, TryRecvError},
    time::Duration,
};
use view::{
    custody::{catalog_forms, CatalogReply, CatalogRequest, SemanticCursor},
    encoding::{decode_all, Encoded, Forms},
};

pub(super) enum Meaning {
    Reconstruct {
        reader: Box<SystemOne>,
        projection: Option<Box<Publication>>,
    },
    Catalog(Box<Subscription>),
}

impl Meaning {
    pub(super) fn reconstruct(bodies: reading::corpus::Bodies) -> Result<Self, String> {
        Ok(Self::Reconstruct {
            reader: Box::new(SystemOne::new(super::SYSTEM_ONE)?.with_bodies(bodies)),
            projection: None,
        })
    }

    pub(super) fn subscribe(tape: &Path) -> Result<Self, String> {
        Ok(Self::Catalog(Box::new(Subscription::open(tape)?)))
    }

    pub(super) fn read(&mut self, required: u64) -> Result<(&Publication, &DecisionCensus), String> {
        match self {
            Self::Reconstruct { reader, projection } => {
                let publication = match projection {
                    Some(publication) => {
                        publication.update(reader)?;
                        publication
                    }
                    None => projection.insert(Box::new(Publication::start(reader)?)),
                };
                Ok((publication, reader.decision_census()))
            }
            Self::Catalog(subscription) => {
                let subscriber = subscription.verified(required)
                    .ok_or("no verified semantic publication for this evidence")?;
                Ok((subscriber.publication(), subscriber.decision_census()))
            }
        }
    }
}

type Snapshot = Box<Subscriber>;

enum Stage {
    Detached,
    Receiving,
    Pairing(Snapshot),
    Verified(Snapshot),
}

pub(super) struct Subscription {
    request: SyncSender<Option<Snapshot>>,
    response: Receiver<Snapshot>,
    stage: Stage,
    // Only chain links, never events or view copies. If the socket is
    // overtaken, request a current root instead of guessing the missing link.
    links: VecDeque<(u64, [u8; 32])>,
}

impl Subscription {
    fn open(tape: &Path) -> Result<Self, String> {
        let epoch = desk::source_epoch(tape)?;
        let path = tape.join("catalog");
        let (request, work) = mpsc::sync_channel::<Option<Snapshot>>(1);
        let (result, response) = mpsc::sync_channel(1);
        std::thread::Builder::new()
            .name("semantic-reader".into())
            .spawn(move || {
                let mut stream = None;
                while let Ok(mut prior) = work.recv() {
                    let mut retry = Duration::from_millis(1);
                    loop {
                        let candidate = receive(&path, &mut stream, epoch, prior.take());
                        match candidate {
                            Ok(next) => {
                                if result.send(next).is_err() {
                                    return;
                                }
                                break;
                            }
                            Err(why) => {
                                // A publisher restart invalidates the continuation.
                                // Reattach in this thread while evidence keeps moving.
                                stream = None;
                                eprintln!("decide: catalog reattachment: {why}");
                                match work.recv_timeout(retry) {
                                    Err(mpsc::RecvTimeoutError::Disconnected) => return,
                                    Err(mpsc::RecvTimeoutError::Timeout) => {}
                                    Ok(newer) => prior = newer,
                                }
                                retry = (retry * 2).min(Duration::from_secs(1));
                            }
                        }
                    }
                }
            })
            .map_err(|e| format!("start semantic reader: {e}"))?;
        Ok(Self { request, response, stage: Stage::Detached, links: VecDeque::new() })
    }

    pub(super) fn observe(&mut self, next: u64, chain: [u8; 32]) {
        // classified(measured_machine): 2.5 MiB of outstanding prefix proofs
        const LINKS: usize = 65_536;
        if self.links.len() == LINKS {
            self.links.pop_front();
        }
        self.links.push_back((next, chain));
    }

    fn verified(&self, required: u64) -> Option<&Subscriber> {
        match &self.stage {
            Stage::Verified(root) if root.cursor().next >= required => Some(root),
            Stage::Detached | Stage::Receiving | Stage::Pairing(_) | Stage::Verified(_) => None,
        }
    }

    fn pair(&self, cursor: SemanticCursor) -> Result<bool, String> {
        // Steps are sparse. All receipt positions after one step and before
        // the next carry the chain of the earlier step.
        let end = self.links.partition_point(|(next, _)| *next <= cursor.next);
        if end == 0 {
            return Ok(false);
        }
        if self.links[end - 1].1 != cursor.chain {
            return Err(format!("catalog disagrees with receipt chain at {}", cursor.next));
        }
        Ok(true)
    }

    pub(super) fn ready(&mut self, required: u64, covered: u64) -> Result<bool, String> {
        if matches!(self.stage, Stage::Receiving) {
            match self.response.try_recv() {
                Ok(snapshot) => self.stage = Stage::Pairing(snapshot),
                Err(TryRecvError::Empty) => return Ok(false),
                Err(TryRecvError::Disconnected) => return Err("semantic reader stopped".into()),
            }
        }
        if let Stage::Pairing(root) = &self.stage {
            if root.cursor().next > covered {
                return Ok(false);
            }
        }
        if self.verified(required).is_some() {
            return Ok(true);
        }
        let prior = match std::mem::replace(&mut self.stage, Stage::Detached) {
            Stage::Pairing(root) if self.pair(root.cursor())? => {
                if root.cursor().next >= required {
                    self.stage = Stage::Verified(root);
                    return Ok(true);
                }
                // A later change arrived during decode. Reuse the verified
                // parent for FactorsSince, never for a stale valuation.
                Some(root)
            }
            Stage::Verified(root) => Some(root),
            Stage::Detached | Stage::Pairing(_) => None,
            Stage::Receiving => return Err("concurrent semantic requests".into()),
        };
        self.request.try_send(prior).map_err(|_| "semantic reader unavailable")?;
        self.stage = Stage::Receiving;
        Ok(false)
    }
}

fn frame<T: Encoded>(stream: &mut UnixStream) -> Result<T, String> {
    let bytes = read_frame(stream).map_err(|e| e.to_string())?.ok_or("catalog disconnected")?;
    decode_all(&bytes).map_err(|e| format!("catalog frame: {e:?}"))
}

fn receive(
    path: &Path,
    connection: &mut Option<UnixStream>,
    epoch: [u8; 32],
    prior: Option<Snapshot>,
) -> Result<Snapshot, String> {
    let stream = match connection {
        Some(stream) => stream,
        None => {
            let mut stream = UnixStream::connect(path).map_err(|e| e.to_string())?;
            // classified(measured_machine): detect a wedged local publisher
            let timeout = Some(Duration::from_secs(30));
            stream.set_read_timeout(timeout).map_err(|e| e.to_string())?;
            stream.set_write_timeout(timeout).map_err(|e| e.to_string())?;
            if frame::<Forms>(&mut stream)? != catalog_forms() {
                return Err("catalog forms disagree".into());
            }
            connection.insert(stream)
        }
    };
    let request = match &prior {
        None => CatalogRequest::Factors { claims: Vec::new() },
        Some(root) => CatalogRequest::FactorsSince { from: root.cursor() },
    };
    let mut encoded = Vec::new();
    request.encode(&mut encoded);
    write_frame(stream, &encoded).map_err(|e| e.to_string())?;
    let reply = frame::<CatalogReply>(stream)?;
    match (prior, &reply) {
        (None, CatalogReply::Lowered { cursor, .. }) => {
            Subscriber::attach(&reply, epoch, cursor.next, cursor.chain).map(Box::new)
        }
        (Some(mut root), CatalogReply::Changes { to, .. }) => {
            root.advance(&reply, to.next, to.chain)?;
            Ok(root)
        }
        (_, CatalogReply::Unknown { why, .. }) => Err(why.clone()),
        _ => Err("unexpected catalog reply for semantic request".into()),
    }
}

/// The ordinary consumer must reject an authentic old projection, issue a
/// continuation from it and use the paired result for the recorded decision.
#[cfg(test)]
pub(super) fn verify_recorded_catalog(
    tape: &Path,
    ring: &Path,
    tally: &mut super::Tally,
) -> Result<(), String> {
    use desk::catalog::Book;
    use intake::bus::{Followed, Follower, Replica};
    use std::os::unix::net::UnixListener;
    use std::time::Instant;

    let socket = UnixListener::bind(tape.join("catalog")).map_err(|e| e.to_string())?;
    let blobs = tape::store::TapeReader::open(tape).map_err(|e| e.to_string())?.blob_store();
    let mut prefix = Follower::attach(ring, Replica::new(Some(blobs.clone()))).map_err(|e| e.to_string())?;
    let mut book = Book::new(desk::tape_bodies(blobs), desk::source_epoch(tape)?)?;
    let final_cut = tally.cut;
    assert!(tally.semantic_next > 1);
    assert!(!tally.semantics_ready(final_cut)?);
    let (mut stream, _) = socket.accept().map_err(|e| e.to_string())?;
    stream.set_read_timeout(Some(Duration::from_secs(10))).map_err(|e| e.to_string())?;
    let mut bytes = Vec::new();
    catalog_forms().encode(&mut bytes);
    write_frame(&mut stream, &bytes).map_err(|e| e.to_string())?;
    for through in [1, final_cut] {
        let request = frame::<CatalogRequest>(&mut stream)?;
        assert_eq!(matches!(request, CatalogRequest::FactorsSince { .. }), through == final_cut);
        while prefix.view().cut_u64() < through {
            let Followed::Step(applied) = prefix.poll().map_err(|e| format!("{e:?}"))? else {
                return Err("missing catalog fixture receipt".into());
            };
            book.one.apply_transition(prefix.view(), &applied.outcome.events)?;
        }
        let reply = book.prepare(&request, through, prefix.chain().ok_or("catalog chain")?)?();
        bytes.clear();
        reply.encode(&mut bytes);
        write_frame(&mut stream, &bytes).map_err(|e| e.to_string())?;
        let Meaning::Catalog(subscription) = &mut tally.meaning else {
            return Err("expected a live subscription".into());
        };
        let until = Instant::now() + Duration::from_secs(10);
        while matches!(subscription.stage, Stage::Receiving) {
            assert!(!subscription.ready(tally.semantic_next, through - 1)?);
            assert!(Instant::now() < until, "subscriber failed to decode the recorded reply");
            std::thread::yield_now();
        }
        let Stage::Pairing(candidate) = &subscription.stage else {
            return Err("catalog reply exposed before its prefix".into());
        };
        let mut forged = candidate.cursor();
        forged.chain[0] ^= 1;
        assert!(subscription.pair(forged).is_err());
        assert_eq!(tally.semantics_ready(final_cut)?, through == final_cut);
        if through == 1 {
            assert!(tally.borrow_evidence(&[]).is_err());
        }
    }
    let (projection, census) = tally.meaning.read(tally.semantic_next)?;
    assert!(census == book.one.decision_census());
    assert!(reading::semantic::wire::relation_bytes(projection.snapshot())
        == reading::semantic::wire::relation_bytes(&book.one.lowered()?));
    assert!(tally.semantics_ready(final_cut)?);
    Ok(())
}
