//! Pricing subscribes to the catalog. Only offline reconstruction interprets
//! the receipt stream. A socket reply is provisional until its exact prefix
//! matches the independently applied evidence, including sparse tails.

use desk::catalog::{read_frame, write_frame, Documents};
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
    /// A valuation asking for a proof fixes its ledger cut until it knows
    /// the actual reply frontier. Then join exactly through that frontier.
    /// A proof behind the current cut still has to pass Subscription::ready.
    pub(super) fn valuation_limit(&self, cut: u64, published: u64) -> u64 {
        let Self::Catalog(subscription) = self else { return published };
        match &subscription.stage {
            Stage::Receiving => cut,
            Stage::Pairing(root) => published.min(cut.max(root.cursor().next)),
            Stage::Detached | Stage::Verified(_) => published,
        }
    }

    /// Stop at the first real dependency not covered by the last answer.
    /// Outstanding replies carry their own bound in valuation_limit.
    pub(super) fn needs_update(&self, required: u64) -> bool {
        matches!(self, Self::Catalog(subscription)
            if matches!(&subscription.stage, Stage::Verified(root) if root.cursor().next < required))
    }

    pub(super) fn reconstruct(documents: &Documents, bodies: reading::corpus::Bodies) -> Result<Self, String> {
        Ok(Self::Reconstruct {
            reader: Box::new(documents.reader(bodies)?),
            projection: None,
        })
    }

    pub(super) fn document_pin(&self) -> Option<[u8; 32]> {
        match self {
            Self::Reconstruct { reader, .. } => reader.document_pin(),
            Self::Catalog(subscription) => subscription.document_pin,
        }
    }

    /// The attachment belongs to the very edition selected for this
    /// subscription. Never reopen a manifest between these two operations.
    pub(super) fn catalog_epoch(&self) -> Result<[u8; 32], String> {
        match self {
            Self::Catalog(subscription) => Ok(subscription.epoch),
            Self::Reconstruct { .. } => Err("live attachment requires a catalog subscription".into()),
        }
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
    epoch: [u8; 32],
    document_pin: Option<[u8; 32]>,
    request: SyncSender<(u64, Option<Snapshot>)>,
    response: Receiver<Snapshot>,
    stage: Stage,
    // The latest witness plus the suffix needed by the one in-flight
    // publication. Release that suffix as soon as its prefix is verified.
    links: VecDeque<(u64, [u8; 32])>,
}

impl Subscription {
    fn open(tape: &Path) -> Result<Self, String> {
        let documents = Documents::at(tape)?;
        let epoch = documents.epoch(tape)?;
        let path = tape.join("catalog");
        let (request, work) = mpsc::sync_channel::<(u64, Option<Snapshot>)>(1);
        let (result, response) = mpsc::sync_channel(1);
        std::thread::Builder::new()
            .name("semantic-reader".into())
            .spawn(move || {
                let mut stream = None;
                while let Ok((mut at_least, mut prior)) = work.recv() {
                    let mut retry = Duration::from_millis(1);
                    loop {
                        let candidate = receive(&path, &mut stream, epoch, at_least, &mut prior);
                        match candidate {
                            Ok(next) => {
                                if result.send(next).is_err() {
                                    return;
                                }
                                break;
                            }
                            Err(why) => {
                                // Transport failure preserves the verified parent.
                                // A new publisher can explicitly reject its generation.
                                stream = None;
                                eprintln!("decide: catalog reattachment: {why}");
                                match work.recv_timeout(retry) {
                                    Err(mpsc::RecvTimeoutError::Disconnected) => return,
                                    Err(mpsc::RecvTimeoutError::Timeout) => {}
                                    Ok(newer) => (at_least, prior) = newer,
                                }
                                retry = (retry * 2).min(Duration::from_secs(1));
                            }
                        }
                    }
                }
            })
            .map_err(|e| format!("start semantic reader: {e}"))?;
        Ok(Self { epoch, document_pin: documents.digest(), request, response, stage: Stage::Detached, links: VecDeque::new() })
    }

    pub(super) fn observe(&mut self, next: u64, chain: [u8; 32]) {
        if matches!(self.stage, Stage::Detached | Stage::Verified(_)) {
            self.links.clear();
        }
        self.links.push_back((next, chain));
    }

    fn retain_latest(&mut self) {
        if self.links.len() > 1 {
            let latest = self.links.pop_back();
            self.links = latest.into_iter().collect();
        }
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
            Stage::Pairing(root) => {
                if !self.pair(root.cursor())? {
                    return Err("catalog prefix predates requested witness".into());
                }
                self.retain_latest();
                if root.cursor().next >= required {
                    self.stage = Stage::Verified(root);
                    return Ok(true);
                }
                // A later change arrived during decode. Reuse the verified
                // parent for FactorsSince, never for a stale valuation.
                Some(root)
            }
            Stage::Verified(root) => Some(root),
            Stage::Detached => None,
            Stage::Receiving => return Err("concurrent semantic requests".into()),
        };
        // The publisher can be rebuilding a much older prefix. Wait once
        // for the needed change and a prefix we can actually pair. Do not
        // move this target on unrelated market traffic during the request.
        let oldest = self.links.front().ok_or("missing catalog chain witness")?.0;
        let at_least = required.max(oldest);
        self.request.try_send((at_least, prior)).map_err(|_| "semantic reader unavailable")?;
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
    at_least: u64,
    prior: &mut Option<Snapshot>,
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
            // The dedicated reader can be parked on a future prefix during
            // cold recovery. A live publisher answers once it reaches that
            // bound. Losing the socket still interrupts the read immediately.
            stream.set_read_timeout(None).map_err(|e| e.to_string())?;
            connection.insert(stream)
        }
    };
    let request = match prior.as_ref() {
        None => CatalogRequest::Factors { claims: Vec::new(), at_least },
        Some(root) => CatalogRequest::FactorsSince { from: root.cursor(), at_least },
    };
    let mut encoded = Vec::new();
    request.encode(&mut encoded);
    write_frame(stream, &encoded).map_err(|e| e.to_string())?;
    let reply = frame::<CatalogReply>(stream)?;
    match (prior.take(), &reply) {
        (_, CatalogReply::Lowered { cursor, .. } | CatalogReply::Changes { to: cursor, .. })
            if cursor.next < request.at_least() =>
        {
            Err("catalog reply short of requested coverage".into())
        }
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
    let catalog = intake::ops::plane_ring(ring, intake::Plane::Catalog);
    let mut prefix = Follower::attach(&catalog, Replica::new_for(Some(intake::Plane::Catalog), Some(blobs.clone()))).map_err(|e| e.to_string())?;
    let mut book = Book::open(tape, desk::tape_bodies(blobs))?;
    let final_cut = tally.cut;
    assert!(tally.semantic_next > 1);
    // Ask at the opening receipt. The rest of the recorded evidence
    // overtakes its reply while it is in flight.
    let Meaning::Catalog(subscription) = &mut tally.meaning else {
        return Err("expected a live subscription".into());
    };
    let latest = *subscription.links.back().ok_or("missing final witness")?;
    let Followed::Step(first) = prefix.poll().map_err(|e| format!("{e:?}"))? else {
        return Err("missing first catalog fixture receipt".into());
    };
    book.one.apply_transition(prefix.view(), &first.outcome.events)?;
    subscription.observe(1, first.chain);
    assert!(!subscription.ready(1, 1)?);
    subscription.observe(latest.0, latest.1);
    assert_eq!(tally.meaning.valuation_limit(1, final_cut), 1);
    let (mut stream, _) = socket.accept().map_err(|e| e.to_string())?;
    stream.set_read_timeout(Some(Duration::from_secs(10))).map_err(|e| e.to_string())?;
    let mut bytes = Vec::new();
    catalog_forms().encode(&mut bytes);
    write_frame(&mut stream, &bytes).map_err(|e| e.to_string())?;
    for through in [1, final_cut] {
        let request = frame::<CatalogRequest>(&mut stream)?;
        assert_eq!(request.at_least(), through);
        assert_eq!(matches!(request, CatalogRequest::FactorsSince { .. }), through == final_cut);
        while prefix.covered() < through {
            match prefix.poll().map_err(|e| format!("{e:?}"))? {
                Followed::Step(applied) => book.one.apply_transition(prefix.view(), &applied.outcome.events)?,
                Followed::Level if prefix.covered() >= through => break,
                Followed::Level | Followed::Gap { .. } => return Err("missing catalog fixture receipt".into()),
            }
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
        if through == 1 {
            let cursor = candidate.cursor();
            let witnesses = subscription.links.clone();
            // A long decode must never dislodge its recorded anchor.
            for offset in 1..=65_537 {
                subscription.observe(final_cut + offset, latest.1);
            }
            assert!(subscription.pair(cursor)?);
            assert!(subscription.pair(forged).is_err());
            subscription.links = witnesses;
        }
        // New arrivals never move an outstanding pairing past its reply.
        let bound = tally.meaning.valuation_limit(1, final_cut + 1);
        assert_eq!(bound, through);
        // Poll to establish the last missing receipt. Once established,
        // leave a later overrun for the next decision even if the reply
        // arrived while the ring was being overwritten.
        assert!(super::needs_ledger_poll(bound, final_cut + 1, through - 1));
        assert!(!super::needs_ledger_poll(bound, final_cut + 1, through));
        assert!(super::needs_ledger_poll(bound, through, through));
        assert_eq!(tally.semantics_ready(final_cut)?, through == final_cut);
        if through == 1 {
            assert!(tally.borrow_evidence(None).is_err());
        }
    }
    let (projection, census) = tally.meaning.read(tally.semantic_next)?;
    assert!(census == book.one.decision_census());
    assert!(reading::semantic::wire::relation_bytes(projection.snapshot())
        == reading::semantic::wire::relation_bytes(&book.one.lowered()?));
    assert!(tally.semantics_ready(final_cut)?);
    assert_eq!(tally.meaning.valuation_limit(final_cut, final_cut + 1), final_cut + 1);
    // Challenge the authenticated reply with the same sparse coverage
    // but only the opening clock witnessed. A private crossing cannot be
    // discharged by further custody activity, or by the old reply.
    let heads = tally.heads.ok_or("missing split fixture heads")?;
    let required = tally.semantic_next;
    let mut tail = heads;
    tail.catalog = intake::bus::join::Head { next: 1, chain: first.chain };
    tally.heads = Some(tail);
    assert!(!tally.semantics_ready(final_cut)?);
    assert!(tally.borrow_evidence(None).is_err());
    assert!(tally.evidence().is_err());
    tally.observe_heads(tail);
    assert_eq!(tally.semantic_next, required);
    assert!(!tally.semantics_ready(final_cut)?);
    tally.observe_heads(heads);
    assert_eq!(tally.semantic_next, heads.catalog.next);
    assert!(tally.semantics_ready(final_cut)?);
    tally.semantic_next = required;
    Ok(())
}
