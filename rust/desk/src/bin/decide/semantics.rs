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

    /// Whether a catalog request is in flight and `valuation_limit` is intentionally holding
    /// the ledger cut until its reply arrives.
    pub(super) fn awaiting_catalog(&self) -> bool {
        matches!(self, Self::Catalog(subscription) if matches!(subscription.stage, Stage::Receiving))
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
    // Nonzero while an in-flight request predates a jump: any reply whose cursor
    // precedes this floor is superseded and discarded rather than paired.
    stale_before: u64,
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
        Ok(Self {
            epoch,
            document_pin: documents.digest(),
            request,
            response,
            stage: Stage::Detached,
            links: VecDeque::new(),
            stale_before: 0,
        })
    }

    pub(super) fn observe(&mut self, next: u64, chain: [u8; 32]) {
        if matches!(self.stage, Stage::Detached | Stage::Verified(_)) {
            self.links.clear();
        }
        self.links.push_back((next, chain));
    }

    /// Replace the witness table after `decide` jumps across unfollowed receipts. Any in-flight
    /// or awaiting reply predating the new opened prefix is superseded instead of paired against
    /// a discontinuous pre-jump link.
    pub(super) fn jumped(&mut self, links: &[(u64, [u8; 32])], to: u64, chain: [u8; 32]) {
        self.links.clear();
        self.links.extend(links.iter().copied());
        if self.links.back().is_none_or(|&(next, _)| next < to) {
            self.links.push_back((to, chain));
        }
        let first = match self.links.front() {
            Some(&(next, _)) => next,
            None => to,
        };
        match &self.stage {
            Stage::Receiving => {
                self.stale_before = self.stale_before.max(first);
            }
            Stage::Pairing(root) if root.cursor().next < first => {
                self.stage = Stage::Detached;
                self.stale_before = 0;
            }
            Stage::Pairing(_) | Stage::Detached | Stage::Verified(_) => {
                self.stale_before = 0;
            }
        }
    }

    fn retain_latest(&mut self) {
        if self.links.len() > 1 {
            let latest = self.links.pop_back();
            self.links = latest.into_iter().collect();
        }
    }

    /// The verified publication covering `required`: the receipt it is next to take, and its
    /// census.
    pub(super) fn verified_census(&self, required: u64) -> Option<(u64, &DecisionCensus)> {
        self.verified(required).map(|root| (root.cursor().next, root.decision_census()))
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
            Stage::Pairing(root) if root.cursor().next < self.stale_before => {
                self.stale_before = 0;
                None
            }
            Stage::Pairing(root) => {
                self.stale_before = 0;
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

#[cfg(test)]
mod tests {
    use super::*;
    use reading::semantic::wire;

    fn snapshot_at(epoch: [u8; 32], next: u64, chain: [u8; 32]) -> Snapshot {
        let mut one = SystemOne::new("test").expect("empty system one");
        let lowered = one.lowered().expect("empty lowered relation");
        let form = wire::form();
        let census = wire::census_bytes(one.decision_census());
        let relation = wire::relation_bytes(&lowered);
        let cursor = SemanticCursor {
            epoch,
            next,
            chain,
            revision: 1,
            continuation: [0; 32],
        };
        let reply = CatalogReply::Lowered {
            cursor,
            complete: true,
            digest: wire::publication_digest(None, &cursor, true, &form, &census, &[], &relation),
            form,
            census,
            relation,
        };
        Box::new(Subscriber::attach(&reply, epoch, next, chain).expect("valid snapshot"))
    }

    #[test]
    fn jumped_subscription_discards_stale_pre_jump_reply_and_keeps_post_jump_checks_strict() {
        let epoch = [7; 32];
        let (req_tx, req_rx) = mpsc::sync_channel(2);
        let (res_tx, res_rx) = mpsc::sync_channel(2);
        let mut sub = Subscription {
            epoch,
            document_pin: None,
            request: req_tx,
            response: res_rx,
            stage: Stage::Detached,
            links: VecDeque::new(),
            stale_before: 0,
        };

        // 1. Before jump: observe 100 and start an in-flight catalog request at 100.
        assert!(!matches!(sub.stage, Stage::Receiving));
        sub.observe(100, [0x10; 32]);
        assert!(!sub.ready(100, 100).expect("issue pre-jump request"));
        assert!(matches!(sub.stage, Stage::Receiving));
        assert_eq!(req_rx.try_recv().expect("pre-jump request").0, 100);

        // 2. Jump directly across 100..1271 while the 100 request is still in flight.
        let post_links = [(1200, [0x20; 32]), (1271, [0x21; 32])];
        sub.jumped(&post_links, 1271, [0x21; 32]);

        // 3. Stale pre-jump reply at 251 (with its own historical chain) arrives: must NOT fail
        // with "catalog disagrees with receipt chain at 251", must discard and re-request at 1271.
        res_tx.send(snapshot_at(epoch, 251, [0x99; 32])).expect("deliver stale reply");
        assert!(!sub.ready(1271, 1271).expect("discard stale pre-jump reply"));
        let (at_least, prior) = req_rx.try_recv().expect("post-jump request");
        assert_eq!(at_least, 1271);
        assert!(prior.is_none(), "discarded pre-jump reply must not become a verified parent");

        // 4. Adversarial: a reply at 1271 with a forged chain MUST still fail closed.
        res_tx.send(snapshot_at(epoch, 1271, [0xFF; 32])).expect("deliver forged reply");
        let forged = sub.ready(1271, 1271).expect_err("forged post-jump chain must fail");
        assert!(forged == "catalog disagrees with receipt chain at 1271", "unexpected: {forged}");

        // 5. Re-issue after resetting to Detached and deliver an authentic post-jump reply: succeeds.
        assert!(!sub.ready(1271, 1271).expect("re-issue after forged rejection"));
        assert_eq!(req_rx.try_recv().expect("re-issued request").0, 1271);
        res_tx.send(snapshot_at(epoch, 1271, [0x21; 32])).expect("deliver valid post-jump reply");
        assert!(sub.ready(1271, 1271).expect("authentic post-jump reply verifies"));
        assert!(!matches!(sub.stage, Stage::Receiving));

        // 6. Adversarial: without a jump (stale_before == 0), a reply predating links[0] fails closed.
        sub.stage = Stage::Pairing(snapshot_at(epoch, 1100, [0x15; 32]));
        let predates = sub.ready(1271, 1271).expect_err("unexplained old prefix must fail");
        assert!(predates == "catalog prefix predates requested witness", "unexpected: {predates}");
    }
}
