//! A decision reads the union of two sparse publications. Each writer owns its own order,
//! checkpoint and digest. A later record or an idle coverage fence on the other ring proves
//! that a singleton has no simultaneous step. Nothing in either publisher waits for this join.

use super::{Applied, Followed, Published, Step, Stopped};
use crate::{ops, Fold, Plane};
use std::borrow::Cow;
use std::collections::VecDeque;
use std::io;
use std::path::{Path, PathBuf};
use tape::blob::BlobStore;
use tape::record::Envelope;
use tape::sha256::Sha256;
use view::{Folded, Op, View};

/// The exclusive position of the last actual step (not the end of a sparse suffix).
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Head {
    pub next: u64,
    pub chain: [u8; 32],
}

impl Head {
    fn of(row: &Published) -> Head {
        Head {
            next: row.step.cut() + 1,
            chain: row.chain,
        }
    }
}

/// Both authenticated predecessors at one decision. Their positions can differ.
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Heads {
    pub catalog: Head,
    pub custody: Head,
}

impl Heads {
    pub fn next(self) -> u64 {
        self.catalog.next.max(self.custody.next)
    }

    /// The decision reference has one fixed-width digest. The domain, plane order and both
    /// positions make this commitment distinct from either individual publisher's digest.
    pub fn chain(self) -> [u8; 32] {
        if self == Self::default() {
            return [0; 32];
        }
        let mut digest = Sha256::new();
        digest.update(b"semarb/decision/catalog+custody/1");
        for head in [self.catalog, self.custody] {
            digest.update(&head.next.to_le_bytes());
            digest.update(&head.chain);
        }
        digest.finalize()
    }
}

fn invalid(reason: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, reason.into())
}

/// One or two independently verified steps of the same receipt. The catalog is authoritative
/// for the full public event list. Custody can project out unheld terms, and only custody
/// restates a pin's terms. Neither a private effect nor a conflicting pin may vanish at a join.
pub struct Rows {
    pub catalog: Option<Published>,
    pub custody: Option<Published>,
}

impl Rows {
    pub fn at(&self) -> io::Result<u64> {
        match (&self.catalog, &self.custody) {
            (Some(a), Some(b)) if a.step.cut() != b.step.cut() => {
                Err(invalid("different receipt numbers"))
            }
            (Some(row), _) | (None, Some(row)) => Ok(row.step.cut()),
            (None, None) => Err(invalid("empty publication")),
        }
    }

    pub fn step(&self) -> io::Result<Cow<'_, Step>> {
        match (&self.catalog, &self.custody) {
            (Some(a), Some(b)) => common(&a.step, &b.step),
            (Some(row), None) | (None, Some(row)) => {
                if row
                    .step
                    .transition
                    .ops
                    .iter()
                    .any(|op| matches!(op, Op::PinListing { .. } | Op::CatalogRetention { .. }))
                {
                    return Err(invalid("custody pin missing from one publication"));
                }
                Ok(Cow::Borrowed(&row.step))
            }
            (None, None) => Err(invalid("empty publication")),
        }
    }

    pub fn advance(&self, mut heads: Heads) -> io::Result<Heads> {
        if self.at()? < heads.next() {
            return Err(invalid("publication precedes the joined cursor"));
        }
        if let Some(row) = &self.catalog {
            heads.catalog = Head::of(row);
        }
        if let Some(row) = &self.custody {
            heads.custody = Head::of(row);
        }
        Ok(heads)
    }
}

fn common<'a>(catalog: &'a Step, custody: &Step) -> io::Result<Cow<'a, Step>> {
    let at = catalog.cut();
    if at != custody.cut()
        || catalog.receipt != custody.receipt
        || catalog.transition.stamp != custody.transition.stamp
        || catalog.trade != custody.trade
        || catalog.reportable != custody.reportable
        || catalog.bulletins != custody.bulletins
        || catalog.latency != custody.latency
        || catalog.routes != custody.routes
        || catalog.forecast_receipt != custody.forecast_receipt
        || catalog.stated_by != custody.stated_by
        || catalog.public != custody.public
        || catalog.requests != custody.requests
        || catalog.decode_error != custody.decode_error
    {
        return Err(invalid(format!("publication metadata differs at {at}")));
    }
    let held = |op: &&Op| matches!(op, Op::PinListing { .. } | Op::CatalogRetention { .. });
    let a = &catalog.transition.ops;
    let b = &custody.transition.ops;
    if !a.iter().filter(held).eq(b.iter().filter(held)) {
        return Err(invalid(format!("conflicting custody pin at {at}")));
    }
    let mut rest = b.as_slice();
    if let Some((position, pin)) = a.iter().enumerate().find_map(|(n, op)| {
        let Op::PinListing {
            held: Some(pin), ..
        } = op
        else {
            return None;
        };
        Some((n, pin))
    }) {
        // The marks match byte for byte. Only custody installs the terms after them. Consume
        // exactly that expansion and retain posting facts compiled from it on this receipt.
        let marks = position
            + a[position..]
                .iter()
                .take_while(|op| matches!(op, Op::PinListing { .. }))
                .count();
        let len = usize::try_from(pin.terms_count).map_err(|_| invalid("pin length overflow"))?;
        let end = marks
            .checked_add(len)
            .ok_or_else(|| invalid("pin expansion overflow"))?;
        let terms = b
            .get(marks..end)
            .ok_or_else(|| invalid("incomplete custody pin expansion"))?;
        if b.get(..marks) != a.get(..marks)
            || terms.iter().any(|op| {
                !matches!(
                    op,
                    Op::Apply {
                        sequenced: false,
                        sending_wall_ns: None,
                        ..
                    }
                )
            })
            || view::custody::Pinned::digest_terms(terms.iter().filter_map(Op::event))
                != pin.terms_digest
        {
            return Err(invalid(format!("conflicting custody terms at {at}")));
        }
        rest = &b[end..];
    } else if a == b {
        return Ok(Cow::Borrowed(catalog));
    }
    // Shared governing evidence may compile private posting inputs. Such a fact belongs
    // to custody alone. All other nonempty operations must occur in catalog order.
    let mut joined = Cow::Borrowed(catalog);
    let mut public = a.iter();
    for op in rest {
        if matches!(op, Op::Advance) {
            continue;
        }
        if matches!(
            op,
            Op::HistoryCoverage { .. }
                | Op::Apply {
                    event: view::Event::AccountEvidence { .. }
                        | view::Event::PositionEvidence { .. },
                    ..
                }
        ) {
            joined.to_mut().transition.ops.push(op.clone());
        } else if !public.any(|kept| op == kept) {
            return Err(invalid(format!(
                "custody effect missing from catalog step at {at}"
            )));
        }
    }
    Ok(joined)
}

/// The exact two publishers used by replay, gap repair and the independent decision audit.
/// A pure market receipt advances both read frontiers without changing either head.
pub struct Publishers {
    pub catalog: super::Publisher,
    pub custody: super::Publisher,
    heads: Heads,
}

impl Publishers {
    pub fn new(blobs: BlobStore) -> Self {
        Self {
            catalog: super::Publisher::new(
                Fold::exact_with_blob_store(blobs.clone()).for_plane(Plane::Catalog),
            ),
            custody: super::Publisher::new(
                Fold::custody_with_blob_store(blobs).for_plane(Plane::Custody),
            ),
            heads: Heads::default(),
        }
    }

    pub fn heads(&self) -> Heads {
        self.heads
    }

    pub fn chain(&self) -> [u8; 32] {
        self.heads.chain()
    }

    pub fn taken(&self) -> u64 {
        self.catalog.taken().min(self.custody.taken())
    }

    pub fn ring(&mut self, path: &Path, capacity: u64, writer: u64, first: u64) -> io::Result<()> {
        self.catalog.ring(
            &ops::plane_ring(path, Plane::Catalog),
            capacity,
            writer,
            first,
        )?;
        self.custody.ring(
            &ops::plane_ring(path, Plane::Custody),
            capacity,
            writer,
            first,
        )
    }

    pub fn take(&mut self, env: &Envelope) -> io::Result<Option<Rows>> {
        let catalog = self.catalog.take(env)?.map(super::Arc::unwrap_or_clone);
        let custody = self.custody.take(env)?.map(super::Arc::unwrap_or_clone);
        if catalog.is_none() && custody.is_none() {
            return Ok(None);
        }
        let rows = Rows { catalog, custody };
        self.heads = rows.advance(self.heads)?;
        Ok(Some(rows))
    }
}

/// Catalog statements often arrive on the tape after newer public receipts. The cache is only
/// an acceleration. A statement outside it must still prove its prefix from recorded steps.
struct Witnesses {
    plane: Plane,
    tape: PathBuf,
    links: VecDeque<Head>,
}

impl Witnesses {
    fn new(tape: &Path, plane: Plane, last: Head) -> Self {
        Self {
            plane,
            tape: tape.to_owned(),
            links: VecDeque::from([last]),
        }
    }

    fn note(&mut self, head: Head) {
        // classified(estimated_band): a 2.5 MiB recent suffix per plane, independent of tape length
        const RECENT: usize = 65_536;
        if self.links.len() == RECENT {
            self.links.pop_front();
        }
        self.links.push_back(head);
    }

    fn chain_at(&self, at: u64) -> io::Result<[u8; 32]> {
        let after = self.links.partition_point(|head| head.next <= at);
        if after > 0 {
            return Ok(self.links[after - 1].chain);
        }
        // A late pin after reattachment can precede the in-memory suffix. Replay the one
        // catalog prefix from its own checkpoint (or inception) and link to the oldest
        // known successor. A missing receipt, early end or foreign history cannot certify it.
        let anchor = self
            .links
            .front()
            .ok_or_else(|| invalid("no publisher anchor"))?;
        let dir = ops::plane_dir(&self.tape, &ops::identity(), self.plane);
        let mut tape = tape::store::TapeReader::open(&self.tape)?;
        let checkpoint = if dir.is_dir() && at != 0 {
            ops::resume_at(&dir, Some(tape.blob_store()), at - 1)
                .map_err(|e| invalid(format!("pin checkpoint: {e:?}")))?
        } else {
            None
        };
        let mut publisher = if let Some(resumed) = checkpoint {
            let publisher = resumed.publisher;
            if publisher.fold().plane() != Some(self.plane) || publisher.taken() > at {
                return Err(invalid("checkpoint covers another publication prefix"));
            }
            tape =
                tape::store::TapeReader::open_at(&self.tape, tape::record::Seq(publisher.taken()))?;
            publisher
        } else {
            let fold = match self.plane {
                Plane::Catalog => Fold::exact_with_blob_store(tape.blob_store()),
                Plane::Custody => Fold::custody_with_blob_store(tape.blob_store()),
                Plane::Market => return Err(invalid("market has a distinct cursor")),
            };
            super::Publisher::new(fold.for_plane(self.plane))
        };
        let mut chain = publisher.chain();
        for cut in publisher.taken()..anchor.next {
            let env = tape
                .read_next()?
                .ok_or_else(|| invalid(format!("missing publication receipt {cut}")))?;
            if env.seq.0 != cut {
                return Err(invalid(format!("publication history gap at {cut}")));
            }
            publisher.take(&env)?;
            if cut + 1 == at {
                chain = publisher.chain();
            }
        }
        if publisher.chain() != anchor.chain {
            return Err(invalid("archive differs at publication witness"));
        }
        Ok(chain)
    }
}

/// The only materialized decision state. The ring readers below retain cursors and at most
/// one unapplied record per plane. They never construct additional account or catalog views.
pub struct Replica {
    state: super::Replica,
    heads: Heads,
    catalog: Witnesses,
    custody: Witnesses,
    // A causal observer may fill each sparse receipt in tape order. It
    // consumes the last exact stamp once, even for an empty supplement.
    observed: Option<u64>,
    joined_stamp: Option<view::Stamp>,
}

impl Replica {
    pub fn new(tape: &Path, blobs: BlobStore) -> Self {
        Self::at(
            tape,
            Folded {
                view: View::catalog(),
                market: view::Market::default(),
            },
            blobs,
            Heads::default(),
        )
    }

    pub fn at(tape: &Path, folded: Folded, blobs: BlobStore, heads: Heads) -> Self {
        Self {
            state: super::Replica::at(folded, Some(blobs), heads.next(), heads.chain()),
            heads,
            catalog: Witnesses::new(tape, Plane::Catalog, heads.catalog),
            custody: Witnesses::new(tape, Plane::Custody, heads.custody),
            observed: None,
            joined_stamp: None,
        }
    }

    pub fn heads(&self) -> Heads {
        self.heads
    }

    pub fn next(&self) -> u64 {
        self.heads.next()
    }

    pub fn chain(&self) -> Option<[u8; 32]> {
        self.state.chain()
    }

    pub fn folded(&self) -> &Folded {
        self.state.folded()
    }

    pub fn view(&self) -> &View {
        self.state.view()
    }

    pub fn into_folded(self) -> Folded {
        self.state.into_folded()
    }

    /// Complete the next receipt after both publication histories have
    /// proved exclusive coverage through `covered`. This reader starts at
    /// genesis. An exact step already includes its series and clock.
    /// Neither sparse observations nor additional books move either head.
    pub fn apply_market(&mut self, transition: &view::Transition, covered: u64) -> io::Result<()> {
        let view::Transition { cut, stamp, ops } = transition;
        let next = cut.checked_add(1).ok_or_else(|| invalid("market cut overflow"))?;
        let mixed = self.next() == next;
        let contiguous = match self.observed {
            None => *cut == 0,
            Some(position) => position == *cut,
        };
        if !contiguous || next > covered
            || self.next() > next || self.view().cut_u64() != if mixed { next } else { *cut }
            || mixed && self.joined_stamp != Some(*stamp)
        {
            return Err(invalid(format!("unpaired market receipt at {cut}")));
        }
        if !ops.iter().all(|op| op.is_market() || !mixed && matches!(
            op, Op::Advance | Op::Apply { event: view::Event::StreamTick { .. }, .. }
        )) {
            return Err(invalid(format!("non-market supplement at {cut}")));
        }
        if !mixed {
            self.state.folded.view.advance(*cut, *stamp);
        }
        self.state.folded.apply_transition(transition);
        self.observed = Some(next);
        self.joined_stamp = None;
        Ok(())
    }

    pub fn apply(&mut self, rows: &Rows) -> io::Result<Applied> {
        let heads = rows.advance(self.heads)?;
        let step = rows.step()?;
        if self.observed.is_some_and(|next| next != step.cut() || self.joined_stamp.is_some()) {
            return Err(invalid(format!("missing market receipt before {}", step.cut())));
        }
        for op in &step.transition.ops {
            if let Op::CatalogRetention { proof } = op {
                self.view()
                    .check_retention(step.cut(), proof)
                    .map_err(invalid)?;
                self.view().check_issued(proof).map_err(invalid)?;
                if proof.custody_chain != self.custody.chain_at(proof.custody_cut)? {
                    return Err(invalid("unlinked retirement certificate"));
                }
            }
            if let Op::PinListing {
                agreement,
                held: Some(pin),
            } = op
            {
                if &pin.listing != agreement
                    || pin.catalog_cut > step.cut()
                    || self.catalog.chain_at(pin.catalog_cut)? != pin.catalog_chain
                {
                    return Err(invalid(format!(
                        "unlinked custody pin at receipt {}",
                        step.cut()
                    )));
                }
            }
        }
        if rows.catalog.as_ref().is_none_or(|row| {
            matches!(step, Cow::Owned(_))
                && !row
                    .step
                    .transition
                    .ops
                    .iter()
                    .any(|op| matches!(op, Op::Apply { .. } | Op::CatalogRetention { .. }))
        }) {
            self.state.folded.view.custody_receipt(step.cut());
        }
        let outcome = self
            .state
            .apply(&step)
            .map_err(|e| invalid(format!("decision replica: {e:?}")))?;
        let chain = heads.chain();
        if rows.catalog.is_some() {
            self.catalog.note(heads.catalog);
        }
        if rows.custody.is_some() {
            self.custody.note(heads.custody);
        }
        self.heads = heads;
        self.joined_stamp = Some(step.transition.stamp);
        self.state.linked(chain);
        Ok(Applied {
            receipt: step.receipt.clone(),
            outcome,
            chain,
        })
    }
}

struct Side {
    follower: Box<super::Follower>,
    pending: Option<Published>,
    // An attachment in an idle, already rotated ring cannot vouch for earlier receipts.
    proved: u64,
}

impl Side {
    fn open(path: &Path, plane: Plane, at: u64, head: Head) -> io::Result<Self> {
        let mut cursor = super::Replica::new_for(Some(plane), None);
        cursor.next = at;
        cursor.linked(head.chain);
        let ring = ops::plane_ring(path, plane);
        let follower = super::Follower::attach(&ring, cursor)?;
        if follower.plane() != Some(plane) || follower.full_observations() {
            return Err(invalid(format!(
                "expected {plane:?} steps on {}",
                ring.display()
            )));
        }
        Ok(Self {
            follower: Box::new(follower),
            pending: None,
            proved: at,
        })
    }

    fn peek(&mut self) -> Result<Followed<()>, Stopped> {
        if self.pending.is_some() {
            return Ok(Followed::Step(()));
        }
        match self.follower.step(false, |cursor, step, chain| {
            cursor.next = step.cut() + 1;
            Ok(Published { step, chain })
        })? {
            Followed::Step(row) => {
                self.proved = row.step.cut() + 1;
                self.pending = Some(row);
                Ok(Followed::Step(()))
            }
            Followed::Gap { from, to } => Ok(Followed::Gap { from, to }),
            Followed::Level => {
                let to = self.follower.resumes_at();
                if to > self.proved {
                    return Ok(Followed::Gap {
                        from: self.proved,
                        to,
                    });
                }
                self.proved = self.proved.max(self.follower.ring.covered());
                Ok(Followed::Level)
            }
        }
    }

    /// Exclusive coverage before the next unapplied step.
    fn through(&self) -> u64 {
        match &self.pending {
            Some(row) => row.step.cut(),
            None => self.proved,
        }
    }

    fn at(&self) -> Option<u64> {
        self.pending.as_ref().map(|row| row.step.cut())
    }

    fn take(&mut self, at: u64) -> Option<Published> {
        self.pending.take_if(|row| row.step.cut() == at)
    }

    fn check_resume(&self, through: u64, head: Head, proof: &Witnesses) -> Result<(), Stopped> {
        let at = self.follower.resumes_at();
        if self.pending.is_some() && at > through {
            return Err(Stopped::Gapped {
                from: through,
                to: at,
            });
        }
        // Repair to the farther cursor can go past a step already observed on
        // the other ring. Check that earlier link too, before dropping either
        // lookahead. The latest hash alone does not check what this reader saw.
        if let Some(seen) = self.follower.chain {
            if at > head.next || proof.chain_at(at).map_err(Stopped::Ring)? != seen {
                return Err(Stopped::Joined { cut: at });
            }
        }
        Ok(())
    }

    fn resume(&mut self, through: u64, head: Head) {
        self.pending = None;
        self.proved = through;
        let mut cursor = super::Replica::new(None);
        cursor.next = through;
        cursor.linked(head.chain);
        self.follower.resume(cursor);
    }
}

/// A cursor on the two verified rings. Readers of just one plane use [super::Follower].
pub struct Follower {
    catalog: Side,
    custody: Side,
    replica: Option<Box<Replica>>,
}

impl Follower {
    pub fn attach(path: &Path, replica: Replica) -> io::Result<Self> {
        let catalog = Side::open(path, Plane::Catalog, replica.next(), replica.heads.catalog)?;
        let custody = Side::open(path, Plane::Custody, replica.next(), replica.heads.custody)?;
        if catalog.follower.writer() != custody.follower.writer() {
            return Err(invalid("catalog and custody rings are from different runs"));
        }
        Ok(Self {
            catalog,
            custody,
            replica: Some(Box::new(replica)),
        })
    }

    fn state(&self) -> &Replica {
        self.replica
            .as_deref()
            .expect("joined state is installed outside repair")
    }

    pub fn writer(&self) -> u64 {
        self.catalog.follower.writer()
    }

    pub fn heads(&self) -> Heads {
        self.state().heads
    }

    pub fn chain(&self) -> Option<[u8; 32]> {
        self.replica.as_ref().and_then(|r| r.chain())
    }

    pub fn covered(&self) -> u64 {
        self.catalog.through().min(self.custody.through())
    }

    pub fn published(&self) -> u64 {
        self.catalog
            .follower
            .published()
            .max(self.custody.follower.published())
    }

    pub fn full_observations(&self) -> bool {
        false
    }

    pub fn view(&self) -> &View {
        self.state().view()
    }

    pub fn folded(&self) -> &Folded {
        self.state().folded()
    }

    pub fn market_mut(&mut self) -> &mut view::Market {
        self.market_parts().1
    }

    /// Score the path at the current verified terms while installing just
    /// the latest displayed books. No snapshot of either ledger is needed.
    pub fn market_parts(&mut self) -> (&View, &mut view::Market) {
        let folded = &mut self.replica.as_mut().expect("outside repair").state.folded;
        (&folded.view, &mut folded.market)
    }

    pub fn resumes_at(&self) -> u64 {
        let ring = self
            .catalog
            .follower
            .resumes_at()
            .max(self.custody.follower.resumes_at());
        match self.replica.as_ref() {
            Some(state) => ring.max(state.next()),
            None => ring,
        }
    }

    /// Complete one market receipt only once both rings prove it.
    pub fn apply_market(&mut self, transition: &view::Transition) -> io::Result<()> {
        let covered = self.covered();
        self.replica.as_mut().ok_or_else(|| invalid("market during repair"))?
            .apply_market(transition, covered)
    }

    pub fn take_replica(&mut self) -> Replica {
        *self.replica.take().expect("one recovery at a time")
    }

    pub fn resume(&mut self, replica: Replica, through: u64) -> Result<(), Stopped> {
        if replica.next() > through || replica.chain() != Some(replica.heads.chain())
            || replica.observed.is_some_and(|next| next != through || replica.joined_stamp.is_some())
        {
            return Err(Stopped::Joined { cut: through });
        }
        self.catalog
            .check_resume(through, replica.heads.catalog, &replica.catalog)?;
        self.custody
            .check_resume(through, replica.heads.custody, &replica.custody)?;
        self.catalog.resume(through, replica.heads.catalog);
        self.custody.resume(through, replica.heads.custody);
        self.replica = Some(Box::new(replica));
        Ok(())
    }

    /// Fill both lookaheads even if the economic reader has reached its budget. This lets
    /// a catalog reply advance through market-only receipts without consuming a future step.
    pub fn poll_through(&mut self, through: u64) -> Result<Followed, Stopped> {
        let Some(replica) = self.replica.as_mut() else {
            return Err(Stopped::Gapped {
                from: 0,
                to: self.resumes_at(),
            });
        };
        if matches!(self.catalog.peek()?, Followed::Gap { .. })
            || matches!(self.custody.peek()?, Followed::Gap { .. })
        {
            return Ok(Followed::Gap {
                from: replica.next(),
                to: self.resumes_at(),
            });
        }
        let Some(at) = self.catalog.at().into_iter().chain(self.custody.at()).min() else {
            return Ok(Followed::Level);
        };
        if at >= through || self.catalog.proved <= at || self.custody.proved <= at {
            return Ok(Followed::Level);
        }
        let rows = Rows {
            catalog: self.catalog.take(at),
            custody: self.custody.take(at),
        };
        let applied = replica.apply(&rows).map_err(Stopped::Ring)?;
        Ok(Followed::Step(Box::new(applied)))
    }

    pub fn poll(&mut self) -> Result<Followed, Stopped> {
        self.poll_through(u64::MAX)
    }
}

/// Capture verifies a decision at the exclusive cut the desk cites. Only the trailing
/// publisher digest of a ring record is needed here. In particular, this cursor neither
/// decodes nor applies a catalog record on a custody or trigger thread.
struct Tail {
    reader: tape::shm::RingReader,
    previous: Option<Head>,
    future: Option<Head>,
}

impl Tail {
    fn open(path: &Path, plane: Plane, run: u64) -> Result<Self, String> {
        let side = Side::open(path, plane, 0, Head::default()).map_err(|e| e.to_string())?;
        if side.follower.writer() != run {
            return Err("foreign_decision_ring".into());
        }
        let reader = side.follower.ring;
        let previous = (reader.cut() == 0).then(Head::default);
        Ok(Self {
            reader,
            previous,
            future: None,
        })
    }

    fn at(&mut self, cut: u64) -> Result<Head, String> {
        use tape::shm::Next;
        loop {
            if self.previous.is_some_and(|head| head.next > cut) {
                return Err("decision_outside_published_history".into());
            }
            if self.future.is_some_and(|head| head.next > cut) {
                return self
                    .previous
                    .ok_or_else(|| "decision_outside_published_history".into());
            }
            if let Some(head) = self.future.take() {
                self.previous = Some(head);
            }
            if self.reader.covered() >= cut {
                return self
                    .previous
                    .ok_or_else(|| "decision_outside_published_history".into());
            }
            let mut chain = [0; 32];
            match self
                .reader
                .next_tail(&mut chain)
                .map_err(|e| e.to_string())?
            {
                Next::Record { seq } => {
                    self.future = Some(Head {
                        next: seq + 1,
                        chain,
                    })
                }
                Next::Idle if self.reader.covered() >= cut => {}
                Next::Idle => return Err("decision_not_yet_published".into()),
                Next::Overrun { .. } => return Err("decision_evidence_overrun".into()),
            }
        }
    }
}

/// Independent digest cursors with one record of lookahead each. A new publication
/// can cite a cut between two steps of either ring or repeat a previous cut.
pub struct Chains {
    catalog: Tail,
    custody: Tail,
}

impl Chains {
    pub fn attach(path: &Path, run: u64) -> Result<Self, String> {
        Ok(Self {
            catalog: Tail::open(path, Plane::Catalog, run)?,
            custody: Tail::open(path, Plane::Custody, run)?,
        })
    }

    pub fn at(&mut self, cut: u64) -> Result<Heads, String> {
        let heads = Heads {
            catalog: self.catalog.at(cut)?,
            custody: self.custody.at(cut)?,
        };
        if heads.next() != cut {
            return Err("decision_outside_published_history".into());
        }
        Ok(heads)
    }
}
