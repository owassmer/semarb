//! A decision reads the union of two sparse publications. Each writer owns its own order,
//! checkpoint and digest. A later record or an idle coverage fence on the other ring proves
//! that a singleton has no simultaneous step. Nothing in either publisher waits for this join.

use super::{Applied, Followed, Published, Step, Stopped};
use crate::{ops, Fold, Plane};
use std::borrow::Cow;
use std::io;
use std::path::Path;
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
                        | view::Event::PositionEvidence { .. }
                        | view::Event::AccountSourceServed { .. },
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

/// Every link of one plane's history since this reader started: the receipt after each actual
/// step and the chain through it, in two parallel tables searched by receipt. The other plane
/// refers to it (a custody pin names a catalog cut, a retirement certificate a custody cut), and
/// each reference is read here and nowhere else. Nothing is re-derived from the tape: a reference
/// before this reader's start is refused by name.
struct Witnesses {
    plane: Plane,
    /// The exclusive receipt after each step, ascending.
    nexts: Vec<u64>,
    /// The publisher's chain through that step.
    chains: Vec<[u8; 32]>,
}

impl Witnesses {
    fn new(plane: Plane, last: Head) -> Self {
        Self {
            plane,
            nexts: vec![last.next],
            chains: vec![last.chain],
        }
    }

    fn note(&mut self, head: Head) {
        self.nexts.push(head.next);
        self.chains.push(head.chain);
    }

    /// The links a reader opened this plane's history through ([`crate::ops::Opened::links`]),
    /// ascending and ending at its head: the references to them resolve as they would have for a
    /// reader that followed the plane through each.
    fn opened(plane: Plane, links: &[(u64, [u8; 32])], last: Head) -> io::Result<Self> {
        let ascending = links.windows(2).all(|pair| pair[0].0 < pair[1].0);
        if !ascending || links.last() != Some(&(last.next, last.chain)) {
            return Err(invalid(format!("{plane:?}'s opened links do not end at its head")));
        }
        Ok(Self {
            plane,
            nexts: links.iter().map(|link| link.0).collect(),
            chains: links.iter().map(|link| link.1).collect(),
        })
    }

    /// The chain through this plane's last step before `at`.
    fn chain_at(&self, at: u64) -> io::Result<[u8; 32]> {
        let after = self.nexts.partition_point(|next| *next <= at);
        let Some(index) = after.checked_sub(1) else {
            let start = self.nexts.first().ok_or_else(|| invalid("no publisher anchor"))?;
            return Err(invalid(format!(
                "a reference to {:?} at {at} precedes this reader's start at {start}",
                self.plane
            )));
        };
        self.chains.get(index).copied().ok_or_else(|| invalid("unpaired publisher link"))
    }

    /// The chain through this plane's last step before `at`, or `None` when this reader opened
    /// from a verified checkpoint past `at` (`start > 0`). At genesis (`start == 0`), every
    /// reference is covered and checked strictly.
    fn chain_if_covered(&self, at: u64) -> io::Result<Option<[u8; 32]>> {
        let after = self.nexts.partition_point(|next| *next <= at);
        let Some(index) = after.checked_sub(1) else {
            let start = *self.nexts.first().ok_or_else(|| invalid("no publisher anchor"))?;
            return if start > 0 {
                Ok(None)
            } else {
                Err(invalid(format!(
                    "a reference to {:?} at {at} precedes this reader's start at {start}",
                    self.plane
                )))
            };
        };
        self.chains
            .get(index)
            .copied()
            .ok_or_else(|| invalid("unpaired publisher link"))
            .map(Some)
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
    pub fn new(blobs: BlobStore) -> Self {
        Self::at(
            Folded {
                view: View::catalog(),
                market: view::Market::default(),
            },
            blobs,
            Heads::default(),
        )
    }

    pub fn at(folded: Folded, blobs: BlobStore, heads: Heads) -> Self {
        Self {
            state: super::Replica::at(folded, Some(blobs), heads.next(), heads.chain()),
            heads,
            catalog: Witnesses::new(Plane::Catalog, heads.catalog),
            custody: Witnesses::new(Plane::Custody, heads.custody),
            observed: None,
            joined_stamp: None,
        }
    }

    /// [`Self::at`] for two plane histories opened from their stores, each with the links it was
    /// opened through ([`crate::ops::Opened::links`]): the other plane's references to any of
    /// them resolve, and a reference before the earlier is refused by name.
    pub fn opened(
        folded: Folded,
        blobs: BlobStore,
        heads: Heads,
        catalog: &[(u64, [u8; 32])],
        custody: &[(u64, [u8; 32])],
    ) -> io::Result<Self> {
        Ok(Self {
            catalog: Witnesses::opened(Plane::Catalog, catalog, heads.catalog)?,
            custody: Witnesses::opened(Plane::Custody, custody, heads.custody)?,
            ..Self::at(folded, blobs, heads)
        })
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
                if let Some(expected) = self.custody.chain_if_covered(proof.custody_cut)? {
                    if proof.custody_chain != expected {
                        return Err(invalid("unlinked retirement certificate"));
                    }
                }
            }
            if let Op::PinListing {
                agreement,
                held: Some(pin),
            } = op
            {
                let linked = match self.catalog.chain_if_covered(pin.catalog_cut)? {
                    Some(expected) => expected == pin.catalog_chain,
                    // A checkpoint-opened joined replica (`!custody_only`) already holds catalog's
                    // verified state past `pin.catalog_cut` and does not apply `take_pinned_life`.
                    // When an async re-pin cites a pre-checkpoint catalog cut, require that the
                    // listing exists (or was already retired) in the verified catalog state.
                    None => {
                        !self.view().is_custody_only()
                            && (self.view().listing(agreement).is_some()
                                || self.view().is_retired(agreement))
                    }
                };
                if &pin.listing != agreement || pin.catalog_cut > step.cut() || !linked {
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

#[cfg(test)]
mod tests {
    use super::*;
    use exact::name::{Agreement, Scoped, Source};
    use view::{custody::Pinned, Event, Stamp, Transition};

    fn stamp(at: u64) -> Stamp {
        Stamp { wall_ns: at, monotonic_ns: at }
    }

    fn listing(code: &[u8]) -> Agreement {
        Agreement::of(Scoped::of(b"kalshi market", code))
    }

    fn source() -> Source {
        Source::of(Scoped::of(b"source", b"kalshi_markets"))
    }

    fn pin_rows(cut: u64, agreement: Agreement, catalog_cut: u64, catalog_chain: [u8; 32]) -> Rows {
        let pin = Pinned {
            origin: "kalshi".to_owned(),
            listing: agreement.clone(),
            constituting_source: source(),
            params: Vec::new(),
            legs: Vec::new(),
            agreements: Vec::new(),
            lifecycle: None,
            payout_fix: None,
            settlement_finalized: false,
            catalog_cut,
            catalog_chain,
            terms_count: 0,
            terms_digest: Pinned::digest_terms(std::iter::empty()),
        };
        let step = Step {
            receipt: super::super::Receipt::Word,
            transition: Transition {
                cut,
                stamp: stamp(cut),
                ops: vec![Op::PinListing {
                    agreement,
                    held: Some(pin),
                }],
            },
            trade: None,
            reportable: None,
            bulletins: Vec::new(),
            latency: Vec::new(),
            routes: Vec::new(),
            decode_error: None,
            forecast_receipt: None,
            stated_by: None,
            public: false,
            requests: Vec::new(),
        };
        Rows {
            catalog: Some(Published { step: step.clone(), chain: [0xA1; 32] }),
            custody: Some(Published { step, chain: [0xB1; 32] }),
        }
    }

    #[test]
    fn checkpoint_opened_replica_accepts_pre_checkpoint_pin_for_known_listing_and_refuses_forgeries() {
        let blobs = BlobStore::new(std::env::temp_dir().join(format!(
            "semarb-join-pin-{}",
            std::process::id()
        )));
        let known = listing(b"KX-KNOWN");
        let unknown = listing(b"KX-UNKNOWN");
        let mut folded = Folded { view: View::catalog(), market: view::Market::default() };
        folded.apply_transition(&Transition {
            cut: 10,
            stamp: stamp(10),
            ops: vec![Op::Apply {
                event: Event::ListingDeclared {
                    listing: known.clone(),
                    constituting_source: source(),
                    params: Vec::new(),
                    legs: Vec::new(),
                },
                sequenced: false,
                sending_wall_ns: None,
            }],
        });
        let head = Head { next: 100, chain: [0x11; 32] };
        let heads = Heads { catalog: head, custody: head };
        let links = [(100, [0x11; 32])];
        let make = || {
            Replica::opened(
                folded.clone(),
                blobs.clone(),
                heads,
                &links,
                &links,
            )
            .expect("opened replica")
        };

        // Positive: async re-pin citing pre-checkpoint catalog_cut=40 on a known listing succeeds.
        let mut ok_rep = make();
        ok_rep
            .apply(&pin_rows(120, known.clone(), 40, [0x44; 32]))
            .expect("known listing pin citing pre-checkpoint cut must succeed");

        // Adversarial 1: forged pin citing pre-checkpoint cut for an undeclared listing fails closed.
        let mut bad_unknown = make();
        assert!(
            bad_unknown
                .apply(&pin_rows(120, unknown, 40, [0x44; 32]))
                .is_err(),
            "unknown listing at pre-checkpoint cut must fail closed"
        );

        // Adversarial 2: pin citing a covered post-checkpoint cut (100) with wrong chain fails closed.
        let mut bad_chain = make();
        assert!(
            bad_chain
                .apply(&pin_rows(120, known.clone(), 100, [0x99; 32]))
                .is_err(),
            "covered cut with wrong catalog_chain must fail closed"
        );

        // Positive 2: pin citing a covered post-checkpoint cut (100) with exact chain succeeds.
        let mut exact_covered = make();
        exact_covered
            .apply(&pin_rows(120, known.clone(), 100, [0x11; 32]))
            .expect("covered cut with exact catalog_chain must succeed");

        // Adversarial 3: genesis replica (start == 0) enforces exact chain on every cut.
        let mut genesis = Replica::new(blobs);
        assert!(
            genesis
                .apply(&pin_rows(120, known, 40, [0x44; 32]))
                .is_err(),
            "genesis replica must enforce exact catalog_chain"
        );
    }

    #[test]
    fn dual_plane_custody_and_catalog_restatement_never_breaks_plane_join() {
        use tape::record::{Direction, Envelope, Record, Seq};

        let dir = std::env::temp_dir().join(format!(
            "semarb-dual-plane-elide-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let blobs = BlobStore::for_tape_dir(&dir);
        let mut pubs = Publishers::new(blobs.clone());
        let mut replica = Replica::new(blobs);

        let sources_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
        let bundle = crate::provenance::load_source_bundle(&sources_dir).unwrap();
        let mut seq = 0u64;
        let mut next_env = |record: Record| {
            let s = seq;
            seq += 1;
            Envelope {
                seq: Seq(s),
                stamp: tape::clock::Stamp {
                    monotonic_ns: (s + 1) * 1_000_000,
                    wall_ns: 1_797_540_000_000_000_000 + (s + 1) * 1_000_000,
                },
                record,
            }
        };
        for frame in bundle.frames {
            let env = next_env(Record::Frame {
                origin: frame.origin,
                channel: frame.channel,
                stream_id: 0,
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: frame.payload,
            });
            let rows = pubs.take(&env).unwrap().unwrap();
            replica.apply(&rows).expect("apply declaration");
        }
        // Step 1: PMUS rest/events_open (catalog-only) declares `slug-dual-1` in catalog only.
        let pmus_market_json = br#"{"markets":[{"id":"m-1","slug":"slug-dual-1","question":"Dual plane test?","marketType":"binary","active":true,"closed":false,"endDate":"2026-12-31T00:00:00Z"}]}"#;
        let e_cat = next_env(Record::Frame {
            origin: "polymarket-us".into(),
            channel: "rest/events_open".into(),
            stream_id: 1,
            account: String::new(),
            direction: Direction::In,
            kind: 200,
            payload: pmus_market_json.to_vec(),
        });
        let rows_cat = pubs.take(&e_cat).unwrap().unwrap();
        assert!(rows_cat.catalog.is_some() && rows_cat.custody.is_none());
        replica.apply(&rows_cat).expect("apply catalog-only declaration");

        // Pin the listing in custody (e.g. via a fill/position/order) so custody keeps its
        // declaration when it arrives on dual-plane rest/markets!
        let mkt = exact::name::Agreement::of(exact::name::Scoped::of(
            b"polymarket-us market",
            b"slug-dual-1",
        ));
        let pin = view::Event::AccountTerms {
            replace_scope: false,
            origin: "polymarket-us".into(),
            account: "acct".into(),
            scope: mkt,
            params: Vec::new(),
        };
        let stamp = view::Stamp {
            monotonic_ns: e_cat.stamp.monotonic_ns,
            wall_ns: e_cat.stamp.wall_ns,
        };
        pubs.custody.fold_mut().folded_mut().apply(e_cat.seq.0, stamp, &pin);

        // Step 2: PMUS rest/markets (dual-plane ["custody", "catalog"]) restates the EXACT same
        // market. Custody emits Op::Apply (first time custody sees it); catalog MUST NOT elide on
        // a dual-plane custody frame, so `common` + `replica.apply` succeed cleanly!
        let e_dual = next_env(Record::Frame {
            origin: "polymarket-us".into(),
            channel: "rest/markets".into(),
            stream_id: 2,
            account: String::new(),
            direction: Direction::In,
            kind: 200,
            payload: pmus_market_json.to_vec(),
        });
        let rows_dual = pubs.take(&e_dual).unwrap().unwrap();
        let cat_step = rows_dual.catalog.as_ref().expect("catalog step on dual-plane rest/markets");
        let cus_step = rows_dual.custody.as_ref().expect("custody step on dual-plane rest/markets");
        assert!(
            cus_step.step.transition.ops.iter().any(|op| matches!(op, Op::Apply { .. })),
            "custody must emit the newly seen pinned listing declaration"
        );
        common(&cat_step.step, &cus_step.step)
            .expect("catalog must not elide ops required by custody on dual-plane frames");
        replica.apply(&rows_dual).expect("replica join dual-plane restatement");

        // Step 3: catalog-only rest/events_open restatement STILL elides 100% of unchanged ops!
        let e_cat2 = next_env(Record::Frame {
            origin: "polymarket-us".into(),
            channel: "rest/events_open".into(),
            stream_id: 1,
            account: String::new(),
            direction: Direction::In,
            kind: 200,
            payload: pmus_market_json.to_vec(),
        });
        let rows_cat2 = pubs.take(&e_cat2).unwrap().unwrap();
        let cat_step2 = rows_cat2.catalog.as_ref().expect("catalog step");
        assert!(
            cat_step2.step.transition.ops.iter().all(|op| !matches!(op, Op::Apply { .. })),
            "catalog-only restatement still elides unchanged declarations"
        );
        replica.apply(&rows_cat2).expect("replica apply elided catalog restatement");

        let _ = std::fs::remove_dir_all(&dir);
    }
}
