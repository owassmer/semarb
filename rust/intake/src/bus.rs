//! One fold, published.
//!
//! The process that reads the wire folds each receipt once, in sequence, through a
//! [`Publisher`]. What that receipt was to everyone else is a [`Step`]: the transition it made
//! in the world state, and the facts of the receipt that are not state (a decode failure, the
//! transport fields of a print, a bulletin). Nothing else decodes a frame. A [`Replica`] is a
//! world state held by applying steps, and it is equal to the publisher's at the same cut.
//!
//! Inside the publishing process a follower takes steps as values from a [`Local`], which never
//! drops one. In another process it takes them as bytes from the shared ring through a
//! [`Follower`], which never makes the publisher wait: a follower that falls further behind
//! than the ring holds is told which steps it did not see ([`Followed::Gap`]).

use std::io;
use std::path::Path;
use std::sync::mpsc;
use std::sync::Arc;

use codec::DecodeError;
use tape::blob::BlobStore;
use tape::record::Envelope;
use tape::shm::{Next, RingReader, RingWriter};
use view::encoding::{decode_all, Encoded, Input, Malformed};
use view::release::Bulletin;
use view::{Event, Op, Transition, View};

use crate::book_lane::Prepared;
use crate::fold::{apply_recorded, Fold, FoldOutcome};
use crate::{ReportablePrint, TradeDelivery};

/// What one receipt was, to everyone but the process that decoded it.
#[derive(Clone, PartialEq, Eq)]
pub struct Step {
    /// Every call the receipt made into the world state, in order.
    pub transition: Transition,
    /// The transport fields of the one named regular print on this receipt, when it is one.
    pub trade: Option<TradeDelivery>,
    pub reportable: Option<ReportablePrint>,
    pub bulletins: Vec<Bulletin>,
    /// Why the receipt, or part of it, could not be read. It is carried so that a failure in the
    /// one process that decodes is known to every process that does not.
    pub decode_error: Option<DecodeError>,
    /// Only a verified joint manifest is a candidate for prospective grading.
    pub forecast_receipt: Option<([u8; 32], u64)>,
}

impl Step {
    fn of(outcome: FoldOutcome) -> Step {
        let FoldOutcome {
            trade,
            reportable,
            cut: _,
            stamp: _,
            transition,
            events: _,
            observations: _,
            bulletins,
            decode_error,
            forecast_receipt,
        } = outcome;
        Step {
            transition,
            trade,
            reportable,
            bulletins,
            decode_error,
            forecast_receipt,
        }
    }

    /// The receipt's sequence number.
    pub fn cut(&self) -> u64 {
        self.transition.cut
    }
}

fn put_tag(present: bool, out: &mut Vec<u8>) {
    out.push(u8::from(present));
}

fn take_tag(input: &mut Input<'_>, reading: &'static str) -> Result<bool, Malformed> {
    match u8::decode(input)? {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(Malformed { reading }),
    }
}

// The types of `codec` a step carries are stated here, field by field, because the form's trait
// is `view`'s and the types are `codec`'s. Each pattern names every field, so a field added to
// one of them stops the build here.
impl Encoded for Step {
    fn encode(&self, out: &mut Vec<u8>) {
        let Step {
            transition,
            trade,
            reportable,
            bulletins,
            decode_error,
            forecast_receipt,
        } = self;
        transition.encode(out);
        put_tag(trade.is_some(), out);
        if let Some(TradeDelivery {
            stream,
            sid,
            sequence,
            event_wall_ns,
            sending_wall_ns,
            resolution_ns,
        }) = trade
        {
            stream.encode(out);
            sid.encode(out);
            sequence.encode(out);
            event_wall_ns.encode(out);
            sending_wall_ns.encode(out);
            resolution_ns.encode(out);
        }
        put_tag(reportable.is_some(), out);
        if let Some(ReportablePrint {
            stream,
            request,
            event_wall_ns,
            resolution_ns,
        }) = reportable
        {
            stream.encode(out);
            request.encode(out);
            event_wall_ns.encode(out);
            resolution_ns.encode(out);
        }
        bulletins.encode(out);
        put_tag(decode_error.is_some(), out);
        if let Some(DecodeError {
            origin,
            channel,
            detail,
        }) = decode_error
        {
            origin.encode(out);
            channel.encode(out);
            detail.encode(out);
        }
        forecast_receipt.encode(out);
    }

    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let transition = Transition::decode(input)?;
        let trade = if take_tag(input, "Step.trade")? {
            Some(TradeDelivery {
                stream: Encoded::decode(input)?,
                sid: Encoded::decode(input)?,
                sequence: Encoded::decode(input)?,
                event_wall_ns: Encoded::decode(input)?,
                sending_wall_ns: Encoded::decode(input)?,
                resolution_ns: Encoded::decode(input)?,
            })
        } else {
            None
        };
        let reportable = if take_tag(input, "Step.reportable")? {
            Some(ReportablePrint {
                stream: Encoded::decode(input)?,
                request: Encoded::decode(input)?,
                event_wall_ns: Encoded::decode(input)?,
                resolution_ns: Encoded::decode(input)?,
            })
        } else {
            None
        };
        let bulletins = Encoded::decode(input)?;
        let decode_error = if take_tag(input, "Step.decode_error")? {
            Some(DecodeError {
                origin: Encoded::decode(input)?,
                channel: Encoded::decode(input)?,
                detail: Encoded::decode(input)?,
            })
        } else {
            None
        };
        let forecast_receipt = Encoded::decode(input)?;
        Ok(Step {
            transition,
            trade,
            reportable,
            bulletins,
            decode_error,
            forecast_receipt,
        })
    }
}

/// The one fold of a tape, and where its steps go.
pub struct Publisher {
    fold: Fold,
    /// One past the last receipt folded.
    taken: u64,
    ring: Option<RingWriter>,
    locals: Vec<mpsc::Sender<Arc<Step>>>,
    bytes: Vec<u8>,
}

impl Publisher {
    /// Publish what `fold` does from here on. Followers made before the fold takes its first
    /// receipt see every step.
    pub fn new(fold: Fold) -> Publisher {
        Publisher {
            fold,
            taken: 0,
            ring: None,
            locals: Vec::new(),
            bytes: Vec::new(),
        }
    }

    /// The publisher's own world state.
    pub fn view(&self) -> &View {
        self.fold.view()
    }

    /// One past the last receipt folded: the state holds every receipt before this one.
    pub fn taken(&self) -> u64 {
        self.taken
    }

    pub fn fold(&self) -> &Fold {
        &self.fold
    }

    /// Create the ring at `path`, `capacity` bytes of steps, for followers in other processes.
    /// Its first step is the one at `first`: steps this publisher takes before that one (a
    /// tape's earlier runs, read back at start) are folded and not put on the ring, and every
    /// step from `first` on is, with none skipped. `writer` names this run, so a follower of an
    /// earlier run's ring can tell the ring was replaced.
    pub fn ring(&mut self, path: &Path, capacity: u64, writer: u64, first: u64) -> io::Result<()> {
        if first < self.taken {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "the ring's first step is one the fold has already taken",
            ));
        }
        self.ring = Some(RingWriter::create(path, capacity, writer, first)?);
        Ok(())
    }

    /// A follower in this process, from the next step on. It is never skipped past a step:
    /// one it has not taken yet stays in memory.
    pub fn local(&mut self) -> Local {
        let (tx, rx) = mpsc::channel();
        self.locals.push(tx);
        Local { rx }
    }

    /// Fold one receipt and publish its step.
    pub fn take(&mut self, env: &Envelope) -> io::Result<Arc<Step>> {
        let outcome = self.fold.take(env);
        self.publish(outcome)
    }

    /// Fold one receipt whose books a lane already decoded, and publish its step.
    pub fn take_prepared(&mut self, prepared: Prepared) -> io::Result<Arc<Step>> {
        let outcome = self
            .fold
            .take_prepared(prepared)
            .map_err(io::Error::other)?;
        self.publish(outcome)
    }

    fn publish(&mut self, outcome: FoldOutcome) -> io::Result<Arc<Step>> {
        let step = Arc::new(Step::of(outcome));
        self.taken = step.cut() + 1;
        if let Some(ring) = &mut self.ring {
            // From the ring's first step on, `publish` refuses any step but the next one.
            if step.cut() >= ring.next_seq() {
                self.bytes.clear();
                step.encode(&mut self.bytes);
                ring.publish(step.cut(), &self.bytes)?;
            }
        }
        // A local follower that is gone is forgotten; one that is behind keeps everything.
        self.locals.retain(|tx| tx.send(Arc::clone(&step)).is_ok());
        Ok(step)
    }
}

/// The steps of a publisher in this process, in order, none skipped.
pub struct Local {
    rx: mpsc::Receiver<Arc<Step>>,
}

impl Local {
    /// The next step, waiting for it; [`Ended`] once the publisher is gone.
    pub fn recv(&self) -> Result<Arc<Step>, Ended> {
        self.rx.recv().map_err(|mpsc::RecvError| Ended)
    }

    /// The next step if one is waiting: `Ok(None)` when this follower is level with the
    /// publisher, [`Ended`] once the publisher is gone.
    pub fn try_recv(&self) -> Result<Option<Arc<Step>>, Ended> {
        match self.rx.try_recv() {
            Ok(step) => Ok(Some(step)),
            Err(mpsc::TryRecvError::Empty) => Ok(None),
            Err(mpsc::TryRecvError::Disconnected) => Err(Ended),
        }
    }
}

/// The publisher is gone: no further step will come.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ended;

/// Why a replica could not apply a step. Its state is then not the publisher's, and it says so
/// instead of continuing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Diverged {
    /// The step is one the replica is already past: it holds everything before `held` and was
    /// given the step at `given`.
    OutOfOrder { held: u64, given: u64 },
    /// The publisher read a source body from the blob store and this replica could not.
    Source { cut: u64, reason: String },
}

/// A world state held by applying steps.
pub struct Replica {
    view: View,
    blobs: Option<BlobStore>,
    /// One past the last step applied: the replica holds every step before this one.
    next: u64,
}

impl Replica {
    /// An empty world state, as the publisher's fold began. `blobs` is the store the publisher
    /// reads governing bodies from; a step carries such a body as its header and digest.
    pub fn new(blobs: Option<BlobStore>) -> Replica {
        Replica::of(View::new(), blobs, 0)
    }

    /// A world state someone else built that holds every step before `next`, to be continued by
    /// the steps from `next` on.
    pub fn of(view: View, blobs: Option<BlobStore>, next: u64) -> Replica {
        Replica { view, blobs, next }
    }

    /// The first step this replica does not hold.
    pub fn next(&self) -> u64 {
        self.next
    }

    pub fn view(&self) -> &View {
        &self.view
    }

    /// Apply the next step. What the publisher's fold returned for the receipt comes back, so a
    /// consumer written against a fold reads the same thing from a replica.
    pub fn apply(&mut self, step: &Step) -> Result<FoldOutcome, Diverged> {
        let Transition { cut, stamp, ops } = &step.transition;
        // A tape whose market segments were pruned has holes, and the publisher's fold steps
        // over them; a replica follows it across. What it cannot do is go back.
        if *cut < self.next {
            return Err(Diverged::OutOfOrder {
                held: self.next,
                given: *cut,
            });
        }
        let mut events = Vec::new();
        let mut observations = Vec::new();
        for op in ops {
            if let Err(reason) = apply_recorded(&mut self.view, *cut, *stamp, op, self.blobs.as_ref()) {
                return Err(Diverged::Source { cut: *cut, reason });
            }
            match op {
                Op::Apply { event, .. } => events.push(self.whole(event)),
                Op::Observation(row) => observations.push(Arc::clone(row)),
                Op::Advance
                | Op::RetireSubscription { .. }
                | Op::RetireStreamBooks { .. }
                | Op::RetireSessionBooks
                | Op::DesignateAccount { .. }
                | Op::DecisionReceipt { .. }
                | Op::OrderLimit { .. }
                | Op::LiquidityReservation { .. }
                | Op::BindEntry { .. }
                | Op::RetireKeeperStream { .. }
                | Op::KeeperDelivery(_)
                | Op::RetireKeeperHistory { .. } => {}
            }
        }
        self.next = *cut + 1;
        Ok(FoldOutcome {
            trade: step.trade,
            reportable: step.reportable,
            cut: *cut,
            stamp: *stamp,
            transition: step.transition.clone(),
            events,
            observations,
            bulletins: step.bulletins.clone(),
            decode_error: step.decode_error.clone(),
            forecast_receipt: step.forecast_receipt,
        })
    }

    /// The event as the publisher's fold returned it: a source header with its body.
    fn whole(&self, event: &Event) -> Event {
        let mut whole = event.clone();
        if matches!(
            event,
            Event::SourceServed {
                body: None,
                body_len: Some(_),
                body_stored: true,
                ..
            }
        ) {
            // `apply_recorded` read this body a moment ago; a store that lost it since is caught
            // at the next step that needs it.
            let _ = crate::fold::hydrate_source(&mut whole, self.blobs.as_ref());
        }
        whole
    }
}

/// What a follower found at its place in the ring.
pub enum Followed {
    /// The next step, applied to the replica: what the publisher's fold returned for it.
    Step(Box<FoldOutcome>),
    /// The follower holds everything published so far.
    Level,
    /// The publisher overwrote steps before this follower took them: the steps from `from` up
    /// to but not including `to` were not seen, and the replica is not the world state from
    /// `from` on until it is rebuilt.
    Gap { from: u64, to: u64 },
}

/// Why following stopped.
#[derive(Debug)]
pub enum Stopped {
    Ring(io::Error),
    Bytes { cut: u64, malformed: Malformed },
    Diverged(Diverged),
    /// A gap was reported and the replica has not been rebuilt since: it is not the world state,
    /// so no further step is applied to it.
    Gapped { from: u64, to: u64 },
}

/// A replica in another process, fed from the ring.
pub struct Follower {
    ring: RingReader,
    replica: Replica,
    bytes: Vec<u8>,
    gap: Option<(u64, u64)>,
    reported: bool,
}

impl Follower {
    /// Attach to the ring at `path` and continue `replica` from it. The ring is read from the
    /// oldest step it still holds: steps the replica already has are passed over, and if the
    /// ring no longer holds the step the replica needs next, that is a gap.
    pub fn attach(path: &Path, replica: Replica) -> io::Result<Follower> {
        let ring = RingReader::open_retained(path)?;
        let held = replica.next();
        let gap = (ring.cut() > held).then(|| (held, ring.cut()));
        Ok(Follower {
            ring,
            replica,
            bytes: Vec::new(),
            gap,
            reported: false,
        })
    }

    pub fn view(&self) -> &View {
        self.replica.view()
    }

    /// The run of the publisher this follower is attached to.
    pub fn writer(&self) -> u64 {
        self.ring.writer()
    }

    /// One past the last step the publisher has published.
    pub fn published(&self) -> u64 {
        self.ring.publisher_cut()
    }

    /// Continue from a replica rebuilt after a gap. It must hold every step before the one the
    /// ring delivers next ([`Follower::resumes_at`]), or that is a gap again.
    pub fn resume(&mut self, replica: Replica) {
        let held = replica.next();
        self.gap = (self.ring.cut() > held).then(|| (held, self.ring.cut()));
        self.reported = false;
        self.replica = replica;
    }

    /// The step the ring delivers next.
    pub fn resumes_at(&self) -> u64 {
        self.ring.cut()
    }

    /// Take the next step if one is published.
    pub fn poll(&mut self) -> Result<Followed, Stopped> {
        self.step(false)
    }

    /// Take the next step, sleeping until one is published.
    pub fn wait(&mut self) -> Result<Followed, Stopped> {
        self.step(true)
    }

    fn step(&mut self, wait: bool) -> Result<Followed, Stopped> {
        loop {
            if let Some((from, to)) = self.gap {
                if self.reported {
                    return Err(Stopped::Gapped { from, to });
                }
                self.reported = true;
                return Ok(Followed::Gap { from, to });
            }
            let found = if wait {
                self.ring.wait(&mut self.bytes)
            } else {
                self.ring.next(&mut self.bytes)
            }
            .map_err(Stopped::Ring)?;
            match found {
                Next::Idle => return Ok(Followed::Level),
                Next::Overrun { from, to } => self.gap = Some((from, to)),
                Next::Record { seq } => {
                    // A step the replica already holds: it was built from a source that ran
                    // past the oldest step the ring still had.
                    if seq < self.replica.next() {
                        continue;
                    }
                    let step: Step =
                        decode_all(&self.bytes).map_err(|malformed| Stopped::Bytes {
                            cut: seq,
                            malformed,
                        })?;
                    return self
                        .replica
                        .apply(&step)
                        .map(|outcome| Followed::Step(Box::new(outcome)))
                        .map_err(Stopped::Diverged);
                }
            }
        }
    }
}
