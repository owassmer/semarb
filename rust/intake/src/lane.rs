//! The market lane: a capture's one market, applied apart from the fold that decides each step.
//!
//! The fold applies every receipt's ledger halves and publishes its step, books and all, as it
//! always has; the lane follows the published steps and applies their market halves
//! ([`view::Lane`]). So no book frame is applied on the fold's thread, and the steps, the chain,
//! the ring and the ops store are what they were. A read of the state that needs the market (an
//! order's admission, a forecast's books, a walk closing the RFQs it did not list) waits until
//! the lane holds every step before the cut it reads at, then borrows the lane's market for the
//! read: it reads the market the fold would have held there, exactly.
use std::sync::{Condvar, Mutex, MutexGuard};

use view::encoding::Encoded;
use view::{Folded, Lane, Market, Transition, View};

/// The lane's market and how far it has applied, shared by the thread that applies it and the
/// fold that borrows it.
pub struct MarketLane {
    held: Mutex<Held>,
    applied: Condvar,
}

struct Held {
    lane: Lane,
    /// One past the last step the lane has applied.
    next: u64,
    /// No further step will reach the lane.
    ended: bool,
}

impl MarketLane {
    /// A lane holding `market`, the market of a fold whose ledger is `view` and which holds every
    /// step before `next`.
    pub fn new(market: Market, view: &View, next: u64) -> MarketLane {
        MarketLane {
            held: Mutex::new(Held {
                lane: Lane::of(market, view),
                next,
                ended: false,
            }),
            applied: Condvar::new(),
        }
    }

    fn lock(&self) -> MutexGuard<'_, Held> {
        self.held.lock().expect("market lane poisoned")
    }

    /// Apply one published step's market halves. The lane's own thread calls this for every
    /// step, in order.
    pub fn apply(&self, transition: &Transition) {
        let mut held = self.lock();
        held.lane.apply_transition(transition);
        if let Some(next) = transition.cut.checked_add(1) {
            held.next = held.next.max(next);
        }
        drop(held);
        self.applied.notify_all();
    }

    /// No further step will reach the lane: a read waiting for one is let go with the market as
    /// it stands.
    pub fn end(&self) {
        self.lock().ended = true;
        self.applied.notify_all();
    }

    /// Run `read` on `folded` with the lane's market in the place of the fold's, once the lane
    /// has applied every step before `through`. The lane applies nothing while `read` runs.
    pub fn lend<R>(&self, through: u64, folded: &mut Folded, read: impl FnOnce(&Folded) -> R) -> R {
        let mut held = self.lock();
        while held.next < through && !held.ended {
            held = self.applied.wait(held).expect("market lane poisoned");
        }
        std::mem::swap(&mut folded.market, &mut held.lane.market);
        let answer = read(folded);
        std::mem::swap(&mut folded.market, &mut held.lane.market);
        answer
    }

    /// The lane's market as it is once the lane has applied every step before `through`,
    /// encoded: the market half of a snapshot there. The lane applies nothing while it encodes.
    /// A lane that ended short of `through` holds another market than that, and says how far it
    /// got instead.
    pub fn encode_through(&self, through: u64) -> Result<Vec<u8>, u64> {
        let mut held = self.lock();
        while held.next < through && !held.ended {
            held = self.applied.wait(held).expect("market lane poisoned");
        }
        if held.next != through {
            return Err(held.next);
        }
        let mut out = Vec::new();
        held.lane.market.encode(&mut out);
        Ok(out)
    }

    /// The lane's market, for a fold that takes it back; the lane is left holding none.
    pub fn take_market(&self) -> Market {
        std::mem::replace(&mut self.lock().lane.market, Market::apart())
    }
}
