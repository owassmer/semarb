//! Per-socket preparation, dependency-indexed invalidation and strictly FIFO
//! publication. An early book footprint answers only which *existing* books
//! may change. Clock, budget, execution and authority checks remain mandatory.
use intake::book_lane::{BookLane, Footprint, Prepared};
use std::{
    collections::{BTreeMap, VecDeque},
    sync::{
        mpsc::{self, Receiver, Sender, TryRecvError},
        Arc,
    },
    thread,
};
use tape::{
    clock::Stamp,
    record::{Envelope, Record, MAX_ENVELOPE_BYTES},
};
use view::Key;

#[cfg(test)]
#[path = "scheduler/tests.rs"]
mod tests;

pub(super) struct Receipt {
    pub env: Arc<Envelope>,
    pub prepared: Option<Prepared>,
}

// Placement only: a large frame may span several TLS plaintext records.
const TURN: usize = 16 * 1024;

enum Notice {
    // Only the complete decoder can issue this. No header-only inference.
    Identified(u64, Footprint),
    Done(u64, Result<Prepared, String>),
    Failed,
}
struct Job {
    env: Arc<Envelope>,
    out: Sender<Notice>,
    pending: bool,
}
impl Drop for Job {
    fn drop(&mut self) {
        // The inbox has senders for other sockets. Never wait forever if
        // one particular worker panics while holding a receipt.
        if self.pending {
            let _ = self.out.send(Notice::Failed);
        }
    }
}
struct Worker {
    tx: Sender<Job>,
}
impl Worker {
    fn new(mut lane: BookLane) -> Result<Self, String> {
        let (tx, rx) = mpsc::channel::<Job>();
        thread::Builder::new()
            .name("prepare-depth".into())
            .spawn(move || {
                for mut job in rx {
                    let seq = job.env.seq.0;
                    let result = lane.prepare_observed(Arc::clone(&job.env), |scope| {
                        let _ = job.out.send(Notice::Identified(seq, scope.clone()));
                    });
                    job.pending = false;
                    if job.out.send(Notice::Done(seq, result)).is_err() {
                        break;
                    }
                }
            })
            .map_err(|e| e.to_string())?;
        Ok(Self { tx })
    }
}

enum Lane {
    Inline(BookLane),
    Running(Worker),
}
enum Ready {
    Raw,
    Sealed(Prepared),
    Working,
}
struct Slot {
    env: Arc<Envelope>,
    bytes: usize,
    state: Ready,
    effect: Footprint,
    identified: bool,
}

// The last receipt need not have the latest wall or monotonic stamp. These
// are multisets, not sets: a whole TLS batch can have the same two stamps.
#[derive(Default)]
struct Pending {
    queue: VecDeque<Slot>,
    bytes: usize,
    barriers: usize,
    books: BTreeMap<Key, usize>,
    wall: BTreeMap<u64, usize>,
    mono: BTreeMap<u64, usize>,
}
fn release<K: Ord>(m: &mut BTreeMap<K, usize>, key: &K) {
    let count = m.get_mut(key).expect("pending footprint");
    *count -= 1;
    if *count == 0 {
        m.remove(key);
    }
}
impl Pending {
    fn insert(&mut self, env: Arc<Envelope>, bytes: usize, state: Ready) -> Result<(), String> {
        if self
            .queue
            .back()
            .is_some_and(|prior| prior.env.seq.0.checked_add(1) != Some(env.seq.0))
        {
            return Err("nonconsecutive preparation queue".into());
        }
        self.bytes = self
            .bytes
            .checked_add(bytes)
            .ok_or("receipt queue overflow")?;
        *self.wall.entry(env.stamp.wall_ns).or_default() += 1;
        *self.mono.entry(env.stamp.monotonic_ns).or_default() += 1;
        let (identified, effect) = match &state {
            Ready::Sealed(p) => (true, p.effects().clone()),
            Ready::Raw | Ready::Working => (false, Footprint::Barrier),
        };
        match &effect {
            Footprint::Barrier => self.barriers += 1,
            Footprint::Books(keys) => {
                for key in keys.iter() {
                    *self.books.entry(key.clone()).or_default() += 1;
                }
            }
        }
        self.queue.push_back(Slot {
            env,
            bytes,
            state,
            effect,
            identified,
        });
        Ok(())
    }

    fn index(&self, seq: u64) -> Result<usize, String> {
        let base = self
            .queue
            .front()
            .ok_or("unrequested completion")?
            .env
            .seq
            .0;
        let i = usize::try_from(seq.checked_sub(base).ok_or("retired completion")?)
            .map_err(|e| e.to_string())?;
        if self
            .queue
            .get(i)
            .is_none_or(|slot| slot.env.seq.0 != seq || !matches!(slot.state, Ready::Working))
        {
            return Err("unknown or repeated completion".into());
        }
        Ok(i)
    }
    fn observe(&mut self, msg: Notice) -> Result<(), String> {
        match msg {
            Notice::Failed => return Err("depth worker lost receipt".into()),
            Notice::Identified(seq, effect) => {
                let i = self.index(seq)?;
                let slot = &mut self.queue[i];
                if slot.identified {
                    return Err("duplicate effect".into());
                }
                slot.identified = true;
                if let Footprint::Books(keys) = &effect {
                    self.barriers -= 1;
                    for key in keys.iter() {
                        *self.books.entry(key.clone()).or_default() += 1;
                    }
                }
                slot.effect = effect;
            }
            Notice::Done(seq, result) => {
                let prepared = result?;
                let i = self.index(seq)?;
                let slot = &mut self.queue[i];
                if !slot.identified
                    || !std::ptr::eq(prepared.envelope(), slot.env.as_ref())
                    || prepared.effects() != &slot.effect
                {
                    return Err("prepared receipt or footprint changed".into());
                }
                slot.state = Ready::Sealed(prepared);
            }
        }
        Ok(())
    }
    fn take(&mut self) -> Option<Receipt> {
        if matches!(self.queue.front()?.state, Ready::Working) {
            return None;
        }
        let row = self.queue.pop_front()?;
        self.bytes -= row.bytes;
        release(&mut self.wall, &row.env.stamp.wall_ns);
        release(&mut self.mono, &row.env.stamp.monotonic_ns);
        match row.effect {
            Footprint::Barrier => self.barriers -= 1,
            Footprint::Books(keys) => {
                for key in keys.iter() {
                    release(&mut self.books, key);
                }
            }
        }
        Some(Receipt {
            env: row.env,
            prepared: match row.state {
                Ready::Raw => None,
                Ready::Sealed(p) => Some(p),
                Ready::Working => unreachable!(),
            },
        })
    }
    fn through(&self) -> Option<Stamp> {
        Some(Stamp {
            wall_ns: *self.wall.last_key_value()?.0,
            monotonic_ns: *self.mono.last_key_value()?.0,
        })
    }
}

pub(super) struct Feed {
    client: tape::live::Intake,
    lanes: BTreeMap<u64, Lane>,
    pending: Pending,
    out: Sender<Notice>,
    inbox: Receiver<Notice>,
}
impl Feed {
    pub fn new(client: tape::live::Intake) -> Self {
        let (out, inbox) = mpsc::channel();
        Self {
            client,
            lanes: BTreeMap::new(),
            pending: Pending::default(),
            out,
            inbox,
        }
    }
    fn queued_cut(&self, next: u64) -> u64 {
        match self.pending.queue.back() {
            Some(slot) => slot.env.seq.next().0,
            None => next,
        }
    }
    pub fn received_cut(&self, next: u64) -> Result<u64, String> {
        let received = self.client.received_cut().map_err(|e| e.to_string())?;
        // Include anything already prefetched even if the receiving thread
        // was descheduled between enqueue and publishing its watermark.
        Ok(received.max(self.queued_cut(next)))
    }
    /// Classify all traffic through this wake's exclusive cut. On a
    /// control or storage pressure, advance the ordered fold first.
    pub fn prepare_comparison(&mut self, next: u64, cut: u64) -> Result<bool, String> {
        self.refresh()?;
        while self.pending.barriers == 0 && self.queued_cut(next) < cut {
            if self.pending.bytes >= MAX_ENVELOPE_BYTES {
                return Ok(false);
            }
            let Some(env) = self.client.receive(false).map_err(|e| e.to_string())? else {
                return Ok(false);
            };
            self.submit(env)?;
        }
        Ok(self.pending.barriers == 0)
    }
    pub fn blocks(&self, key: &Key) -> bool {
        self.pending.books.contains_key(key)
    }
    pub fn through(&self) -> Option<Stamp> {
        self.pending.through()
    }
    /// Assimilate out-of-order worker completions without moving the cut.
    /// Stale information can only leave additional barriers in place.
    pub fn refresh(&mut self) -> Result<(), String> {
        loop {
            match self.inbox.try_recv() {
                Ok(notice) => self.pending.observe(notice)?,
                Err(TryRecvError::Empty) => return Ok(()),
                Err(TryRecvError::Disconnected) => return Err("lost preparation inbox".into()),
            }
        }
    }
    fn submit(&mut self, env: Envelope) -> Result<(), String> {
        let bytes = match &env.record {
            Record::Frame { payload, .. } => payload.len(),
            Record::Began { .. } | Record::Stopped { .. } => {
                self.lanes.clear();
                0
            }
            Record::Forecast { .. }
            | Record::Word { .. }
            | Record::OrderIntent { .. }
            | Record::OrderOutcome { .. }
            | Record::EconomicDecision { .. } => 0,
        } + std::mem::size_of::<Slot>();
        if let Some(stream) = BookLane::reset(&env) {
            self.lanes.remove(&stream);
        }
        let env = Arc::new(env);
        let state = if let Some(id) = BookLane::classify(&env) {
            let lane = self
                .lanes
                .entry(id)
                .or_insert_with(|| Lane::Inline(BookLane::new(id)));
            if matches!(lane, Lane::Inline(_)) && bytes > TURN {
                let Lane::Inline(owned) = std::mem::replace(lane, Lane::Inline(BookLane::new(id)))
                else {
                    unreachable!()
                };
                *lane = Lane::Running(Worker::new(owned)?);
            }
            match lane {
                Lane::Inline(lane) => Ready::Sealed(lane.prepare(Arc::clone(&env))?),
                Lane::Running(w) => {
                    w.tx.send(Job {
                        env: Arc::clone(&env),
                        out: self.out.clone(),
                        pending: true,
                    })
                    .map_err(|_| "depth worker disconnected")?;
                    Ready::Working
                }
            }
        } else {
            Ready::Raw
        };
        self.pending.insert(env, bytes, state)
    }
    pub fn receive(&mut self, wait: bool, cut: u64) -> Result<Option<Receipt>, String> {
        if self.pending.queue.is_empty() {
            let Some(env) = self.client.receive(wait).map_err(|e|e.to_string())? else {
                return Ok(None);
            };
            self.submit(env)?;
        }
        loop {
            self.refresh()?;
            if let Some(receipt) = self.pending.take() {
                return Ok(Some(receipt));
            }
            // Backpressure never skips a physical envelope. Never read past
            // a control boundary while a preceding worker is outstanding.
            if self.pending.bytes < MAX_ENVELOPE_BYTES
                && self
                    .pending
                    .queue
                    .back()
                    .is_some_and(|s| s.env.seq.next().0 < cut && matches!(s.env.record, Record::Frame { .. }))
            {
                if let Some(next) = self.client.receive(false).map_err(|e| e.to_string())? {
                    self.submit(next)?;
                    continue;
                }
            }
            if !wait {
                return Ok(None);
            }
            thread::yield_now();
        }
    }
}
