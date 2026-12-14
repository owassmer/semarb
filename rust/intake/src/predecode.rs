//! Decoding ahead of the one fold.
//!
//! The fold applies receipts one at a time, in sequence, on one thread; that order is what makes
//! every reader of the state see the same state. Decoding a frame does not need that order when
//! its reader reads the frame alone (`codec::Codecs::reads_alone`): a catalog page decodes to the
//! same events on any thread, given the bindings it is read through. Those pages are a sliver of
//! the receipts and most of the fold's time, and every book update behind one waited for it.
//!
//! So a frame is handed to a [`Pool`] when it is taken from the tape or the sequencer, with the
//! bindings in force at that moment, and the fold takes the decoded events when it reaches the
//! frame (`Fold::take_predecoded`). It takes them only if its bindings are still the ones the
//! frame was decoded through; a declaration or a run boundary between the two makes the fold
//! decode the frame itself. What the fold applies is therefore what it would have applied.
use std::io;
use std::num::NonZeroUsize;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::mpsc::{self, Receiver, SyncSender};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};

use codec::{Codecs, Predecoded};
use tape::record::{Direction, Envelope, Record};

struct Job {
    env: Arc<Envelope>,
    codecs: Arc<Codecs>,
    answer: SyncSender<Made>,
}

/// What a worker made of a frame.
enum Made {
    Decoded(Predecoded),
    /// The frame is the fold's to decode: it does not read alone after all, or its decoder
    /// panicked (and will panic again on the fold's thread, where it stops the fold).
    Fold,
}

/// Threads that decode frames ahead of the fold, as many as the machine runs at once.
pub struct Pool {
    jobs: Option<mpsc::Sender<Job>>,
    workers: Vec<JoinHandle<()>>,
    width: NonZeroUsize,
}

/// A frame handed to the [`Pool`]: what it decoded to, once a worker has decoded it.
pub struct Pending(Answer);

enum Answer {
    /// Nothing to decode off the fold's thread: not a frame that reads alone.
    Now,
    Later(Receiver<Made>),
}

impl Pending {
    /// The decode, waiting for its worker; `None` when the frame is the fold's to decode.
    pub fn wait(self) -> Option<Predecoded> {
        match self.0 {
            Answer::Now => None,
            Answer::Later(answer) => match answer.recv() {
                Ok(Made::Decoded(decoded)) => Some(decoded),
                // A worker that ended without answering leaves the frame to the fold too.
                Ok(Made::Fold) | Err(mpsc::RecvError) => None,
            },
        }
    }
}

impl Pool {
    pub fn new() -> io::Result<Pool> {
        let width = thread::available_parallelism()?;
        let (jobs, queue) = mpsc::channel::<Job>();
        let queue = Arc::new(Mutex::new(queue));
        let mut workers = Vec::with_capacity(width.get());
        for worker in 0..width.get() {
            let queue = Arc::clone(&queue);
            workers.push(
                thread::Builder::new()
                    .name(format!("predecode-{worker}"))
                    .spawn(move || decode_jobs(&queue))?,
            );
        }
        Ok(Pool {
            jobs: Some(jobs),
            workers,
            width,
        })
    }

    /// How many frames can be decoding at once.
    pub fn width(&self) -> usize {
        self.width.get()
    }

    /// Decode `env` through `codecs` on a worker, if it is a frame that reads alone.
    pub fn submit(&self, env: Arc<Envelope>, codecs: &Arc<Codecs>) -> Pending {
        let reads_alone = match &env.record {
            Record::Frame {
                direction: Direction::In,
                origin,
                channel,
                ..
            } => codecs.reads_alone(origin, channel),
            Record::Frame { .. }
            | Record::Began { .. }
            | Record::Stopped { .. }
            | Record::OrderIntent { .. }
            | Record::OrderOutcome { .. }
            | Record::Forecast { .. }
            | Record::EconomicDecision { .. }
            | Record::Word { .. } => false,
        };
        if !reads_alone {
            return Pending(Answer::Now);
        }
        let (answer, later) = mpsc::sync_channel(1);
        let job = Job {
            env,
            codecs: Arc::clone(codecs),
            answer,
        };
        match &self.jobs {
            Some(jobs) if jobs.send(job).is_ok() => Pending(Answer::Later(later)),
            Some(_) | None => Pending(Answer::Now),
        }
    }
}

impl Drop for Pool {
    fn drop(&mut self) {
        // The workers end when the queue does.
        self.jobs.take();
        for worker in self.workers.drain(..) {
            let _ = worker.join();
        }
    }
}

fn decode_jobs(queue: &Mutex<Receiver<Job>>) {
    loop {
        let job = match queue.lock().map(|queue| queue.recv()) {
            Ok(Ok(job)) => job,
            Ok(Err(mpsc::RecvError)) | Err(_) => return,
        };
        let Record::Frame {
            origin,
            channel,
            account,
            stream_id,
            payload,
            ..
        } = &job.env.record
        else {
            let _ = job.answer.send(Made::Fold);
            continue;
        };
        // A decoder that panics here panics again when the fold decodes the frame itself, on
        // the fold's thread, where it stops the fold as it always has; this worker goes on.
        let made = match catch_unwind(AssertUnwindSafe(|| {
            Predecoded::of(&job.codecs, origin, channel, account, *stream_id, payload)
        })) {
            Ok(Some(decoded)) => Made::Decoded(decoded),
            Ok(None) | Err(_) => Made::Fold,
        };
        let _ = job.answer.send(made);
    }
}
