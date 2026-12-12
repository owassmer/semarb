//! A nonblocking socket is nonblocking *after* DNS, connect, TLS, upgrade and
//! subscription. Do that work outside the reactor that owns live sockets.
use super::{LiveWsConn, StopSignal, WakeHandle};
use std::{sync::mpsc, thread};

type ResultOfDial = (usize, Option<u64>, Result<LiveWsConn, String>);
type Job = Box<dyn FnOnce() -> ResultOfDial + Send>;

pub(super) struct Dialer {
    sender: Option<mpsc::Sender<Job>>,
    results: mpsc::Receiver<ResultOfDial>,
    worker: Option<thread::JoinHandle<()>>,
    stop: StopSignal,
    slot: Option<usize>,
}
impl Dialer {
    pub fn new(wake: WakeHandle, stop: &StopSignal) -> Self {
        let (sender, jobs) = mpsc::channel::<Job>();
        let (send, results) = mpsc::channel();
        let worker = thread::Builder::new()
            .name("ws-handshake".into())
            .spawn(move || {
                for job in jobs {
                    let result = job();
                    if send.send(result).is_err() {
                        break;
                    }
                    let _ = wake.wake();
                }
            })
            .expect("spawn WS handshake worker");
        Self {
            sender: Some(sender),
            results,
            worker: Some(worker),
            stop: stop.clone(),
            slot: None,
        }
    }
    pub fn slot(&self) -> Option<usize> {
        self.slot
    }
    pub fn start(&mut self, slot: usize, job: Job) {
        assert!(self.slot.is_none());
        self.slot = Some(slot);
        if self
            .sender
            .as_ref()
            .expect("running dialer")
            .send(job)
            .is_err()
        {
            self.stop.trigger("ws_dialer_stopped");
        }
    }
    pub fn completed(&mut self) -> Option<ResultOfDial> {
        match self.results.try_recv() {
            Ok(result) => {
                assert_eq!(self.slot.take(), Some(result.0));
                Some(result)
            }
            Err(mpsc::TryRecvError::Empty) => None,
            Err(mpsc::TryRecvError::Disconnected) => {
                self.stop.trigger("ws_dialer_stopped");
                None
            }
        }
    }
}
impl Drop for Dialer {
    fn drop(&mut self) {
        drop(self.sender.take());
        if self
            .worker
            .take()
            .expect("handshake worker")
            .join()
            .is_err()
        {
            self.stop.trigger("ws_dialer_failed");
        }
    }
}
