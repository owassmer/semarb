//! Ordered discovery behind a socket reader. The original receipt is enqueued
//! first. Keep URL discovery, lifecycle decoding and subscription fanout off
//! the reactor, including when a single drain contains thousands of expiries.
use super::{
    clock, enqueue_governing_from_frame, publish_ws_lifecycle_symbols, AsyncTapeSink,
    GoverningQueue, StopSignal, SymbolBus,
};
use std::{
    sync::{mpsc, Arc},
    thread,
};

struct Scan {
    stream: u64,
    stamp: clock::Stamp,
    bytes: Vec<u8>,
}

pub(super) struct Discovery {
    tx: Option<mpsc::SyncSender<Scan>>,
    worker: Option<thread::JoinHandle<()>>,
    stop: StopSignal,
}
impl Discovery {
    pub fn start(
        origin: &str,
        channel: &str,
        account: &str,
        symbols: Arc<SymbolBus>,
        queue: Arc<GoverningQueue>,
        sink: &AsyncTapeSink,
        stop: &StopSignal,
    ) -> Self {
        let (origin, channel, account) =
            (origin.to_owned(), channel.to_owned(), account.to_owned());
        let lag = sink.latency.series(&origin, "stamp_to_discovery");
        let codecs = Arc::clone(sink.codecs());
        // Bounded flow control, not an observation cutoff. Drain to EOF on
        // shutdown rather than abandoning the tail when a worker is stopped.
        let (tx, rx) = mpsc::sync_channel::<Scan>(16384);
        let worker = thread::Builder::new()
            .name("ws-discovery".into())
            .spawn(move || {
                for Scan {
                    stream,
                    stamp,
                    bytes,
                } in rx
                {
                    if bytes.windows(4).any(|w| w == b"http") {
                        enqueue_governing_from_frame(
                            &codecs, &queue, &origin, &channel, &account, stream, &bytes,
                        );
                    }
                    publish_ws_lifecycle_symbols(
                        &codecs, &origin, &channel, &account, stream, &bytes, &symbols,
                    );
                    if let Some(ns) = clock::now().monotonic_ns.checked_sub(stamp.monotonic_ns) {
                        lag.record_ns(ns);
                    }
                }
            })
            .expect("spawn ordered WS discovery");
        Self {
            tx: Some(tx),
            worker: Some(worker),
            stop: stop.clone(),
        }
    }
    pub fn submit(&self, stream: u64, stamp: clock::Stamp, bytes: Vec<u8>) -> bool {
        if self
            .tx
            .as_ref()
            .expect("discovery sender")
            .send(Scan {
                stream,
                stamp,
                bytes,
            })
            .is_err()
        {
            self.stop.trigger("ws_discovery_failed");
            return false;
        }
        true
    }
}
impl Drop for Discovery {
    fn drop(&mut self) {
        drop(self.tx.take());
        if self
            .worker
            .take()
            .expect("discovery worker")
            .join()
            .is_err()
        {
            self.stop.trigger("ws_discovery_failed");
        }
    }
}
