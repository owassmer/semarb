//! Only the first operation after handoff consults recovery again.
use super::{Control, Delivery, Key, Recovery, Sockets};
use crate::AsyncTapeSink;
use intake::book_cells::SocketCells;
use std::collections::BTreeSet;
use std::io;
use std::sync::Arc;
use tape::record::{Direction, Envelope, Record};
use tape::retention::StorageClass;
use view::Event;

pub(crate) struct Socket {
    live: Option<Box<SocketCells>>,
    pending: Option<(Arc<Recovery>, Key)>,
}

impl Socket {
    pub(crate) fn open(
        sink: &AsyncTapeSink,
        origin: &str,
        channel: &str,
        account: &str,
        stream_id: u64,
    ) -> Option<Self> {
        let cells = sink.cells()?;
        if let Some(run) = sink.recovery.as_ref().filter(|r| !r.ready()) {
            if sink.codecs().binding(origin, channel).is_err() {
                return None;
            }
            run.codecs.get_or_init(|| Arc::clone(sink.codecs()));
            let key = (origin.to_owned(), stream_id, channel.to_owned());
            if run.stage(Delivery::Control(Control::Open(
                key.clone(),
                account.to_owned(),
            ))) {
                return Some(Self {
                    live: None,
                    pending: Some((Arc::clone(run), key)),
                });
            }
        }
        let socket = SocketCells::of(
            Arc::clone(cells),
            Arc::clone(sink.codecs()),
            Arc::clone(sink.guards()),
            origin,
            channel,
            account,
            stream_id,
        )?;
        Some(Self {
            live: Some(Box::new(socket)),
            pending: None,
        })
    }

    fn owner(&mut self) -> &mut SocketCells {
        if let Some((run, key)) = self.pending.take() {
            self.live = run
                .state
                .lock()
                .expect("market recovery")
                .handoff
                .remove(&key);
        }
        self.live.as_deref_mut().expect("live socket at handoff")
    }

    pub(crate) fn deliver(&mut self, env: &Arc<Envelope>) -> Vec<(u64, Event)> {
        if let Some((run, _)) = &self.pending {
            if run.stage(Delivery::Frame(Arc::clone(env))) {
                return Vec::new();
            }
        }
        deliver(self.owner(), env)
    }

    pub(crate) fn unsubscribed(&mut self, symbols: &BTreeSet<String>) {
        if let Some((run, key)) = &self.pending {
            if run.stage(Delivery::Control(Control::Unsubscribe(
                key.clone(),
                symbols.clone(),
            ))) {
                return;
            }
        }
        self.owner().unsubscribed(symbols);
    }
}

impl Drop for Socket {
    fn drop(&mut self) {
        if let Some((run, key)) = &self.pending {
            if !run.stage(Delivery::Control(Control::Close(key.clone()))) {
                // A silent socket still owns the withdrawal of all its books.
                self.owner();
            }
        }
    }
}

fn deliver(socket: &mut SocketCells, env: &Envelope) -> Vec<(u64, Event)> {
    let Record::Frame {
        direction, payload, ..
    } = &env.record
    else {
        unreachable!("socket delivery must be a frame")
    };
    match direction {
        Direction::In => socket.frame(payload, env.seq.0, env.stamp),
        Direction::Out => socket.outbound(payload, env.seq.0, env.stamp),
    }
    socket.take_stated()
}

impl Recovery {
    pub(super) fn frame(&self, sockets: &mut Sockets, env: &Envelope) -> io::Result<()> {
        let Record::Frame {
            origin,
            channel,
            stream_id,
            ..
        } = &env.record
        else {
            return Err(io::Error::other("staged delivery is not a frame"));
        };
        let key = (origin.clone(), *stream_id, channel.clone());
        let socket = sockets
            .get_mut(&key)
            .ok_or_else(|| io::Error::other("staged frame without socket"))?;
        for (source, event) in deliver(socket, env) {
            let record = intake::lifecycle::encode_record(*stream_id, source, &event);
            self.writer
                .ingest(tape::clock::now(), record, StorageClass::Permanent)?;
        }
        Ok(())
    }
}
