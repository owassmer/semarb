//! One ordered preparation lane per public market socket. Preparation owns
//! no View and never advances a cut. The scheduler drops lanes on disconnect
//! or session reset. Only Fold publishes, in physical receipt order.
pub use codec::coinbase::Footprint;
use codec::{coinbase, DecodeError};
use std::sync::Arc;
use tape::record::{Direction, Envelope, Record};
use view::{scoped_key, Event, PreparedBooks};

// This is a statement about effects, NOT subscription eligibility. Even
// before the ACK a completely decoded frame may affect only named books.
// Any possible whole-socket retirement, state change or control is a barrier.
fn effects(events: &[Event]) -> Footprint {
    if events.is_empty() {
        return Footprint::Barrier;
    }
    let mut keys = std::collections::BTreeSet::new();
    for e in events {
        let (Event::BookSnapshot { listing, .. } | Event::BookUpdates { listing, .. }) = e else {
            return Footprint::Barrier;
        };
        keys.insert(scoped_key(listing.id()));
    }
    Footprint::Books(keys.into_iter().collect())
}

pub struct BookLane {
    stream: u64,
    previous: Option<u64>,
    codec: coinbase::BookLane,
}

/// A sealed receipt. The caller cannot swap a payload, a cut or prepared
/// levels independently, even between two otherwise identical sockets.
pub struct Prepared {
    env: Arc<Envelope>,
    footprint: Footprint,
    effects: Footprint,
    decoded: Option<Result<PreparedBooks, DecodeError>>,
}
impl Prepared {
    pub fn effects(&self) -> &Footprint {
        &self.effects
    }
    pub fn envelope(&self) -> &Envelope {
        &self.env
    }
    pub fn footprint(&self) -> &Footprint {
        &self.footprint
    }
    pub(crate) fn into_parts(self) -> (Arc<Envelope>, Option<Result<PreparedBooks, DecodeError>>) {
        (self.env, self.decoded)
    }
}
impl BookLane {
    pub fn new(stream_id: u64) -> Self {
        Self {
            stream: stream_id,
            previous: None,
            codec: coinbase::BookLane::new(stream_id),
        }
    }
    pub fn classify(env: &Envelope) -> Option<u64> {
        let Record::Frame {
            origin,
            channel,
            account,
            kind,
            stream_id,
            ..
        } = &env.record
        else {
            return None;
        };
        (coinbase::BookLane::accepts(origin, channel, account, *kind)
            || codec::pmus::public_market(origin, channel, account, *kind))
        .then_some(*stream_id)
    }
    pub fn reset(env: &Envelope) -> Option<u64> {
        let Record::Frame {
            origin,
            channel,
            direction: Direction::In,
            payload,
            ..
        } = &env.record
        else {
            return None;
        };
        if origin != "capture" || channel != "stream/closed" {
            return None;
        }
        match crate::fold::decode_capture_stream_closed(payload) {
            Ok((o, s)) if o == "coinbase" || o == "polymarket-us" => Some(s),
            Ok(_) | Err(_) => None,
        }
    }
    pub fn footprint(&self) -> Footprint {
        self.codec.footprint()
    }
    pub fn prepare(&mut self, env: Arc<Envelope>) -> Result<Prepared, String> {
        self.prepare_observed(env, |_| ())
    }

    /// Notify only after the complete frame validates, before normalizing
    /// the ladders. Any subsequent worker failure revokes the feed.
    pub fn prepare_observed(
        &mut self,
        env: Arc<Envelope>,
        notify: impl FnOnce(&Footprint),
    ) -> Result<Prepared, String> {
        if Self::classify(&env) != Some(self.stream)
            || self.previous.is_some_and(|seq| seq >= env.seq.0)
        {
            return Err("foreign or regressing book lane receipt".into());
        }
        let Record::Frame {
            direction,
            origin,
            account,
            kind,
            channel,
            payload,
            ..
        } = &env.record
        else {
            return Err("not a public socket".into());
        };
        let pmus = codec::pmus::public_market(origin, channel, account, *kind);
        let (footprint, events) = match direction {
            Direction::Out => {
                if !pmus {
                    self.codec.outbound(payload);
                }
                (Footprint::Barrier, None)
            }
            Direction::In if pmus => (
                Footprint::Barrier,
                Some(codec::pmus::read(
                    codec::pmus::Reader::WsMarkets,
                    channel,
                    account,
                    self.stream,
                    payload,
                )),
            ),
            Direction::In => {
                let (keys, out) = self.codec.inbound(channel, payload);
                (keys, Some(out))
            }
        };
        let effects = match &events {
            Some(Ok(events)) => effects(events),
            Some(Err(_)) | None => Footprint::Barrier,
        };
        notify(&effects);
        let decoded = events.map(|result| result.map(PreparedBooks::new));
        self.previous = Some(env.seq.0);
        Ok(Prepared {
            env,
            footprint,
            effects,
            decoded,
        })
    }
}
