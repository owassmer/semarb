//! Sequence numbers belong to a delivery channel, not to the instrument
//! named by the message. Kalshi has one orderbook subscription per socket;
//! `ok` replies to filter changes share its sequence with the book messages.
use crate::{kalshi, DecodeError, Reader, SessionDecoder};
use serde_json::Value;
use view::Event;

/// A requested, reportable broker time-and-sales callback. Unlike
/// TradeDelivery it supplies neither aggressor nor gateway sending time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReportablePrint {
    pub stream: u64,
    pub request: i32,
    pub event_wall_ns: u64,
    pub resolution_ns: u64,
}

/// Transport fields of the single named regular print in this receipt.
/// A sequence is a publisher coordinate, never a claim of gapless delivery.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TradeDelivery {
    pub stream: u64,
    pub sid: u64,
    pub sequence: Option<u64>,
    pub event_wall_ns: u64,
    pub sending_wall_ns: u64,
    pub resolution_ns: u64,
}
impl TradeDelivery {
    pub(crate) fn from_millis(
        stream: u64,
        sid: u64,
        sequence: Option<u64>,
        event: i64,
        sent: i64,
    ) -> Option<Self> {
        const MS: u64 = 1_000_000;
        if sid == 0 || event <= 0 || sent < event || sequence == Some(0) {
            return None;
        }
        Some(Self {
            stream,
            sid,
            sequence,
            event_wall_ns: event.unsigned_abs().checked_mul(MS)?,
            sending_wall_ns: sent.unsigned_abs().checked_mul(MS)?,
            resolution_ns: MS,
        })
    }
}

#[derive(Debug, Default)]
pub struct Delivery {
    pub retire: bool,
    pub sequenced: bool,
    pub sending_wall_ns: Option<u64>,
}

impl SessionDecoder {
    /// A stream id names one stream of one run, so closing it retires whatever session state any
    /// reader holds for it.
    pub fn close_stream(&mut self, stream: u64) {
        self.tws_v228.close_stream(stream);
        self.kalshi_books.remove(&stream);
        self.kalshi_removed.remove(&stream);
        self.kalshi_use_yes_price.remove(&stream);
    }

    /// Frames already in transit when a subscription is withdrawn still
    /// consume sequence numbers. They cannot recreate the withdrawn book.
    /// Only a stream whose subscription withdrew markets holds a removal set.
    pub fn retain_subscribed(&self, stream: u64, events: &mut Vec<Event>) {
        if let Some(removed) = self.kalshi_removed.get(&stream) {
            events.retain(|event| {
                if let Event::BookSnapshot { listing, .. } | Event::BookUpdates { listing, .. } = event {
                    matches!(std::str::from_utf8(listing.id().code()), Ok(s) if !removed.contains(s))
                } else {
                    true
                }
            });
        }
    }

    /// Called once per decoded delivery, including administrative messages.
    /// A gap retires *all* bases on that subscription. A fresh full snapshot
    /// on the far side of the gap can start a new run, a delta cannot.
    pub fn delivery(
        &mut self,
        origin: &str,
        channel: &str,
        stream: u64,
        raw: &[u8],
        events: &[Event],
    ) -> Result<Delivery, DecodeError> {
        if !matches!(
            self.codecs.reader(origin, channel),
            Ok((Reader::Kalshi(kalshi::Reader::Ws), _))
        ) {
            return Ok(Delivery::default());
        }
        let book = events.iter().any(|e| {
            matches!(
                e,
                Event::BookSnapshot {
                    extent: exact::schema::BookExtent::Full,
                    ..
                } | Event::BookUpdates { .. }
            )
        });
        self.book_delivery(origin, channel, stream, raw, book)
    }

    /// The SBE socket reader has already decoded the integer levels. It
    /// checks exactly the same delivery sequence as a full event decoder.
    pub(crate) fn book_delivery(
        &mut self,
        origin: &str,
        channel: &str,
        stream: u64,
        raw: &[u8],
        book: bool,
    ) -> Result<Delivery, DecodeError> {
        let err = |why| DecodeError::new(origin, channel, why);
        let prior = self.kalshi_books.get(&stream).copied();
        let (sid, seq, sent_ms) = if raw.first() == Some(&b'{') {
            if !book && prior.is_none() {
                return Ok(Delivery::default());
            }
            let v: Value =
                serde_json::from_slice(raw).map_err(|_| err("invalid delivery envelope"))?;
            match v["type"].as_str() {
                Some("unsubscribed") | Some("error") => {
                    self.kalshi_books.remove(&stream);
                    return Ok(Delivery {
                        retire: true,
                        sequenced: false,
                        sending_wall_ns: None,
                    });
                }
                Some("ok") if prior.is_some_and(|(sid, _)| Some(sid) == v["sid"].as_u64()) => {}
                Some("orderbook_delta" | "orderbook_snapshot") if book => {}
                _ => return Ok(Delivery::default()),
            }
            (
                v["sid"].as_u64(),
                v["seq"].as_u64(),
                v["sending_ts_ms"].as_u64(),
            )
        } else if book {
            // The SBE decoder has already checked the schema, template and block.
            let field = |i: usize| {
                raw.get(i..i + 8)
                    .map(|v| u64::from_le_bytes(v.try_into().expect("eight bytes")))
            };
            (field(8), field(16), field(24))
        } else {
            return Ok(Delivery::default());
        };
        let Some((sid, seq)) = sid.zip(seq).filter(|&(s, q)| s > 0 && q > 0) else {
            return Err(err("book delivery lacks subscription or sequence"));
        };
        if prior.is_some_and(|(s, q)| s == sid && q >= seq) {
            return Err(err("replayed or regressing book delivery"));
        }
        self.kalshi_books.insert(stream, (sid, seq));
        Ok(Delivery {
            retire: prior.is_some_and(|(s, q)| s != sid || q.checked_add(1) != Some(seq)),
            sequenced: book,
            sending_wall_ns: sent_ms.and_then(|ms| ms.checked_mul(1_000_000)),
        })
    }
}

// ---- The byte form of this module's state (`view::encoding`), which the fold's snapshot is
// made of. Each statement is checked against its type: a field or variant added and not
// stated here stops the build at the statement that lacks it.
view::encoded_record!(ReportablePrint { stream, request, event_wall_ns, resolution_ns });
