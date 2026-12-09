//! A transport's record of one stream on the tape.

use tape::receipt::{Clock, Entered, Receipt, Shut, Stream};
use tape::record::{Frame, Seq, Stamp, StreamId, Why};

use codec::transport::{PartialUnit, PART_BYTES};

/// What a stream is opened under, as the tape states it: the origin it is to, the channel it
/// carries, and the endpoint it reaches; and which of the run's connections to that endpoint on
/// the channel it is, by its ordinal from 0, which every act it carries names.
#[derive(Debug, Clone, Copy)]
pub struct Opening<'a> {
    pub origin: &'a str,
    pub channel: &'a str,
    pub endpoint: &'a str,
    pub ordinal: u64,
}

/// The tape's stream, held open by the transport that writes it, and the tape's own clock, which
/// every stamp the transport writes is a reading of: the opening, each part at its read's return,
/// a sent unit's parts at the reading that permitted it and its end after the write returned.
pub(crate) struct Recording {
    stream: Option<Stream>,
    clock: Clock,
}

impl Recording {
    /// Open the stream, over `transport`, at a reading of the tape's clock.
    pub(crate) fn open(
        receipt: &Receipt,
        opening: &Opening<'_>,
        transport: &str,
    ) -> Result<Self, Shut> {
        let clock = receipt.clock();
        let stream = receipt.open(
            opening.origin,
            opening.channel,
            transport,
            opening.endpoint,
            clock(),
        )?;
        Ok(Self {
            stream: Some(stream),
            clock,
        })
    }

    /// A reading of the clock.
    pub(crate) fn now(&self) -> Stamp {
        (self.clock)()
    }

    /// Whether the stream is still open.
    pub(crate) fn is_open(&self) -> bool {
        self.stream.is_some()
    }

    /// Enter a write on the stream: refused where the stream has ended or the tape's run has
    /// begun to stop, which then waits for the entry to be left.
    pub(crate) fn enter(&self) -> Result<Entered, Shut> {
        match &self.stream {
            Some(stream) => stream.enter(),
            None => Err(Shut::Closed),
        }
    }

    /// The stream's name, while it is open.
    pub(crate) fn name(&self) -> Option<StreamId> {
        self.stream.as_ref().map(Stream::name)
    }

    fn stream(&self) -> &Stream {
        self.stream
            .as_ref()
            .expect("a transport records only on a stream it holds open")
    }

    /// A frame the stream received, at `at`.
    pub(crate) fn received(&self, kind: u8, bytes: Vec<u8>, at: Stamp) -> Result<Seq, Shut> {
        self.stream().received(Frame { kind, bytes }, at)
    }

    /// A frame the stream received, now.
    pub(crate) fn received_now(&self, kind: u8, bytes: Vec<u8>) -> Result<Seq, Shut> {
        self.received(kind, bytes, self.now())
    }

    /// A frame the transport sent, at `at`.
    pub(crate) fn sent(&self, kind: u8, bytes: Vec<u8>, at: Stamp) -> Result<Seq, Shut> {
        self.stream().sent(Frame { kind, bytes }, at)
    }

    /// A unit's bytes the transport sent, as frames of `kind` no larger than a part, all at
    /// `at`: the record of the first, where the unit has any bytes.
    pub(crate) fn sent_parts(
        &self,
        kind: u8,
        bytes: &[u8],
        at: Stamp,
    ) -> Result<Option<Seq>, Shut> {
        let mut first = None;
        for part in bytes.chunks(PART_BYTES) {
            let seq = self.sent(kind, part.to_vec(), at)?;
            first.get_or_insert(seq);
        }
        Ok(first)
    }

    /// A fault the transport observed, as a frame of its `kind` for one: in its words, with the
    /// bytes it read and had not handed over.
    pub(crate) fn fault(&self, kind: u8, reason: &str, observed: Vec<u8>) -> Result<Seq, Shut> {
        let unit = PartialUnit {
            reason: reason.to_owned(),
            observed,
        };
        self.received_now(kind, unit.encode())
    }

    /// End the stream now, and why.
    pub(crate) fn end(&mut self, why: Why) -> Result<Seq, Shut> {
        let at = self.now();
        self.end_at(why, at)
    }

    /// End the stream at `at`, and why.
    pub(crate) fn end_at(&mut self, why: Why, at: Stamp) -> Result<Seq, Shut> {
        let stream = self
            .stream
            .take()
            .expect("a transport ends only a stream it holds open");
        stream.end(why, at)
    }
}
