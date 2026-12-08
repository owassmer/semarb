//! A response head (RFC 9112 section 2.1), read as it arrives: its lines handed to the tape as
//! they complete, each credential's value as its marker ([`crate::auth::ResponseLines`]), then
//! its end, a frame with no bytes.
//!
//! The head is held whole as well, because the body that follows is framed by what the head
//! states (RFC 9112 section 6.3): its size is the head's own, and nothing caps it.

use std::io::{self, Read};

use tape::receipt::Shut;

use crate::auth::{line_ending, ResponseLines};
use crate::buffer::Buffer;
use crate::recording::Recording;

/// How reading a head stopped short.
pub(crate) enum HeadFault {
    /// The connection closed within the head: the bytes of its unfinished line.
    Closed { observed: Vec<u8> },
    /// Reading failed, in the transport's words: the bytes of the unfinished line.
    Io { error: io::Error, observed: Vec<u8> },
    /// The tape takes nothing more.
    Tape(Shut),
}

/// The frame kinds a head is handed over in: its lines, and its end.
pub(crate) struct HeadKinds {
    pub(crate) part: u8,
    pub(crate) end: u8,
}

/// Read a response head through its empty line, handing its lines to the tape as they complete,
/// then its end: the head's bytes as they arrived.
pub(crate) fn read_head(
    source: &mut impl Read,
    buffer: &mut Buffer,
    recording: &Recording,
    kinds: &HeadKinds,
) -> Result<Vec<u8>, HeadFault> {
    let mut head = Vec::new();
    let mut lines = ResponseLines::head();
    loop {
        let mut part = Vec::new();
        let mut ended = false;
        while !ended {
            let Some(at) = buffer.available().iter().position(|byte| *byte == b'\n') else {
                break;
            };
            let line = buffer.take(at + 1);
            ended = line_ending(&line).0.is_empty();
            part.extend_from_slice(&lines.on_tape(&line));
            head.extend_from_slice(&line);
        }
        if !part.is_empty() {
            recording
                .received_now(kinds.part, part)
                .map_err(HeadFault::Tape)?;
        }
        if ended {
            recording
                .received_now(kinds.end, Vec::new())
                .map_err(HeadFault::Tape)?;
            return Ok(head);
        }
        match buffer.fill(source) {
            Ok(0) => {
                return Err(HeadFault::Closed {
                    observed: buffer.take_all(),
                })
            }
            Ok(_) => {}
            Err(error) => {
                return Err(HeadFault::Io {
                    error,
                    observed: buffer.take_all(),
                })
            }
        }
    }
}
