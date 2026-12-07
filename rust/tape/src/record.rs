//! What the tape holds: records, in one order.
//!
//! A world of the desk is a prefix of the tape, and the world changes by one record being
//! appended. A record states one thing that happened at the boundary between the desk and
//! everything else, with when it happened on the writing host's two clocks:
//!
//! - a writer began (a process that puts records on the tape, and what is known of it);
//! - a connection to an origin opened;
//! - bytes arrived on a connection;
//! - the desk put bytes on a connection;
//! - reading of a connection ended, after which nothing arrives on it;
//! - the desk stated something of its own (an instruction, a permission, a clock reading, a keep
//!   rule), in the grammar of one of its own channels.
//!
//! The tape keeps bytes exactly and reads none of them. A channel names a grammar, and the codec
//! of that channel says what its bytes establish. A connection belongs to one channel, and what
//! was asked for on it is the bytes the desk sent on it.

use std::fmt;

use sha2::{Digest as _, Sha256};

/// A record's place in the tape's one order: the number of records before it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Seq(pub u64);

/// One moment on a writing host, on its two clocks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Stamp {
    /// Unix nanoseconds on the host's wall clock.
    pub wall_ns: u64,
    /// Nanoseconds on the monotonic clock the record's writer names. Two stamps are comparable
    /// on it when their writers ran in one boot of one host and name the same clock.
    pub monotonic_ns: u64,
}

/// A SHA-256.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Digest(pub [u8; 32]);

impl fmt::Display for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for byte in self.0 {
            write!(f, "{byte:02x}")?;
        }
        Ok(())
    }
}

impl fmt::Debug for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self}")
    }
}

/// A prefix of the tape: every record before `next`. Its digest commits to each of those
/// records, to the marks among them, and to where each segment that holds them began.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Cut {
    pub next: Seq,
    pub digest: Digest,
}

impl Cut {
    /// The cut before any record. Its digest is the SHA-256 of no bytes.
    pub fn empty() -> Cut {
        let mut bytes = [0u8; 32];
        bytes.copy_from_slice(&Sha256::digest(b""));
        Cut {
            next: Seq(0),
            digest: Digest(bytes),
        }
    }
}

/// The name of a writer on a tape: the place of the record at which it began.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RunId(pub Seq);

/// The name of a connection on a tape: the place of the record that opened it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ConnectionId(pub Seq);

/// A writer of records: one process, from its start to its end.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Run {
    /// The process, as its host numbers it.
    pub process: u64,
    /// The clock its monotonic instants are on, in the writer's own words.
    pub monotonic_clock: String,
    pub identity: Identity,
}

/// What is known of where a writer ran and what it was.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Identity {
    /// A desk binary writing at receipt, which states its host, the boot of that host it ran
    /// in, and the digest of its own executable.
    Desk {
        host: String,
        boot: String,
        binary: Digest,
    },
    /// Known from segments of JSON lines, which state their writer's process and clocks and
    /// nothing of its host, its boot or its program.
    JsonLines,
}

/// A connection: one stream to one origin, on which bytes arrive in the order the origin sent
/// them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Opened {
    /// The writer that holds the connection.
    pub run: RunId,
    /// Who is at the other end.
    pub origin: String,
    /// The grammar its bytes are in.
    pub channel: String,
    /// Where it was opened to, as the transport names it.
    pub endpoint: String,
}

/// Bytes as a connection delivered them: text or binary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Frame {
    Text(String),
    Binary(Vec<u8>),
}

impl Frame {
    /// The frame's bytes. A text frame's are its UTF-8.
    pub fn bytes(&self) -> &[u8] {
        match self {
            Frame::Text(text) => text.as_bytes(),
            Frame::Binary(bytes) => bytes,
        }
    }
}

/// Why reading of a connection ended.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Why {
    /// The desk stopped reading, by its own rule.
    Desk,
    /// The origin closed the connection.
    Origin,
    /// The transport failed, in the transport's words.
    Failed(String),
}

/// What a record states.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum What {
    Began(Run),
    Opened(Opened),
    Received {
        connection: ConnectionId,
        frame: Frame,
    },
    Sent {
        connection: ConnectionId,
        frame: Frame,
    },
    /// Nothing is received on the connection after this record.
    Ended {
        connection: ConnectionId,
        why: Why,
    },
    /// The desk's own statement, by the writer that made it, on one of the desk's own channels.
    Stated {
        run: RunId,
        channel: String,
        bytes: Vec<u8>,
    },
}

/// One record of the tape.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Record {
    pub seq: Seq,
    /// When it happened: a frame's receipt, the hand of bytes to the transport, a statement's
    /// making.
    pub at: Stamp,
    pub what: What,
}
