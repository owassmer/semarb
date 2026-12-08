//! The five transports of the desk's bytes, each named by its defining document.
//!
//! A transport opens its stream on [`tape::receipt::Receipt`] and hands the tape every unit as it
//! arrives or as it is written, in the frame kinds [`codec::transport`] states: what it read, in
//! parts no larger than its read buffer, with each unit's end a frame of its own. So every byte
//! that arrived is on the tape, no unit is too large for it, and [`codec::framing`] reads each
//! unit whole at its end. A unit the desk sends as an act leaves only under a gate
//! ([`tape::gate::Gate`]), on the path [`gate`] states. A credential crosses only to the socket;
//! the tape holds its marker ([`auth`]), and the keys a run holds are found by the digest each
//! marker names ([`ring`]).
//!
//! - [`http1`]: HTTP/1.1 (RFC 9112), over TLS.
//! - [`ws`]: The WebSocket Protocol (RFC 6455), over TLS, with no extension offered.
//! - [`tws`]: the IBKR TWS API socket: length-prefixed units over TCP.
//! - [`ftp`]: FTP (RFC 959), with extended passive mode (RFC 2428).
//! - [`ntp`]: NTPv4 (RFC 5905), one datagram exchange over UDP.

pub mod auth;
mod backlog;
mod buffer;
pub mod ftp;
pub mod gate;
mod head;
pub mod http1;
pub mod ntp;
pub mod poll;
mod recording;
pub mod ring;
pub mod sign;
pub mod tls;
pub mod tws;
pub mod ws;

pub use recording::Opening;
