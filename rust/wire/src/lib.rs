//! The five transports of the capture, each named by its defining document.
//!
//! Every transport declares its capture boundary and its frame kinds (`kind: u8`), opens its
//! stream on [`tape::receipt::Receipt`], records every unit (socket addresses, peer verification,
//! opening exchanges, messages, control frames, partial or malformed extents, and backlog
//! intervals) onto the tape before returning it to its caller, and keeps reusable credentials
//! inside the transport's credential boundary.
//!
//! - [`ws`]: The WebSocket Protocol (RFC 6455), over TLS (no extensions offered).
//! - [`tws`]: IBKR TWS API socket (length-prefixed TCP frames).
//! - [`http1`]: HTTP/1.1 (RFC 9112), over TLS.
//! - [`ftp`]: FTP (RFC 959) passive binary retrieval.
//! - [`ntp`]: NTPv4 datagram (RFC 5905), over UDP.

pub mod auth;
pub mod backlog;
pub mod encoding;
pub mod ftp;
pub mod gzip;
pub mod http1;
pub mod ntp;
pub mod poll;
pub mod sign;
pub mod tls;
pub mod tws;
pub mod ws;
