//! Real venue authentication and stop-interruptible transports.
//!
//! - [`sign`]: RSA-PSS, Ed25519, and ES256/EdDSA JWT request signers (`aws-lc-rs`).
//! - [`credentials`]: Per-origin credential store keyed directly by `(origin, account_id)`.
//! - [`tls`]: `rustls` TLS over TCP with [`tls::ShutdownHandle`] for immediate stop interruption.
//! - [`poll`]: `WakeablePoll` pipe-backed `poll(2)` wrapper.
//! - [`http1`]: Stop-interruptible HTTPS/1.1 client (chunked, content-length, and close framing).
//! - [`ws`]: Stop-interruptible RFC 6455 WebSocket over TLS.
//! - [`tws`]: IBKR TWS length-prefixed TCP client (`v228..228 +PACEAPI`).
//! - [`ntp`]: RFC 5905 NTPv4 UDP client.
//! - [`ftp`]: RFC 959/2428 passive FTP client.

pub mod credentials;
pub mod ftp;
pub mod http1;
pub mod ntp;
pub mod poll;
pub mod sign;
pub mod tcp;
pub mod tls;
pub mod tws;
pub mod write;
pub mod ws;
