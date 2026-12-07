//! Shared wire record byte encodings, built directly on [`tape::encoding`].
//!
//! Every structured metadata frame (socket addresses, peer verification, partial/malformed
//! extents, backlog statements) is written with `tape::encoding::{put_varint, put_string}` and
//! read back with `tape::encoding::In`, so there is one canonical wire encoding across the desk.

use std::net::SocketAddr;

use tape::encoding::{put_string, put_varint, Fault, In};
use tape::record::{Digest, Stamp, StreamId};

/// Socket endpoints of a connection, recorded immediately upon connect.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Endpoints {
    pub local: String,
    pub peer: String,
}

impl Endpoints {
    pub fn from_addrs(local: SocketAddr, peer: SocketAddr) -> Self {
        Self {
            local: local.to_string(),
            peer: peer.to_string(),
        }
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_string(&mut out, &self.local);
        put_string(&mut out, &self.peer);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = In { bytes };
        let local = input.string()?;
        let peer = input.string()?;
        input.end()?;
        Ok(Self { local, peer })
    }
}

/// Outcome of TLS peer verification recorded for every TLS connection (whether accepted or
/// refused).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PeerOutcome {
    Verified {
        protocol_version: String,
        cipher_suite: String,
    },
    Failed(String),
}

/// Complete record of TLS peer verification: requested SNI, pinned trust store name and digest,
/// every DER certificate presented by the server in wire order, and the verification outcome.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PeerVerification {
    pub server_name: String,
    pub trust_store_name: String,
    pub trust_store_digest: Digest,
    pub presented_chain_der: Vec<Vec<u8>>,
    pub outcome: PeerOutcome,
}

impl PeerVerification {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_string(&mut out, &self.server_name);
        put_string(&mut out, &self.trust_store_name);
        out.extend_from_slice(&self.trust_store_digest.0);
        let chain_len = u64::try_from(self.presented_chain_der.len())
            .expect("chain length in memory fits 64 bits");
        put_varint(&mut out, chain_len);
        for cert in &self.presented_chain_der {
            let cert_len = u64::try_from(cert.len()).expect("cert length fits 64 bits");
            put_varint(&mut out, cert_len);
            out.extend_from_slice(cert);
        }
        match &self.outcome {
            PeerOutcome::Verified {
                protocol_version,
                cipher_suite,
            } => {
                out.push(0);
                put_string(&mut out, protocol_version);
                put_string(&mut out, cipher_suite);
            }
            PeerOutcome::Failed(reason) => {
                out.push(1);
                put_string(&mut out, reason);
            }
        }
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = In { bytes };
        let server_name = input.string()?;
        let trust_store_name = input.string()?;
        let trust_store_digest = input.digest()?;
        let chain_len = usize::try_from(input.varint()?).map_err(|_| Fault::Short)?;
        let mut presented_chain_der = Vec::with_capacity(chain_len.min(64));
        for _ in 0..chain_len {
            let cert_len = usize::try_from(input.varint()?).map_err(|_| Fault::Short)?;
            presented_chain_der.push(input.take(cert_len)?.to_vec());
        }
        let outcome = match input.byte()? {
            0 => PeerOutcome::Verified {
                protocol_version: input.string()?,
                cipher_suite: input.string()?,
            },
            1 => PeerOutcome::Failed(input.string()?),
            other => return Err(Fault::Tag(other)),
        };
        input.end()?;
        Ok(Self {
            server_name,
            trust_store_name,
            trust_store_digest,
            presented_chain_der,
            outcome,
        })
    }
}

/// A partial or malformed unit recorded at its observed extent together with how it ended.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PartialUnit {
    /// Transport-defined fault/ending classification.
    pub reason: String,
    /// Exact bytes observed before the fault or premature end.
    pub observed: Vec<u8>,
}

impl PartialUnit {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_string(&mut out, &self.reason);
        let len = u64::try_from(self.observed.len()).expect("observed length fits 64 bits");
        put_varint(&mut out, len);
        out.extend_from_slice(&self.observed);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = In { bytes };
        let reason = input.string()?;
        let len = usize::try_from(input.varint()?).map_err(|_| Fault::Short)?;
        let observed = input.take(len)?.to_vec();
        input.end()?;
        Ok(Self { reason, observed })
    }
}

/// Statement channel on [`tape::receipt::Receipt::state`] recording an interval during which a
/// stream's reads found unread bytes already pending in its transport or socket buffer.
pub const BACKLOG_CHANNEL: &str = "capture/backlog";

/// One observed backlog interval on a stream (capture layout §3.7).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BacklogInterval {
    pub stream: StreamId,
    pub from: Stamp,
    pub to: Stamp,
    pub reads_with_pending: u64,
    pub max_pending_bytes: u64,
}

impl BacklogInterval {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(56);
        put_varint(&mut out, self.stream.0 .0);
        out.extend_from_slice(&self.from.wall_ns.to_le_bytes());
        out.extend_from_slice(&self.from.monotonic_ns.to_le_bytes());
        out.extend_from_slice(&self.to.wall_ns.to_le_bytes());
        out.extend_from_slice(&self.to.monotonic_ns.to_le_bytes());
        put_varint(&mut out, self.reads_with_pending);
        put_varint(&mut out, self.max_pending_bytes);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Fault> {
        let mut input = In { bytes };
        let stream = StreamId(tape::record::Seq(input.varint()?));
        let from_wall = u64::from_le_bytes(take_8(&mut input)?);
        let from_mono = u64::from_le_bytes(take_8(&mut input)?);
        let to_wall = u64::from_le_bytes(take_8(&mut input)?);
        let to_mono = u64::from_le_bytes(take_8(&mut input)?);
        let reads_with_pending = input.varint()?;
        let max_pending_bytes = input.varint()?;
        input.end()?;
        Ok(Self {
            stream,
            from: Stamp {
                wall_ns: from_wall,
                monotonic_ns: from_mono,
            },
            to: Stamp {
                wall_ns: to_wall,
                monotonic_ns: to_mono,
            },
            reads_with_pending,
            max_pending_bytes,
        })
    }
}

fn take_8(input: &mut In<'_>) -> Result<[u8; 8], Fault> {
    let slice = input.take(8)?;
    let mut arr = [0u8; 8];
    arr.copy_from_slice(slice);
    Ok(arr)
}
