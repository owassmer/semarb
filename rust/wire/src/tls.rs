//! TLS over TCP with explicit, recorded peer verification (`rustls` + `aws-lc-rs`).
//!
//! Every TLS connection wraps `WebPkiServerVerifier` in a recording verifier that captures the
//! exact requested SNI, the pinned trust store's name and SHA-256 digest, the full DER certificate
//! chain presented by the peer, and the validation outcome—even when verification fails—so the
//! transport records peer verification on the tape before returning an error or proceeding.

use std::fmt;
use std::io;
use std::net::{SocketAddr, TcpStream, ToSocketAddrs};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use rustls::client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier};
use rustls::client::WebPkiServerVerifier;
use rustls::crypto::aws_lc_rs;
use rustls::{
    ClientConfig, ClientConnection, DigitallySignedStruct, RootCertStore, SignatureScheme,
    StreamOwned,
};
use rustls_pki_types::{CertificateDer, ServerName, UnixTime};
use sha2::{Digest as _, Sha256};
use tape::record::Digest;

use crate::encoding::{Endpoints, PeerOutcome, PeerVerification};

/// Explicit, versioned trust store for TLS peer verification.
#[derive(Clone)]
pub struct TrustStore {
    name: String,
    digest: Digest,
    roots: Arc<RootCertStore>,
}

impl fmt::Debug for TrustStore {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TrustStore")
            .field("name", &self.name)
            .field("digest", &self.digest)
            .field("root_count", &self.roots.len())
            .finish()
    }
}

impl TrustStore {
    /// Mozilla roots compiled into `webpki-roots`, with an explicit SHA-256 over all anchors.
    pub fn webpki_mozilla() -> Self {
        let mut roots = RootCertStore::empty();
        roots.extend(webpki_roots::TLS_SERVER_ROOTS.iter().cloned());
        let mut hasher = Sha256::new();
        hasher.update(b"webpki-roots\0");
        for anchor in webpki_roots::TLS_SERVER_ROOTS {
            let s_len = u64::try_from(anchor.subject.as_ref().len()).expect("len fits u64");
            hasher.update(s_len.to_le_bytes());
            hasher.update(anchor.subject.as_ref());
            let spki_len =
                u64::try_from(anchor.subject_public_key_info.as_ref().len()).expect("len fits u64");
            hasher.update(spki_len.to_le_bytes());
            hasher.update(anchor.subject_public_key_info.as_ref());
        }
        let mut digest = [0u8; 32];
        digest.copy_from_slice(&hasher.finalize());
        Self {
            name: "webpki-roots".to_owned(),
            digest: Digest(digest),
            roots: Arc::new(roots),
        }
    }

    /// Custom trust store from explicit DER root certificates (used by local reference-server tests
    /// and any origin pinned to a private CA).
    pub fn from_der_roots(
        name: impl Into<String>,
        ders: &[Vec<u8>],
    ) -> Result<Self, rustls::Error> {
        let name = name.into();
        let mut roots = RootCertStore::empty();
        let mut hasher = Sha256::new();
        hasher.update(name.as_bytes());
        hasher.update([0]);
        for der in ders {
            let len = u64::try_from(der.len()).expect("len fits u64");
            hasher.update(len.to_le_bytes());
            hasher.update(der);
            roots.add(CertificateDer::from(der.clone()))?;
        }
        let mut digest = [0u8; 32];
        digest.copy_from_slice(&hasher.finalize());
        Ok(Self {
            name,
            digest: Digest(digest),
            roots: Arc::new(roots),
        })
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn digest(&self) -> Digest {
        self.digest
    }
}

/// Captured verification evidence collected during `rustls` handshake.
#[derive(Debug, Default)]
struct CapturedCerts {
    presented_chain_der: Vec<Vec<u8>>,
    verify_error: Option<String>,
}

/// Wraps `WebPkiServerVerifier` to record the exact presented certificate chain and validation
/// verdict without altering standard WebPKI verification semantics.
#[derive(Debug)]
struct RecordingVerifier {
    inner: Arc<WebPkiServerVerifier>,
    captured: Arc<Mutex<CapturedCerts>>,
}

impl ServerCertVerifier for RecordingVerifier {
    fn verify_server_cert(
        &self,
        end_entity: &CertificateDer<'_>,
        intermediates: &[CertificateDer<'_>],
        server_name: &ServerName<'_>,
        ocsp_response: &[u8],
        now: UnixTime,
    ) -> Result<ServerCertVerified, rustls::Error> {
        let mut chain = Vec::with_capacity(1 + intermediates.len());
        chain.push(end_entity.as_ref().to_vec());
        for cert in intermediates {
            chain.push(cert.as_ref().to_vec());
        }
        let result = self.inner.verify_server_cert(
            end_entity,
            intermediates,
            server_name,
            ocsp_response,
            now,
        );
        let mut guard = self.captured.lock().expect("no panic under cert lock");
        guard.presented_chain_der = chain;
        if let Err(err) = &result {
            guard.verify_error = Some(err.to_string());
        }
        result
    }

    fn verify_tls12_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        self.inner.verify_tls12_signature(message, cert, dss)
    }

    fn verify_tls13_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        self.inner.verify_tls13_signature(message, cert, dss)
    }

    fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
        self.inner.supported_verify_schemes()
    }
}

/// Error returned when establishing a TLS connection, preserving whatever connection addresses
/// and peer verification evidence were already witnessed before failure.
#[derive(Debug)]
pub struct TlsConnectError {
    pub endpoints: Option<Endpoints>,
    pub peer_verification: Option<PeerVerification>,
    pub message: String,
}

impl fmt::Display for TlsConnectError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.message)
    }
}

impl std::error::Error for TlsConnectError {}

/// An established TLS-over-TCP stream with its verified endpoints and peer record.
pub struct TlsConnection {
    pub stream: StreamOwned<ClientConnection, TcpStream>,
    pub endpoints: Endpoints,
    pub peer_verification: PeerVerification,
}

/// Connect TCP to `connect_addr` and complete a verified TLS handshake for `server_name`
/// (HTTP/1.1 ALPN `"http/1.1"`).
pub fn connect_tls(
    connect_addr: &str,
    server_name: &str,
    trust: &TrustStore,
    connect_timeout: Duration,
) -> Result<TlsConnection, Box<TlsConnectError>> {
    let tcp = connect_tcp_with_timeout(connect_addr, connect_timeout).map_err(|err| {
        Box::new(TlsConnectError {
            endpoints: None,
            peer_verification: None,
            message: format!("tcp connect {connect_addr}: {err}"),
        })
    })?;
    let _ = tcp.set_nodelay(true);
    let endpoints = Endpoints::from_addrs(
        tcp.local_addr().map_err(|err| {
            Box::new(TlsConnectError {
                endpoints: None,
                peer_verification: None,
                message: format!("local_addr: {err}"),
            })
        })?,
        tcp.peer_addr().map_err(|err| {
            Box::new(TlsConnectError {
                endpoints: None,
                peer_verification: None,
                message: format!("peer_addr: {err}"),
            })
        })?,
    );

    let provider = Arc::new(aws_lc_rs::default_provider());
    let inner_verifier =
        WebPkiServerVerifier::builder_with_provider(trust.roots.clone(), provider.clone())
            .build()
            .map_err(|err| {
                Box::new(TlsConnectError {
                    endpoints: Some(endpoints.clone()),
                    peer_verification: None,
                    message: format!("tls verifier build: {err}"),
                })
            })?;
    let captured = Arc::new(Mutex::new(CapturedCerts::default()));
    let recorder = Arc::new(RecordingVerifier {
        inner: inner_verifier,
        captured: captured.clone(),
    });
    let mut config = ClientConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()
        .map_err(|err| {
            Box::new(TlsConnectError {
                endpoints: Some(endpoints.clone()),
                peer_verification: None,
                message: format!("tls protocol versions: {err}"),
            })
        })?
        .dangerous()
        .with_custom_certificate_verifier(recorder)
        .with_no_client_auth();
    config.alpn_protocols = vec![b"http/1.1".to_vec()];

    let sni = ServerName::try_from(server_name.to_owned()).map_err(|err| {
        Box::new(TlsConnectError {
            endpoints: Some(endpoints.clone()),
            peer_verification: None,
            message: format!("invalid server name {server_name:?}: {err}"),
        })
    })?;

    let conn = ClientConnection::new(Arc::new(config), sni).map_err(|err| {
        Box::new(TlsConnectError {
            endpoints: Some(endpoints.clone()),
            peer_verification: None,
            message: format!("tls client init: {err}"),
        })
    })?;

    let mut tls_stream = StreamOwned::new(conn, tcp);
    // Complete handshake explicitly so we record peer verification before any application bytes.
    let handshake_res: io::Result<()> = loop {
        if !tls_stream.conn.is_handshaking() {
            break Ok(());
        }
        match tls_stream.conn.complete_io(&mut tls_stream.sock) {
            Ok(_) => {}
            Err(err) => break Err(err),
        }
    };

    let guard = captured.lock().expect("no panic under cert lock");
    let presented_chain_der = guard.presented_chain_der.clone();
    let verify_err = guard.verify_error.clone();
    drop(guard);

    match handshake_res {
        Ok(()) => {
            let protocol_version = match tls_stream.conn.protocol_version() {
                Some(ver) => format!("{ver:?}"),
                None => "unknown".to_owned(),
            };
            let cipher_suite = match tls_stream.conn.negotiated_cipher_suite() {
                Some(cs) => format!("{:?}", cs.suite()),
                None => "unknown".to_owned(),
            };
            let peer_verification = PeerVerification {
                server_name: server_name.to_owned(),
                trust_store_name: trust.name().to_owned(),
                trust_store_digest: trust.digest(),
                presented_chain_der,
                outcome: PeerOutcome::Verified {
                    protocol_version,
                    cipher_suite,
                },
            };
            Ok(TlsConnection {
                stream: tls_stream,
                endpoints,
                peer_verification,
            })
        }
        Err(err) => {
            let reason = match verify_err {
                Some(verr) => format!("{verr} ({err})"),
                None => err.to_string(),
            };
            let peer_verification = PeerVerification {
                server_name: server_name.to_owned(),
                trust_store_name: trust.name().to_owned(),
                trust_store_digest: trust.digest(),
                presented_chain_der,
                outcome: PeerOutcome::Failed(reason.clone()),
            };
            Err(Box::new(TlsConnectError {
                endpoints: Some(endpoints),
                peer_verification: Some(peer_verification),
                message: format!("tls handshake {server_name}: {reason}"),
            }))
        }
    }
}

/// Resolve and connect a TCP stream trying every resolved address until one succeeds.
pub fn connect_tcp_with_timeout(addr: &str, timeout: Duration) -> io::Result<TcpStream> {
    let addrs: Vec<SocketAddr> = addr.to_socket_addrs()?.collect();
    let mut last_err: Option<io::Error> = None;
    for sock_addr in addrs {
        match TcpStream::connect_timeout(&sock_addr, timeout) {
            Ok(stream) => return Ok(stream),
            Err(err) => last_err = Some(err),
        }
    }
    match last_err {
        Some(err) => Err(err),
        None => Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("no socket addresses resolved for {addr:?}"),
        )),
    }
}
