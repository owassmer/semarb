//! TLS over TCP with the peer's verification recorded (`rustls` with `aws-lc-rs`).
//!
//! Every TLS connection verifies its peer with `WebPkiServerVerifier`, wrapped so that what the
//! verification saw is kept: the server name asked for, the trust store by its name and SHA-256
//! digest, every certificate the peer presented in the order it presented them, and the outcome,
//! a failure included. The transport puts that on the tape before it proceeds or fails.

use std::fmt;
use std::io;
use std::net::{SocketAddr, TcpStream, ToSocketAddrs};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use codec::transport::{Endpoints, PeerOutcome, PeerVerification};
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

/// The roots a peer is verified against, by name and by a SHA-256 over every anchor.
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
    /// The Mozilla roots compiled into `webpki-roots`.
    pub fn webpki_mozilla() -> Self {
        let mut roots = RootCertStore::empty();
        roots.extend(webpki_roots::TLS_SERVER_ROOTS.iter().cloned());
        let mut hasher = Sha256::new();
        hasher.update(b"webpki-roots\0");
        for anchor in webpki_roots::TLS_SERVER_ROOTS {
            let subject = anchor.subject.as_ref();
            hasher.update(
                u64::try_from(subject.len())
                    .expect("a length fits 64 bits")
                    .to_le_bytes(),
            );
            hasher.update(subject);
            let spki = anchor.subject_public_key_info.as_ref();
            hasher.update(
                u64::try_from(spki.len())
                    .expect("a length fits 64 bits")
                    .to_le_bytes(),
            );
            hasher.update(spki);
        }
        let mut digest = [0u8; 32];
        digest.copy_from_slice(&hasher.finalize());
        Self {
            name: "webpki-roots".to_owned(),
            digest: Digest(digest),
            roots: Arc::new(roots),
        }
    }

    /// Roots given as DER certificates, under a name: a private CA, or a test's.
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
            hasher.update(
                u64::try_from(der.len())
                    .expect("a length fits 64 bits")
                    .to_le_bytes(),
            );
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

/// What the verification saw during the handshake.
#[derive(Debug, Default)]
struct Seen {
    presented_chain_der: Vec<Vec<u8>>,
    failure: Option<String>,
}

/// `WebPkiServerVerifier`, keeping the chain the peer presented and the verdict, and verifying
/// exactly as it does.
#[derive(Debug)]
struct KeepingVerifier {
    inner: Arc<WebPkiServerVerifier>,
    seen: Arc<Mutex<Seen>>,
}

impl ServerCertVerifier for KeepingVerifier {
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
        for certificate in intermediates {
            chain.push(certificate.as_ref().to_vec());
        }
        let verdict = self.inner.verify_server_cert(
            end_entity,
            intermediates,
            server_name,
            ocsp_response,
            now,
        );
        let mut seen = self
            .seen
            .lock()
            .expect("no thread panics holding what was seen");
        seen.presented_chain_der = chain;
        if let Err(error) = &verdict {
            seen.failure = Some(error.to_string());
        }
        verdict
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

/// The TLS peer a connection is to: the address it connects to, the name the peer's
/// certificate must carry, the roots it is verified against, and how long the TCP connect may
/// take.
#[derive(Debug, Clone, Copy)]
pub struct Peer<'a> {
    pub connect_addr: &'a str,
    pub server_name: &'a str,
    pub trust: &'a TrustStore,
    pub connect_timeout: Duration,
}

/// A TLS connection that was not made, with what was witnessed before it failed.
#[derive(Debug)]
pub struct TlsConnectError {
    pub endpoints: Option<Endpoints>,
    pub peer_verification: Option<PeerVerification>,
    pub message: String,
}

impl fmt::Display for TlsConnectError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for TlsConnectError {}

/// A TLS connection, its handshake complete, with its endpoints and its peer's verification.
pub struct TlsConnection {
    pub stream: StreamOwned<ClientConnection, TcpStream>,
    pub endpoints: Endpoints,
    pub peer_verification: PeerVerification,
}

fn failed(endpoints: Option<&Endpoints>, message: String) -> Box<TlsConnectError> {
    Box::new(TlsConnectError {
        endpoints: endpoints.cloned(),
        peer_verification: None,
        message,
    })
}

/// Connect over TCP and complete a verified TLS handshake (ALPN `http/1.1`).
pub fn connect_tls(peer: &Peer<'_>) -> Result<TlsConnection, Box<TlsConnectError>> {
    let tcp = connect_tcp_with_timeout(peer.connect_addr, peer.connect_timeout)
        .map_err(|error| failed(None, format!("tcp connect {}: {error}", peer.connect_addr)))?;
    let local = tcp
        .local_addr()
        .map_err(|error| failed(None, format!("the connection's local address: {error}")))?;
    let remote = tcp
        .peer_addr()
        .map_err(|error| failed(None, format!("the connection's peer address: {error}")))?;
    let endpoints = Endpoints::from_addrs(local, remote);
    tcp.set_nodelay(true)
        .map_err(|error| failed(Some(&endpoints), format!("setting TCP_NODELAY: {error}")))?;

    let provider = Arc::new(aws_lc_rs::default_provider());
    let inner =
        WebPkiServerVerifier::builder_with_provider(peer.trust.roots.clone(), provider.clone())
            .build()
            .map_err(|error| failed(Some(&endpoints), format!("building the verifier: {error}")))?;
    let seen = Arc::new(Mutex::new(Seen::default()));
    let verifier = Arc::new(KeepingVerifier {
        inner,
        seen: seen.clone(),
    });
    let mut config = ClientConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()
        .map_err(|error| failed(Some(&endpoints), format!("TLS protocol versions: {error}")))?
        .dangerous()
        .with_custom_certificate_verifier(verifier)
        .with_no_client_auth();
    config.alpn_protocols = vec![b"http/1.1".to_vec()];
    let name = ServerName::try_from(peer.server_name.to_owned()).map_err(|error| {
        failed(
            Some(&endpoints),
            format!("the server name {:?}: {error}", peer.server_name),
        )
    })?;
    let connection = ClientConnection::new(Arc::new(config), name)
        .map_err(|error| failed(Some(&endpoints), format!("the TLS client: {error}")))?;

    let mut stream = StreamOwned::new(connection, tcp);
    // The handshake completes before any application byte, so the peer's verification is known
    // before the transport proceeds.
    let handshake: io::Result<()> = loop {
        if !stream.conn.is_handshaking() {
            break Ok(());
        }
        if let Err(error) = stream.conn.complete_io(&mut stream.sock) {
            break Err(error);
        }
    };
    let seen = std::mem::take(&mut *seen.lock().expect("no thread panics holding what was seen"));
    let verification = |outcome| PeerVerification {
        server_name: peer.server_name.to_owned(),
        trust_store_name: peer.trust.name().to_owned(),
        trust_store_digest: peer.trust.digest().0,
        presented_chain_der: seen.presented_chain_der.clone(),
        outcome,
    };
    match handshake {
        Ok(()) => {
            let version = stream
                .conn
                .protocol_version()
                .expect("a completed handshake has agreed its protocol version");
            let suite = stream
                .conn
                .negotiated_cipher_suite()
                .expect("a completed handshake has agreed its cipher suite");
            let peer_verification = verification(PeerOutcome::Verified {
                protocol_version: format!("{version:?}"),
                cipher_suite: format!("{:?}", suite.suite()),
            });
            Ok(TlsConnection {
                stream,
                endpoints,
                peer_verification,
            })
        }
        Err(error) => {
            let reason = match &seen.failure {
                Some(failure) => format!("{failure} ({error})"),
                None => error.to_string(),
            };
            Err(Box::new(TlsConnectError {
                endpoints: Some(endpoints),
                peer_verification: Some(verification(PeerOutcome::Failed(reason.clone()))),
                message: format!("the TLS handshake with {}: {reason}", peer.server_name),
            }))
        }
    }
}

/// Resolve `addr` and connect over TCP to its addresses in the resolver's order (RFC 6724),
/// until one connects: the connection, or the last address's failure.
/// A second handle on a connection's TCP socket, by which another thread ends every read and
/// write in progress on it: a stop shuts each connection's socket itself, and so never waits on a
/// peer that keeps sending, however slowly.
pub struct ShutdownHandle {
    socket: TcpStream,
}

impl ShutdownHandle {
    /// A handle on this socket.
    pub fn of(socket: &TcpStream) -> io::Result<Self> {
        Ok(Self {
            socket: socket.try_clone()?,
        })
    }

    /// Shut the socket in both directions (shutdown(2), both): a read in progress on it returns
    /// at once, and so does a write, and the connection's owner records what it observed of the
    /// unit in progress and ends its stream. A socket already shut, or whose peer has gone, is
    /// shut: that is no fault.
    pub fn shut(&self) -> io::Result<()> {
        match self.socket.shutdown(std::net::Shutdown::Both) {
            Err(error) if error.kind() == io::ErrorKind::NotConnected => Ok(()),
            shut => shut,
        }
    }
}

pub fn connect_tcp_with_timeout(addr: &str, timeout: Duration) -> io::Result<TcpStream> {
    let addrs: Vec<SocketAddr> = addr.to_socket_addrs()?.collect();
    let mut last = None;
    for socket_addr in addrs {
        match TcpStream::connect_timeout(&socket_addr, timeout) {
            Ok(stream) => return Ok(stream),
            Err(error) => last = Some(error),
        }
    }
    Err(match last {
        Some(error) => error,
        None => io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("{addr:?} resolves to no socket address"),
        ),
    })
}

#[cfg(test)]
mod shutdown_tests {
    use super::ShutdownHandle;
    use std::io::Read as _;
    use std::net::{TcpListener, TcpStream};
    use std::sync::mpsc;
    use std::time::Duration;

    /// A read blocked on a socket whose peer sends nothing, and has no timeout, returns once
    /// another thread shuts the socket; shutting it again is no fault. Control: without the shut,
    /// the read is still waiting when the test looks.
    #[test]
    fn a_shut_socket_ends_the_read_in_progress_on_it() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let mut socket = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let (_peer, _) = listener.accept().unwrap();
        let handle = ShutdownHandle::of(&socket).unwrap();
        let (done, ended) = mpsc::channel();
        let reader = std::thread::spawn(move || {
            let mut byte = [0u8; 1];
            let read = socket.read(&mut byte);
            done.send(()).unwrap();
            read
        });
        assert!(
            ended.recv_timeout(Duration::from_millis(200)).is_err(),
            "the read returned before the socket was shut"
        );
        handle.shut().unwrap();
        ended
            .recv_timeout(Duration::from_secs(5))
            .expect("the read did not return once the socket was shut");
        assert_eq!(reader.join().unwrap().unwrap(), 0);
        handle.shut().unwrap();
    }
}
