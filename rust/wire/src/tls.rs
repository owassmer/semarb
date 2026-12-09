//! TLS over TCP (`rustls` + `aws-lc-rs`) with immediate cross-thread socket shutdown.

use std::io;
use std::net::{Shutdown, SocketAddr, TcpStream, ToSocketAddrs};
use std::sync::Arc;
use std::time::Duration;

use rustls::{ClientConfig, ClientConnection, RootCertStore, StreamOwned};
use rustls_pki_types::{CertificateDer, ServerName};

/// Root certificates for TLS verification.
#[derive(Clone)]
pub struct TrustStore {
    roots: Arc<RootCertStore>,
}

impl TrustStore {
    pub fn webpki_mozilla() -> Self {
        let mut roots = RootCertStore::empty();
        roots.extend(webpki_roots::TLS_SERVER_ROOTS.iter().cloned());
        Self {
            roots: Arc::new(roots),
        }
    }

    pub fn from_der_roots(ders: &[Vec<u8>]) -> Result<Self, rustls::Error> {
        let mut roots = RootCertStore::empty();
        for der in ders {
            roots.add(CertificateDer::from(der.clone()))?;
        }
        Ok(Self {
            roots: Arc::new(roots),
        })
    }

    pub fn client_config(&self) -> Result<Arc<ClientConfig>, rustls::Error> {
        let provider = Arc::new(rustls::crypto::aws_lc_rs::default_provider());
        let mut config = ClientConfig::builder_with_provider(provider)
            .with_safe_default_protocol_versions()?
            .with_root_certificates(Arc::clone(&self.roots))
            .with_no_client_auth();
        config.alpn_protocols = vec![b"http/1.1".to_vec()];
        Ok(Arc::new(config))
    }
}

/// Handle allowing another thread to immediately unblock any read/write on a TCP socket.
#[derive(Clone)]
pub struct ShutdownHandle {
    socket: Arc<TcpStream>,
}

impl ShutdownHandle {
    pub fn of(socket: &TcpStream) -> io::Result<Self> {
        Ok(Self {
            socket: Arc::new(socket.try_clone()?),
        })
    }

    pub fn shut(&self) -> io::Result<()> {
        match self.socket.shutdown(Shutdown::Both) {
            Err(err) if err.kind() == io::ErrorKind::NotConnected => Ok(()),
            res => res,
        }
    }
}

/// Connect over TCP to `addr` with a per-address connect timeout.
pub fn connect_tcp_with_timeout(addr: &str, timeout: Duration) -> io::Result<TcpStream> {
    let addrs: Vec<SocketAddr> = addr.to_socket_addrs()?.collect();
    let mut last = None;
    for sa in addrs {
        match TcpStream::connect_timeout(&sa, timeout) {
            Ok(sock) => {
                let _ = sock.set_nodelay(true);
                return Ok(sock);
            }
            Err(err) => last = Some(err),
        }
    }
    Err(match last {
        Some(err) => err,
        None => io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("{addr:?} resolved to no socket address"),
        ),
    })
}

/// Establish a verified TLS 1.2/1.3 stream over TCP.
pub fn connect_tls(
    addr: &str,
    server_name: &str,
    trust: &TrustStore,
    connect_timeout: Duration,
    read_timeout: Option<Duration>,
) -> io::Result<StreamOwned<ClientConnection, TcpStream>> {
    let tcp = connect_tcp_with_timeout(addr, connect_timeout)?;
    tcp.set_read_timeout(read_timeout)?;
    tcp.set_write_timeout(Some(connect_timeout))?;
    let config = trust
        .client_config()
        .map_err(|err| io::Error::other(format!("TLS config: {err}")))?;
    let sni = ServerName::try_from(server_name.to_owned())
        .map_err(|err| io::Error::new(io::ErrorKind::InvalidInput, format!("SNI: {err}")))?;
    let conn = ClientConnection::new(config, sni)
        .map_err(|err| io::Error::other(format!("TLS client: {err}")))?;
    let mut stream = StreamOwned::new(conn, tcp);
    while stream.conn.is_handshaking() {
        stream.conn.complete_io(&mut stream.sock)?;
    }
    Ok(stream)
}
