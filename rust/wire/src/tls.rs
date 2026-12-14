//! TLS over TCP (`rustls` + `aws-lc-rs`) with immediate cross-thread socket shutdown.

use std::io;
use std::net::{SocketAddr, TcpStream, ToSocketAddrs};
use std::os::fd::{AsFd, OwnedFd};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

use rustls::{ClientConfig, ClientConnection, RootCertStore, StreamOwned};

use crate::tcp::Stamped;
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

/// Handle allowing another thread to immediately unblock any read/write on a socket.
#[derive(Clone)]
pub struct ShutdownHandle {
    socket: Arc<OwnedFd>,
}

impl AsFd for ShutdownHandle {
    fn as_fd(&self) -> std::os::fd::BorrowedFd<'_> {
        self.socket.as_fd()
    }
}

impl ShutdownHandle {
    pub fn of(socket: &impl AsFd) -> io::Result<Self> {
        Ok(Self {
            socket: Arc::new(socket.as_fd().try_clone_to_owned()?),
        })
    }

    pub fn shut(&self) -> io::Result<()> {
        match rustix::net::shutdown(&*self.socket, rustix::net::Shutdown::Both)
            .map_err(io::Error::from)
        {
            Err(err) if err.kind() == io::ErrorKind::NotConnected => Ok(()),
            res => res,
        }
    }
}

/// Connect over TCP to `addr` within a total `timeout` budget across resolved addresses,
/// stopping immediately if `stop` becomes true between attempts.
pub fn connect_tcp_interruptible(
    addr: &str,
    timeout: Duration,
    stop: &AtomicBool,
) -> io::Result<TcpStream> {
    if stop.load(Ordering::Acquire) {
        return Err(io::Error::new(io::ErrorKind::Interrupted, "stopped"));
    }
    let deadline = Instant::now() + timeout;
    let addrs: Vec<SocketAddr> = addr.to_socket_addrs()?.collect();
    let mut last = None;
    for sa in addrs {
        if stop.load(Ordering::Acquire) {
            return Err(io::Error::new(io::ErrorKind::Interrupted, "stopped"));
        }
        let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
            break;
        };
        if rem.is_zero() {
            break;
        }
        // classified(measured_machine): per-address TCP connect cap across multi-IP DNS endpoints
        let attempt = rem.min(Duration::from_secs(4));
        match TcpStream::connect_timeout(&sa, attempt) {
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
            io::ErrorKind::TimedOut,
            format!("{addr:?} failed to connect within timeout"),
        ),
    })
}

/// Connect over TCP to `addr` with a total connect timeout.
pub fn connect_tcp_with_timeout(addr: &str, timeout: Duration) -> io::Result<TcpStream> {
    let never = AtomicBool::new(false);
    connect_tcp_interruptible(addr, timeout, &never)
}

/// Establish a verified TLS 1.2/1.3 stream over TCP, invoking `on_socket` immediately after TCP
/// connect (BEFORE the TLS handshake begins) so a supervisor can register a [`ShutdownHandle`].
pub fn connect_tls_interruptible<F>(
    addr: &str,
    server_name: &str,
    trust: &TrustStore,
    connect_timeout: Duration,
    read_timeout: Option<Duration>,
    stop: &AtomicBool,
    on_socket: F,
) -> io::Result<StreamOwned<ClientConnection, Stamped>>
where
    F: FnOnce(&TcpStream) -> io::Result<()>,
{
    let tcp = connect_tcp_interruptible(addr, connect_timeout, stop)?;
    let _ = tcp.set_nodelay(true);
    on_socket(&tcp)?;
    if stop.load(Ordering::Acquire) {
        return Err(io::Error::new(io::ErrorKind::Interrupted, "stopped"));
    }
    // Use bounded connect_timeout during the TLS handshake, then switch to read_timeout.
    tcp.set_read_timeout(Some(connect_timeout))?;
    tcp.set_write_timeout(Some(connect_timeout))?;
    let config = trust
        .client_config()
        .map_err(|err| io::Error::other(format!("TLS config: {err}")))?;
    let sni = ServerName::try_from(server_name.to_owned())
        .map_err(|err| io::Error::new(io::ErrorKind::InvalidInput, format!("SNI: {err}")))?;
    let conn = ClientConnection::new(config, sni)
        .map_err(|err| io::Error::other(format!("TLS client: {err}")))?;
    let mut stream = StreamOwned::new(conn, Stamped::new(tcp)?);
    while stream.conn.is_handshaking() {
        if stop.load(Ordering::Acquire) {
            return Err(io::Error::new(io::ErrorKind::Interrupted, "stopped"));
        }
        stream.conn.complete_io(&mut stream.sock)?;
    }
    stream.sock.socket().set_read_timeout(read_timeout)?;
    Ok(stream)
}

/// Establish a verified TLS 1.2/1.3 stream over TCP.
pub fn connect_tls(
    addr: &str,
    server_name: &str,
    trust: &TrustStore,
    connect_timeout: Duration,
    read_timeout: Option<Duration>,
) -> io::Result<StreamOwned<ClientConnection, Stamped>> {
    let never = AtomicBool::new(false);
    connect_tls_interruptible(
        addr,
        server_name,
        trust,
        connect_timeout,
        read_timeout,
        &never,
        |_| Ok(()),
    )
}
