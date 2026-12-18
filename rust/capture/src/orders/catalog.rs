//! Client for Plane 3's mode-`0600` `catalog` Unix domain socket (`CatalogRequest::Pin` ->
//! `CatalogReply::Pinned`).
//!
//! Framing matches `@montuno #2950/#2959`:
//! 1. On connect, the server sends one u32-LE length-prefixed `view::encoding` frame carrying its
//!    [`view::encoding::Forms`] identity; the client verifies exact equality with
//!    [`view::custody::catalog_forms()`] before issuing any request.
//! 2. Each request and reply is one u32-LE length-prefixed `view::encoding` frame of
//!    [`CatalogRequest`] / [`CatalogReply`].
//! 3. Returned [`PinListing`] values are fail-closed validated via [`PinListing::validate`] and
//!    checked against the requested `(origin, listing)` before entering the tape or custody state.

use std::io::{self, Read, Write};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::time::Duration;

use crate::{HandleGuard, StopSignal};
use exact::name::Agreement;
use wire::tls::ShutdownHandle;
use view::custody::{catalog_forms, CatalogReply, CatalogRequest, PinListing};
use view::encoding::{decode_all, Encoded, Forms};

// classified(wire_fact): u32-LE frame length header size in bytes
const FRAME_LEN_BYTES: usize = 4;

// classified(estimated_band): maximum accepted catalog frame payload (64 MiB; covers multi-PDF governing rule chains while bounding malformed socket frames)
const MAX_CATALOG_FRAME_BYTES: usize = 64 * 1024 * 1024;

// classified(measured_machine): bound the local catalog handshake and request write
pub(super) const CATALOG_IO_TIMEOUT: Duration = Duration::from_secs(5);

fn write_frame<W: Write, T: Encoded>(w: &mut W, value: &T) -> io::Result<()> {
    let mut buf = Vec::new();
    value.encode(&mut buf);
    let len = u32::try_from(buf.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "catalog frame exceeds u32"))?;
    w.write_all(&len.to_le_bytes())?;
    w.write_all(&buf)?;
    w.flush()
}

fn read_frame<R: Read, T: Encoded>(r: &mut R) -> io::Result<T> {
    let mut header = [0u8; FRAME_LEN_BYTES];
    r.read_exact(&mut header)?;
    let len = usize::try_from(u32::from_le_bytes(header))
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "catalog frame length overflow"))?;
    if len > MAX_CATALOG_FRAME_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("catalog frame length {len} exceeds maximum {MAX_CATALOG_FRAME_BYTES}"),
        ));
    }
    let mut body = vec![0u8; len];
    r.read_exact(&mut body)?;
    decode_all(&body).map_err(|err| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!("malformed catalog frame: {err}"),
        )
    })
}

/// Persistent client connection to Plane 3's mode-`0600` `catalog` Unix socket, reconnecting
/// transparently if the peer restarts.
pub struct CatalogClient {
    path: PathBuf,
    stop: StopSignal,
    stream: Option<(UnixStream, HandleGuard)>,
}

impl CatalogClient {
    /// Prepare a client targeting `path` (e.g. `<tape_dir>/catalog`). Connects lazily on the
    /// first `pin()` call so startup succeeds even if Plane 3 comes up slightly after custody.
    pub fn new(path: PathBuf, stop: StopSignal) -> Self {
        Self { path, stop, stream: None }
    }

    pub fn fork(&self) -> Self {
        Self::new(self.path.clone(), self.stop.clone())
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    fn connect(&mut self) -> Result<&mut UnixStream, String> {
        if self.stop.is_stopped() {
            return Err("stopping".into());
        }
        if self.stream.is_none() {
            let mut stream = UnixStream::connect(&self.path)
                .map_err(|err| format!("catalog_connect:{err}"))?;
            let guard = self.stop.register(ShutdownHandle::of(&stream)
                .map_err(|err| format!("catalog_shutdown:{err}"))?);
            stream
                .set_read_timeout(Some(CATALOG_IO_TIMEOUT))
                .map_err(|err| format!("catalog_timeout:{err}"))?;
            stream
                .set_write_timeout(Some(CATALOG_IO_TIMEOUT))
                .map_err(|err| format!("catalog_timeout:{err}"))?;
            let server_forms: Forms =
                read_frame(&mut stream).map_err(|err| format!("catalog_handshake:{err}"))?;
            let expected = catalog_forms();
            if server_forms != expected {
                return Err("catalog_forms_mismatch".to_owned());
            }
            // The server holds the request until it covers the watch. A slow
            // catalog is still connected. Stop shuts down even a partial read.
            stream.set_read_timeout(None).map_err(|err| format!("catalog_timeout:{err}"))?;
            self.stream = Some((stream, guard));
        }
        Ok(&mut self.stream.as_mut().expect("connected catalog stream").0)
    }

    /// Fetch and fail-closed validate a [`PinListing`] for `(origin, listing)` from Plane 3, as the
    /// catalog states it once its fold has taken every receipt below `at_least`.
    pub fn pin(&mut self, origin: &str, listing: &Agreement, at_least: u64) -> Result<PinListing, String> {
        let req = CatalogRequest::Pin {
            origin: origin.to_owned(),
            listing: listing.clone(),
            at_least,
        };
        let reply: CatalogReply = match self.send_once(&req) {
            Ok(reply) => reply,
            Err(first_err) => {
                // Reconnect once if a cached Unix socket dropped (e.g. Plane 3 restart).
                self.stream = None;
                match self.send_once(&req) {
                    Ok(reply) => reply,
                    Err(_) => return Err(first_err),
                }
            }
        };
        match reply {
            CatalogReply::Pinned(pin) => {
                let pin = *pin;
                pin.validate().map_err(str::to_owned)?;
                if pin.origin != origin || pin.listing != *listing {
                    return Err("pin_listing_target_mismatch".to_owned());
                }
                Ok(pin)
            }
            CatalogReply::Unknown { why, cut } => Err(format!("catalog_unknown@{cut}:{why}")),
            CatalogReply::Found { .. }
            | CatalogReply::Lowered { .. }
            | CatalogReply::Changes { .. } => Err("catalog_unexpected_reply".to_owned()),
        }
    }

    fn send_once(&mut self, req: &CatalogRequest) -> Result<CatalogReply, String> {
        let stream = self.connect()?;
        if let Err(err) = write_frame(stream, req) {
            self.stream = None;
            return Err(format!("catalog_write:{err}"));
        }
        match read_frame::<_, CatalogReply>(stream) {
            Ok(reply) => Ok(reply),
            Err(err) => {
                self.stream = None;
                Err(format!("catalog_read:{err}"))
            }
        }
    }
}

/// Serve one mode-`0600` `catalog` Unix socket connection using `handler` after emitting
/// [`catalog_forms()`]. Used by tests and embeddable catalog servers.
pub fn serve_catalog_stream<F>(mut stream: UnixStream, handler: &F) -> io::Result<()>
where
    F: Fn(CatalogRequest) -> CatalogReply,
{
    write_frame(&mut stream, &catalog_forms())?;
    loop {
        let req: CatalogRequest = match read_frame(&mut stream) {
            Ok(req) => req,
            Err(err) if err.kind() == io::ErrorKind::UnexpectedEof => return Ok(()),
            Err(err) => return Err(err),
        };
        let reply = handler(req);
        write_frame(&mut stream, &reply)?;
    }
}

#[cfg(test)]
pub(crate) mod test_server {
    use super::*;
    use std::fs;
    use std::os::unix::fs::PermissionsExt;
    use std::os::unix::net::UnixListener;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::Arc;
    use std::thread::{self, JoinHandle};

    /// Loopback mode-`0600` Plane 3 `catalog` Unix socket server for integration drills.
    pub struct LoopbackCatalog {
        path: PathBuf,
        stop: Arc<AtomicBool>,
        handle: Option<JoinHandle<()>>,
    }

    impl LoopbackCatalog {
        pub fn bind<F>(path: PathBuf, handler: F) -> io::Result<Self>
        where
            F: Fn(CatalogRequest) -> CatalogReply + Send + Sync + 'static,
        {
            let _ = fs::remove_file(&path);
            if let Some(parent) = path.parent() {
                fs::create_dir_all(parent)?;
            }
            let listener = UnixListener::bind(&path)?;
            // classified(wire_fact): mode 0600 owner-only Unix socket permissions matching tape::submission
            fs::set_permissions(&path, fs::Permissions::from_mode(0o600))?;
            listener.set_nonblocking(true)?;
            let stop = Arc::new(AtomicBool::new(false));
            let stop_bg = Arc::clone(&stop);
            let handler = Arc::new(handler);
            let handle = thread::Builder::new()
                .name("test-catalog".to_owned())
                .spawn(move || {
                    while !stop_bg.load(Ordering::Relaxed) {
                        match listener.accept() {
                            Ok((stream, _)) => {
                                let _ = stream.set_nonblocking(false);
                                let _ = stream.set_read_timeout(Some(Duration::from_millis(200)));
                                let h = Arc::clone(&handler);
                                let _ = serve_catalog_stream(stream, h.as_ref());
                            }
                            Err(err) if err.kind() == io::ErrorKind::WouldBlock => {
                                thread::sleep(Duration::from_millis(2));
                            }
                            Err(_) => break,
                        }
                    }
                })?;
            Ok(Self {
                path,
                stop,
                handle: Some(handle),
            })
        }
    }

    impl Drop for LoopbackCatalog {
        fn drop(&mut self) {
            self.stop.store(true, Ordering::Relaxed);
            let _ = UnixStream::connect(&self.path);
            if let Some(h) = self.handle.take() {
                let _ = h.join();
            }
            let _ = fs::remove_file(&self.path);
        }
    }
}
