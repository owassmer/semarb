//! Minimal RFC 959 / RFC 2428 passive FTP client (used for anonymous CME settlement CSV feeds).

use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::TcpStream;
use std::time::Duration;

use crate::tls::connect_tcp_with_timeout;

// classified(measured_machine): bounded FTP object size cap preventing untrusted OOM allocation
/// Maximum retrieved FTP object size (64 MiB).
const MAX_FTP_BODY_BYTES: usize = 64 * 1024 * 1024;

/// Anonymous passive FTP session.
pub struct FtpClient {
    host: String,
    reader: BufReader<TcpStream>,
    timeout: Duration,
}

impl FtpClient {
    pub fn connect_anonymous(host: &str, port: u16, timeout: Duration) -> io::Result<Self> {
        let tcp = connect_tcp_with_timeout(&format!("{host}:{port}"), timeout)?;
        tcp.set_read_timeout(Some(timeout))?;
        tcp.set_write_timeout(Some(timeout))?;
        let mut client = Self {
            host: host.to_owned(),
            reader: BufReader::new(tcp),
            timeout,
        };
        let (code, _) = client.read_reply()?;
        if code != 220 {
            return Err(io::Error::other(format!("FTP greeting code {code}")));
        }
        let (user_code, _) = client.command_expect("USER anonymous", &[230, 331])?;
        if user_code == 331 {
            client.command_expect("PASS anonymous@semarb", &[230])?;
        }
        client.command_expect("TYPE I", &[200])?;
        Ok(client)
    }

    pub fn retrieve(&mut self, path: &str) -> io::Result<Vec<u8>> {
        if path.as_bytes().iter().any(|&b| b == b'\r' || b == b'\n') {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "CRLF forbidden in FTP path",
            ));
        }
        let data_port = self.enter_epsv()?;
        let data = connect_tcp_with_timeout(&format!("{}:{data_port}", self.host), self.timeout)?;
        data.set_read_timeout(Some(self.timeout))?;
        self.command_expect(&format!("RETR {path}"), &[125, 150])?;
        let mut body = Vec::new();
        let mut limited = data.take(u64::try_from(MAX_FTP_BODY_BYTES + 1).expect("fits u64"));
        limited.read_to_end(&mut body)?;
        if body.len() > MAX_FTP_BODY_BYTES {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "FTP payload exceeds MAX_FTP_BODY_BYTES",
            ));
        }
        drop(limited);
        let (done_code, _) = self.read_reply()?;
        if done_code != 226 && done_code != 250 {
            return Err(io::Error::other(format!(
                "FTP RETR completion code {done_code}"
            )));
        }
        Ok(body)
    }

    fn enter_epsv(&mut self) -> io::Result<u16> {
        let (_, text) = self.command_expect("EPSV", &[229])?;
        let (_, after_open) = text
            .split_once("|||")
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "malformed EPSV reply"))?;
        let (port_str, _) = after_open
            .split_once('|')
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "malformed EPSV port"))?;
        port_str
            .parse::<u16>()
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "invalid EPSV port"))
    }

    fn command_expect(&mut self, cmd: &str, ok_codes: &[u16]) -> io::Result<(u16, String)> {
        self.reader
            .get_mut()
            .write_all(format!("{cmd}\r\n").as_bytes())?;
        self.reader.get_mut().flush()?;
        let (code, line) = self.read_reply()?;
        if !ok_codes.contains(&code) {
            return Err(io::Error::other(format!(
                "FTP {cmd} failed with {code}: {line}"
            )));
        }
        Ok((code, line))
    }

    fn read_reply(&mut self) -> io::Result<(u16, String)> {
        let mut first = String::new();
        self.reader.read_line(&mut first)?;
        let fb = first.as_bytes();
        // classified(wire_fact): RFC 959 §4.2 FTP reply code is a 3-digit ASCII prefix
        if fb.len() < 3 || !fb[0].is_ascii_digit() || !fb[1].is_ascii_digit() || !fb[2].is_ascii_digit() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "invalid FTP reply code prefix",
            ));
        }
        let code: u16 = first[..3]
            .parse()
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "bad FTP reply code"))?;
        let is_multiline = fb.get(3) == Some(&b'-');
        let mut last = first;
        if is_multiline {
            let end_prefix = format!("{code} ");
            loop {
                let mut line = String::new();
                if self.reader.read_line(&mut line)? == 0 {
                    return Err(io::Error::new(
                        io::ErrorKind::UnexpectedEof,
                        "EOF inside multiline FTP reply",
                    ));
                }
                let done = line.as_bytes().get(..4) == Some(end_prefix.as_bytes());
                last = line;
                if done {
                    break;
                }
            }
        }
        Ok((code, last))
    }
}
