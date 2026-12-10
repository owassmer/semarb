//! Custodian CLI (`capture`).
//!
//! ```text
//! capture DIRECTORY [--public ORIGIN]... [--key ORIGIN=ID_VAR:KEY_VAR]...
//!         [--host ORIGIN=HOST]... [--server CHANNEL=HOST]...
//!         [--tws VERSIONS,MINIMUM,CLIENT_ID]
//!         [--stop-file PATH] [--floor BYTES] [--retain-segments N] [--word PATH]
//! ```

use std::collections::BTreeMap;
use std::env;
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Arc;

use capture::{run, CaptureConfig, StopSignal, TwsConfig};
use wire::credentials::Credentials;
use wire::tls::TrustStore;

const USAGE: &str = "capture DIRECTORY [--public ORIGIN]... [--key ORIGIN=ID_VAR:KEY_VAR]... \
                     [--host ORIGIN=HOST]... [--server CHANNEL=HOST]... \
                     [--tws VERSIONS,MINIMUM,CLIENT_ID] [--stop-file PATH] \
                     [--floor BYTES] [--retain-segments N] [--archive-dir PATH] [--word PATH]";

const DEFAULT_FLOOR: u64 = 1_000_000_000;

fn parse_args() -> Result<CaptureConfig, String> {
    let mut args = env::args().skip(1);
    let directory = PathBuf::from(args.next().ok_or_else(|| USAGE.to_owned())?);

    let mut public_origins = Vec::new();
    let mut credentials = Credentials::new();
    let mut kalshi_rest_host = "external-api.kalshi.com".to_owned();
    let mut kalshi_ws_hosts = Vec::new();
    let mut host_overrides: BTreeMap<String, String> = BTreeMap::new();
    let mut ibkr_addr: Option<String> = None;
    let mut tws_params: Option<(String, u32, u32)> = None;
    let mut stop_file = None;
    let mut disk_floor_bytes = DEFAULT_FLOOR;
    let mut retain_closed_segments = None;
    let mut archive_dir = None;
    let mut word_path = None;

    while let Some(flag) = args.next() {
        let val = args
            .next()
            .ok_or_else(|| format!("{flag} requires a value; {USAGE}"))?;
        match flag.as_str() {
            "--public" => public_origins.push(val),
            "--key" => {
                let Some((origin, vars)) = val.split_once('=') else {
                    return Err(format!("--key {val} is not ORIGIN=ID_VAR:KEY_VAR"));
                };
                let Some((id_var, key_var)) = vars.split_once(':') else {
                    return Err(format!("--key {val} is not ORIGIN=ID_VAR:KEY_VAR"));
                };
                let key_id = env::var(id_var)
                    .map_err(|_| format!("env var {id_var} for {origin} is not set"))?;
                let key_raw = env::var(key_var)
                    .map_err(|_| format!("env var {key_var} for {origin} is not set"))?;
                credentials
                    .add_origin(origin, &key_id, &key_raw)
                    .map_err(|err| format!("credential for {origin}: {err}"))?;
            }
            "--host" => {
                let Some((origin, host)) = val.split_once('=') else {
                    return Err(format!("--host {val} is not ORIGIN=HOST"));
                };
                if origin.is_empty() || host.is_empty() {
                    return Err(format!("--host {val} requires non-empty ORIGIN and HOST"));
                }
                if origin == "kalshi" {
                    kalshi_rest_host = host.to_owned();
                }
                host_overrides.insert(origin.to_owned(), host.to_owned());
            }
            "--server" => {
                let Some((channel, host)) = val.rsplit_once('=') else {
                    return Err(format!("--server {val} is not CHANNEL=HOST"));
                };
                match channel {
                    "kalshi/trade-api/ws/v2" => kalshi_ws_hosts.push(host.to_owned()),
                    "ibkr/tws-api" => ibkr_addr = Some(host.to_owned()),
                    other => {
                        return Err(format!(
                            "unrecognized --server channel {other:?} (supported: \"kalshi/trade-api/ws/v2\", \"ibkr/tws-api\")"
                        ))
                    }
                }
            }
            "--tws" => {
                let parts: Vec<&str> = val.split(',').collect();
                let [versions, minimum, client_id] = parts.as_slice() else {
                    return Err(format!("--tws {val} is not VERSIONS,MINIMUM,CLIENT_ID"));
                };
                let min_v: u32 = minimum
                    .parse()
                    .map_err(|_| format!("--tws minimum {minimum:?} invalid"))?;
                let cid: u32 = client_id
                    .parse()
                    .map_err(|_| format!("--tws client_id {client_id:?} invalid"))?;
                tws_params = Some(((*versions).to_owned(), min_v, cid));
            }
            "--stop-file" => stop_file = Some(PathBuf::from(val)),
            "--floor" => {
                disk_floor_bytes = val
                    .parse()
                    .map_err(|_| format!("--floor {val:?} is not a byte count"))?;
            }
            "--retain-segments" => {
                let n: usize = val
                    .parse()
                    .map_err(|_| format!("--retain-segments {val:?} is not an integer"))?;
                retain_closed_segments = Some(n);
            }
            "--archive-dir" => archive_dir = Some(PathBuf::from(val)),
            "--word" => word_path = Some(PathBuf::from(val)),
            other => return Err(format!("unknown flag {other:?}; {USAGE}")),
        }
    }

    let tws = match (ibkr_addr, tws_params) {
        (Some(addr), Some((versions, minimum, client_id))) => Some(TwsConfig {
            addr,
            versions,
            minimum,
            client_id,
        }),
        (Some(addr), None) => Some(TwsConfig {
            addr,
            versions: "v228..228 +PACEAPI".to_owned(),
            minimum: 228,
            client_id: 11,
        }),
        (None, Some(_)) => {
            return Err("--tws requires --server ibkr/tws-api=HOST:PORT".to_owned());
        }
        (None, None) => None,
    };

    Ok(CaptureConfig {
        directory,
        public_origins,
        credentials: Arc::new(credentials),
        kalshi_rest_host,
        kalshi_ws_hosts,
        host_overrides,
        tws,
        stop_file,
        disk_floor_bytes,
        retain_closed_segments,
        archive_dir,
        word_path,
        trust: Arc::new(TrustStore::webpki_mozilla()),
        enable_feeds: true,
    })
}

fn main() -> ExitCode {
    let config = match parse_args() {
        Ok(c) => c,
        Err(err) => {
            eprintln!("capture: {err}");
            return ExitCode::FAILURE;
        }
    };
    let stop = StopSignal::new();
    match run(config, stop) {
        Ok(reason) => {
            eprintln!("capture: closed cleanly ({reason})");
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("capture: {err}");
            ExitCode::FAILURE
        }
    }
}
