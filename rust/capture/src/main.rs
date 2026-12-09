//! The custodian's program: one run on a tape's directory, carrying out the acts the desk
//! instructs on it, under the keys the operator gives it, until it is asked to stop.
//!
//! ```text
//! capture DIRECTORY CATALOG [--public ORIGIN]... [--key ORIGIN=ID_VAR:KEY_VAR]...
//!         [--server CHANNEL=HOST]... [--stop-file PATH]
//! ```
//!
//! - `--public ORIGIN`: an origin the run reads under no key.
//! - `--key ORIGIN=ID_VAR:KEY_VAR`: a key the run holds for ORIGIN: the identifier the origin
//!   issued it under, in the environment variable ID_VAR, and the key in KEY_VAR, a PEM document or
//!   an Ed25519 key as the base64 of its seed (or of its seed and its public key). A key crosses
//!   only to the socket; the program prints, and the tape holds, its public identifier.
//! - `--server CHANNEL=HOST[:PORT]`: the server a channel the catalog serves at several is
//!   connected to, by its host, or by its host and port where its servers share a host.
//! - `--host ORIGIN=HOST`: the host every channel of ORIGIN the catalog serves at several goes to,
//!   where it is among the channel's servers and the run names no server for the channel itself.
//!   An origin names one host for each transport it serves at different hosts.
//! - `--tws VERSIONS,MINIMUM,CLIENT_ID`: how the run opens a TWS API session with IBKR's gateway:
//!   the API versions it offers (`v100..N +PACEAPI`), the least server version the gateway's reply
//!   must state, and the client identifier its start names.
//! - `--stop-file PATH`: the run stops, in order, once PATH exists.
//! - `--floor BYTES`: the run stops, in order, once the free space of the tape's volume is under
//!   BYTES, so it ends at a stop and never at a failed write (one gigabyte where none is given).
//!
//! The run also stops once its fold has let a record wait five seconds (the watch). A stop that has
//! not finished thirty seconds after it was asked for ends the process, as a crash ends it.

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Arc;
use std::thread;
use std::time::Duration;

use capture::endpoints::served;
use capture::{Carrying, Custodian, Stop, TwsStart};
use codec::rows_description::LoadedCatalog;
use tape::receipt::{Clock, Settings};
use tape::record::{Cut, Digest};
use tape::source::{digest_of_hex, Input, Read, Source};
use tape::this_run;
use wire::ring::Ring;
use wire::sign::KeyText;
use wire::tls::TrustStore;

const USAGE: &str = "capture DIRECTORY CATALOG [--public ORIGIN]... \
                     [--key ORIGIN=ID_VAR:KEY_VAR]... [--server CHANNEL=HOST]... \
                     [--host ORIGIN=HOST]... [--stop-file PATH] [--floor BYTES]";

/// The free space under which a run stops, where the operator names none.
const FLOOR: u64 = 1_000_000_000;

/// What the operator gives a run.
struct Arguments {
    directory: PathBuf,
    catalog: PathBuf,
    public: Vec<String>,
    /// Each key: its origin, and the environment variables of its identifier and of the key.
    keys: Vec<(String, String, String)>,
    servers: BTreeMap<String, String>,
    /// The hosts each origin's channels served at several go to, by the origin.
    hosts: BTreeMap<String, Vec<String>>,
    stop_file: Option<PathBuf>,
    floor: u64,
    tws: Option<TwsStart>,
}

fn arguments() -> Result<Arguments, String> {
    let mut given = env::args().skip(1);
    let usage = || USAGE.to_owned();
    let directory = PathBuf::from(given.next().ok_or_else(usage)?);
    let catalog = PathBuf::from(given.next().ok_or_else(usage)?);
    let mut arguments = Arguments {
        directory,
        catalog,
        public: Vec::new(),
        keys: Vec::new(),
        servers: BTreeMap::new(),
        hosts: BTreeMap::new(),
        stop_file: None,
        floor: FLOOR,
        tws: None,
    };
    while let Some(flag) = given.next() {
        let value = given
            .next()
            .ok_or_else(|| format!("{flag} takes a value; {USAGE}"))?;
        match flag.as_str() {
            "--public" => arguments.public.push(value),
            "--key" => {
                let named = value.split_once('=').and_then(|(origin, variables)| {
                    let (id, key) = variables.split_once(':')?;
                    Some((origin.to_owned(), id.to_owned(), key.to_owned()))
                });
                let Some(named) = named else {
                    return Err(format!("--key {value} is not ORIGIN=ID_VAR:KEY_VAR"));
                };
                arguments.keys.push(named);
            }
            "--server" => {
                // A channel's name may hold `=` (a query of its own); a host never does.
                let Some((channel, host)) = value.rsplit_once('=') else {
                    return Err(format!("--server {value} is not CHANNEL=HOST"));
                };
                arguments
                    .servers
                    .insert(channel.to_owned(), host.to_owned());
            }
            "--host" => {
                let Some((origin, host)) = value.split_once('=') else {
                    return Err(format!("--host {value} is not ORIGIN=HOST"));
                };
                arguments
                    .hosts
                    .entry(origin.to_owned())
                    .or_default()
                    .push(host.to_owned());
            }
            "--stop-file" => arguments.stop_file = Some(PathBuf::from(value)),
            "--tws" => {
                let parts: Vec<&str> = value.split(',').collect();
                let [versions, minimum, client_id] = parts.as_slice() else {
                    return Err(format!("--tws {value} is not VERSIONS,MINIMUM,CLIENT_ID"));
                };
                arguments.tws = Some(TwsStart {
                    versions: (*versions).to_owned(),
                    minimum: minimum
                        .parse()
                        .map_err(|_| format!("--tws: the minimum {minimum} is not a number"))?,
                    client_id: client_id
                        .parse()
                        .map_err(|_| format!("--tws: the client id {client_id} is not a number"))?,
                });
            }
            "--floor" => {
                arguments.floor = value
                    .parse()
                    .map_err(|_| format!("--floor {value} is not a count of bytes"))?;
            }
            other => return Err(format!("no flag {other}; {USAGE}")),
        }
    }
    Ok(arguments)
}

/// A key's text, in its form.
enum KeyForm {
    /// A PEM document (RFC 7468).
    Pem(String),
    /// The base64 of an Ed25519 seed, 32 bytes (RFC 8032 section 5.1.5).
    Seed(String),
    /// The base64 of an Ed25519 seed and its public key, 64 bytes.
    SeedAndPublicKey(String),
}

impl KeyForm {
    /// A key's text, by its form: a PEM document by the first token of its encapsulation boundary,
    /// `-----BEGIN` (RFC 7468 section 2); the base64 of 32 bytes (43 or 44 characters) an Ed25519
    /// seed, and of 64 bytes (86 to 88) a seed and its public key; and the base64 of any other
    /// document a PKCS #8 private key (RFC 5958) without its armor, whose PEM is that base64
    /// between the boundaries of the label `PRIVATE KEY`, in lines of 64 characters (RFC 7468
    /// sections 2 and 10), its algorithm stated by its own identifier.
    fn of(text: &str) -> KeyForm {
        let text = text.trim();
        if text
            .split_once(' ')
            .is_some_and(|(first, _)| first == "-----BEGIN")
        {
            return KeyForm::Pem(text.to_owned());
        }
        match text.len() {
            43 | 44 => KeyForm::Seed(text.to_owned()),
            86..=88 => KeyForm::SeedAndPublicKey(text.to_owned()),
            _ => {
                let lines: Vec<&str> = text
                    .as_bytes()
                    .chunks(64)
                    .map(|line| std::str::from_utf8(line).expect("base64 is ASCII"))
                    .collect();
                KeyForm::Pem(format!(
                    "-----BEGIN PRIVATE KEY-----\n{}\n-----END PRIVATE KEY-----\n",
                    lines.join("\n")
                ))
            }
        }
    }

    fn text(&self) -> KeyText<'_> {
        match self {
            KeyForm::Pem(pem) => KeyText::Pem(pem),
            KeyForm::Seed(seed) => KeyText::Ed25519Seed(seed),
            KeyForm::SeedAndPublicKey(both) => KeyText::Ed25519SeedAndPublicKey(both),
        }
    }
}

/// Ask the run to stop, for this cause, and end the process as a crash ends it where the stop has
/// not finished within thirty seconds.
fn stopping(stop: &Stop, why: &str) {
    stop.request(why);
    thread::spawn(|| {
        thread::sleep(Duration::from_secs(30));
        eprintln!("capture: the stop did not finish within thirty seconds; ending as a crash");
        std::process::exit(3);
    });
}

fn carry() -> Result<Cut, String> {
    let arguments = arguments()?;
    let catalog = fs::read(&arguments.catalog)
        .map_err(|error| format!("the catalog {}: {error}", arguments.catalog.display()))?;
    let channels = LoadedCatalog::from_json_bytes(&catalog)
        .map_err(|error| error.to_string())?
        .channels;
    let endpoint = served(&channels, &arguments.servers, &arguments.hosts)
        .map_err(|error| error.to_string())?;
    let mut ring = Ring::new();
    for (origin, id_variable, key_variable) in &arguments.keys {
        let id = env::var(id_variable).map_err(|_| format!("{id_variable} is not set"))?;
        let key = env::var(key_variable).map_err(|_| format!("{key_variable} is not set"))?;
        ring.hold(origin, KeyForm::of(&key).text(), &id)
            .map_err(|error| format!("the key for {origin}: {error:?}"))?;
    }
    for held in ring.holdings() {
        println!("holding {} under {}", held.origin(), held.fingerprint());
    }
    let run = this_run::run().map_err(|error| format!("this run: {error}"))?;
    let settings = Settings {
        level: 3,
        segment_bytes: 64 << 20,
        mark_every: Duration::from_millis(200),
        hold_bytes: 256 << 20,
        feeds: 1,
    };
    let clock: Clock = Arc::new(this_run::now);
    // What the run states of itself: the source this binary was built from, as its build script
    // embedded it, and the catalog it reads by, by the digest of the bytes read.
    let source = Source {
        program: "capture".to_owned(),
        process: run.process,
        commit: env!("SEMARB_COMMIT").to_owned(),
        clean: env!("SEMARB_CLEAN") == "true",
        sources: digest_of_hex(env!("SEMARB_SOURCES"))
            .ok_or_else(|| "the build stated no digest of its sources".to_owned())?,
        binary: run.binary,
        inputs: vec![Input {
            name: format!("catalog {}", arguments.catalog.display()),
            read: Read::Bytes(Digest::of(&catalog)),
        }],
    };
    let custodian = Custodian::open(
        &arguments.directory,
        &settings,
        run,
        clock,
        &catalog,
        &source,
    )
    .map_err(|error| error.to_string())?;
    println!(
        "run {} on {}, built from {}{}",
        custodian.receipt().run().0 .0,
        arguments.directory.display(),
        source.commit,
        if source.clean { "" } else { " with changes" }
    );
    let stop = custodian.stop();
    let watch = {
        let stop = stop.clone();
        custodian.watch(Duration::from_secs(5), move || {
            stopping(
                &stop,
                "the watch: a record handed over waited five seconds without the fold taking it",
            );
        })
    };
    {
        // The floor: the free space of the tape's volume, looked at every five seconds.
        let stop = stop.clone();
        let directory = arguments.directory.clone();
        let floor = arguments.floor;
        thread::spawn(move || loop {
            // Free space past what 64 bits count is above any floor.
            let under = match rustix::fs::statvfs(&directory) {
                Ok(volume) => volume
                    .f_bavail
                    .checked_mul(volume.f_frsize)
                    .is_some_and(|free| free < floor),
                Err(_) => false,
            };
            if under {
                let why = format!("the floor: the tape's volume has under {floor} bytes free");
                eprintln!("capture: {why}");
                stopping(&stop, &why);
                return;
            }
            thread::sleep(Duration::from_secs(5));
        });
    }
    if let Some(path) = arguments.stop_file {
        let stop = stop.clone();
        thread::spawn(move || {
            while !matches!(path.try_exists(), Ok(true)) {
                thread::sleep(Duration::from_millis(250));
            }
            stopping(&stop, &format!("the stop file {} exists", path.display()));
        });
    }
    let carrying = Carrying {
        public: arguments.public,
        ring,
        endpoint,
        trust: TrustStore::webpki_mozilla(),
        connect_timeout: Duration::from_secs(10),
        io_timeout: Duration::from_secs(15),
        tws: arguments.tws,
    };
    let carried = custodian.carry(carrying).map_err(|error| error.to_string());
    drop(watch);
    carried
}

/// The stack of the thread that runs the run, whose fold walks each tree it reads by calls as deep
/// as the tree is wide in places: a venue's page of thousands of listings overflowed the main
/// thread's eight megabytes in the second run. Reserved, not used, until a tree needs it.
const STACK: usize = 1 << 30;

fn main() -> ExitCode {
    let run = thread::Builder::new()
        .name("custodian".to_owned())
        .stack_size(STACK)
        .spawn(carry);
    let carried = match run {
        Ok(thread) => match thread.join() {
            Ok(carried) => carried,
            Err(_) => Err("the run's thread panicked".to_owned()),
        },
        Err(error) => Err(format!("the run's thread did not start: {error}")),
    };
    match carried {
        Ok(cut) => {
            println!("the run stopped at record {}", cut.next.0);
            ExitCode::SUCCESS
        }
        Err(why) => {
            eprintln!("capture: {why}");
            ExitCode::FAILURE
        }
    }
}
