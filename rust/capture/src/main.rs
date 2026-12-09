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
//! - `--server CHANNEL=HOST[:PORT]`: a server the run opens a connection to for CHANNEL, by its
//!   host, or by its host and port where its servers share a host. Each one named opens a
//!   connection of its own, in order: two servers give a connection to each, and one server named
//!   twice gives two connections to it, so a channel is carried on several connections at once.
//!   The run states every connection it opens, before any act on it.
//! - `--host ORIGIN=HOST`: the host every channel of ORIGIN the catalog serves at several goes to,
//!   where it is among the channel's servers and the run names no server for the channel itself.
//!   An origin names one host for each transport it serves at different hosts.
//! - `--tws VERSIONS,MINIMUM,CLIENT_ID`: how the run opens a TWS API session with IBKR's gateway:
//!   the API versions it offers (`v100..N +PACEAPI`), the least server version the gateway's reply
//!   must state, and the client identifier its start names.
//! - `--stop-file PATH`: the run stops, in order, once PATH exists.
//! - `--floor BYTES`: the run stops, in order, once the free space of the tape's volume is under
//!   BYTES, so it ends at a stop and never at a failed write (one gigabyte where none is given).
//! - `--word PATH`: the word the run was started on to act, which it states at its beginning beside
//!   its holdings: a JSON object with the principal's words as he said them (`said`), when and
//!   where he said them as the record of that conversation states it (`at`, `given_in`), the bound
//!   (`bound`: `asset`, a `registry` and a `code`, and `loss`, a positive decimal), and the origins
//!   that may act (`acting`). Each acting origin goes under the run's key for it, or under none
//!   where the run reads it under none; an origin the run carries neither way, or holds two keys
//!   for, refuses the run. A run started on no word carries no act whose effect outlives its
//!   sending. The file is among the inputs the run states it reads by.
//!
//! The run also stops once its fold has let a record wait five seconds (the watch). A stop that has
//! not finished thirty seconds after it was asked for ends the process, as a crash ends it.

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;
use std::thread;
use std::time::Duration;

use capture::endpoints::served;
use capture::{Carrying, Custodian, Stop, TwsStart};
use codec::rows_description::LoadedCatalog;
use exact::description::Code;
use exact::instruct::{Bound, Holding, Word};
use exact::num::{Mag, PosMag, PosQ};
use exact::opt::Opt;
use exact::text::Text;
use serde_json::Value;
use tape::receipt::{Clock, Settings};
use tape::record::{Cut, Digest};
use tape::source::{digest_of_hex, Input, Read, Source};
use tape::this_run;
use wire::ring::Ring;
use wire::sign::KeyText;
use wire::tls::TrustStore;

const USAGE: &str = "capture DIRECTORY CATALOG [--public ORIGIN]... \
                     [--key ORIGIN=ID_VAR:KEY_VAR]... [--server CHANNEL=HOST]... \
                     [--host ORIGIN=HOST]... [--stop-file PATH] [--floor BYTES] [--word PATH]";

/// The free space under which a run stops, where the operator names none.
const FLOOR: u64 = 1_000_000_000;

/// What the operator gives a run.
struct Arguments {
    directory: PathBuf,
    catalog: PathBuf,
    public: Vec<String>,
    /// Each key: its origin, and the environment variables of its identifier and of the key.
    keys: Vec<(String, String, String)>,
    /// The servers each channel's connections go to, by the channel, in the order named: one
    /// connection for each.
    servers: BTreeMap<String, Vec<String>>,
    /// The hosts each origin's channels served at several go to, by the origin.
    hosts: BTreeMap<String, Vec<String>>,
    stop_file: Option<PathBuf>,
    floor: u64,
    tws: Option<TwsStart>,
    word: Option<PathBuf>,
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
        word: None,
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
                    .entry(channel.to_owned())
                    .or_default()
                    .push(host.to_owned());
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
            "--word" => arguments.word = Some(PathBuf::from(value)),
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

/// A positive decimal written with digits and at most one point, as the positive rational it is.
fn positive_decimal(written: &str) -> Option<PosQ> {
    let (whole, fraction) = match written.split_once('.') {
        Some(parts) => parts,
        None => (written, ""),
    };
    if whole.is_empty()
        || !whole
            .bytes()
            .chain(fraction.bytes())
            .all(|b| b.is_ascii_digit())
    {
        return None;
    }
    let numer: u64 = match format!("{whole}{fraction}").parse() {
        Ok(numer) => numer,
        Err(_) => return None,
    };
    let places = match u32::try_from(fraction.len()) {
        Ok(places) => places,
        Err(_) => return None,
    };
    let denom = 10u64.checked_pow(places)?;
    Some(PosQ::of(
        PosMag::from_mag(Mag::from_u64(numer))?,
        PosMag::from_mag(Mag::from_u64(denom))?,
    ))
}

/// The word a run is started on, read from the file the operator writes it in, each acting origin
/// under the run's key for it, or under none where the run reads it under none.
fn word_of(path: &Path, bytes: &[u8], ring: &Ring, public: &[String]) -> Result<Word, String> {
    let refused = |why: &str| format!("the word {}: {why}", path.display());
    let value: Value =
        serde_json::from_slice(bytes).map_err(|error| refused(&error.to_string()))?;
    let text_at = |at: &[&str]| -> Result<Text, String> {
        let mut node = &value;
        for key in at {
            node = node
                .get(*key)
                .ok_or_else(|| refused(&format!("it states no {}", at.join("."))))?;
        }
        node.as_str()
            .map(|text| Text::from_bytes(text.as_bytes()))
            .ok_or_else(|| refused(&format!("its {} is not text", at.join("."))))
    };
    let loss_written = text_at(&["bound", "loss"])?;
    let loss = match std::str::from_utf8(loss_written.bytes()) {
        Ok(written) => positive_decimal(written),
        Err(_) => None,
    }
    .ok_or_else(|| refused("its bound's loss is not a positive decimal"))?;
    let origins = value
        .get("acting")
        .and_then(Value::as_array)
        .ok_or_else(|| refused("it states no list of acting origins"))?;
    let mut acting = Vec::new();
    for origin in origins {
        let origin = origin
            .as_str()
            .ok_or_else(|| refused("an acting origin is not text"))?;
        let keys: Vec<&str> = ring
            .holdings()
            .filter(|held| held.origin() == origin)
            .map(|held| held.fingerprint())
            .collect();
        let credential = match keys.as_slice() {
            [key] => Opt::Some {
                value: Text::from_bytes(key.as_bytes()),
            },
            [] if public.iter().any(|read| read == origin) => Opt::None,
            [] => {
                return Err(refused(&format!(
                    "the run carries no scope of {origin}, under a key or none"
                )))
            }
            _ => {
                return Err(refused(&format!(
                    "the run holds several keys for {origin}; a word names one holding"
                )))
            }
        };
        acting.push(Holding {
            origin: Text::from_bytes(origin.as_bytes()),
            credential,
        });
    }
    Ok(Word {
        said: text_at(&["said"])?,
        at: text_at(&["at"])?,
        given_in: text_at(&["given_in"])?,
        bound: Bound {
            asset: Code {
                registry: text_at(&["bound", "asset", "registry"])?,
                code: text_at(&["bound", "asset", "code"])?,
            },
            loss,
        },
        acting,
    })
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
    // The places of each act's unit the custodian writes, as the catalog's rows carry them.
    let places = intake::recording::Carrying::of(&catalog).map_err(|error| format!("{error:?}"))?;
    let connections = served(&channels, &arguments.servers, &arguments.hosts)
        .map_err(|error| error.to_string())?;
    for connection in &connections {
        println!(
            "opening {} {} at {} #{}",
            connection.origin, connection.channel, connection.server, connection.ordinal
        );
    }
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
    let word = match &arguments.word {
        Some(path) => {
            let bytes =
                fs::read(path).map_err(|error| format!("the word {}: {error}", path.display()))?;
            let word = word_of(path, &bytes, &ring, &arguments.public)?;
            println!(
                "started on the word {} given {}, acting under {} holdings",
                path.display(),
                String::from_utf8_lossy(word.at.bytes()),
                word.acting.len()
            );
            Some((path.clone(), bytes, word))
        }
        None => None,
    };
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
        inputs: {
            let mut inputs = vec![Input {
                name: format!("catalog {}", arguments.catalog.display()),
                read: Read::Bytes(Digest::of(&catalog)),
            }];
            if let Some((path, bytes, _)) = &word {
                inputs.push(Input {
                    name: format!("word {}", path.display()),
                    read: Read::Bytes(Digest::of(bytes)),
                });
            }
            inputs
        },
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
        connections,
        trust: TrustStore::webpki_mozilla(),
        connect_timeout: Duration::from_secs(10),
        io_timeout: Duration::from_secs(15),
        tws: arguments.tws,
        word: word.map(|(_, _, word)| word),
        places,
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
