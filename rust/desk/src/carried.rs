//! What the custodian's live run carries of what the desk records the markets by, and what the run
//! is owed: the desk keeps the run carrying its whole recording set ([`intake::recording`]), from
//! the tape alone.
//!
//! Each act of the set is carried, owed, or not to be asked again in the run. An act is carried
//! from its instruction's admission: while it awaits its tie and its use; once its write went
//! whole, an exchange for the rest of the run (it was asked and answered), and a subscription for
//! as long as the stream it went on is open. It is owed where the run has admitted no instruction
//! of it, and again where its instruction lapsed without carrying it (its deadline passed untied,
//! its tie came late, its right was withheld or its write failed, its deadline could never be
//! met) or where its subscription's stream ended.
//!
//! An act owed again waits first: not at all after a subscription that stayed open a minute or
//! more, and otherwise for a wait that doubles with each lapse in a row, from a second to ten
//! minutes, so an act the run cannot carry costs a few instructions an hour and no more. An act the
//! fold refuses is not asked again in the run, since its claim's law does not hold of it and asking
//! again would not change that.

use std::collections::{BTreeMap, BTreeSet};
use std::string::FromUtf8Error;
use std::time::{Duration, Instant};

use exact::instruct::{Intent, Returned};
use exact::num::Mag;
use exact::opt::Opt;
use exact::schema::Digest;
use exact::view::{Gave, Judged, Verdict, View};
use intake::fold::Took;
use intake::recording::{Act, Opens};
use intake::statement;
use tape::record::What;

/// How long a subscription stays open for its end to count as no lapse.
const LIVED: Duration = Duration::from_secs(60);

/// The longest an act owed again waits.
const LONGEST: Duration = Duration::from_secs(600);

/// An act, by what it is: the origin and channel it goes on, the key it goes under or none, and
/// its frame's bytes.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Key {
    origin: String,
    channel: String,
    credential: Option<String>,
    frame: Vec<u8>,
}

impl Key {
    /// The key of an act of the recording set, in a scope.
    pub fn of(origin: &str, credential: Option<&str>, act: &Act) -> Key {
        Key {
            origin: origin.to_owned(),
            channel: act.channel.clone(),
            credential: credential.map(str::to_owned),
            frame: statement::bytes_of(&act.frame),
        }
    }

    /// The key of an act the view keeps, where each of its names is text.
    fn of_intent(intent: &Intent) -> Result<Key, FromUtf8Error> {
        let written = |bytes: &[u8]| String::from_utf8(bytes.to_vec());
        Ok(Key {
            origin: written(intent.origin.bytes())?,
            channel: written(intent.channel.bytes())?,
            credential: match &intent.credential {
                Opt::Some { value } => Some(written(value.bytes())?),
                Opt::None => None,
            },
            frame: statement::bytes_of(&intent.frame),
        })
    }
}

/// An act of the recording set, in the scope it is asked under.
#[derive(Clone)]
pub struct Wanted {
    pub origin: String,
    pub credential: Option<String>,
    pub act: Act,
}

/// Where an act stands in the live run.
#[derive(Clone, PartialEq, Eq)]
enum Carriage {
    /// Its instruction awaits its tie or its use.
    Awaiting { instruction: Digest },
    /// Its write went whole: an exchange, asked and answered in the run.
    Asked,
    /// Its write went whole on this stream, which is open: a subscription, open since then.
    Open { stream: u64, since: Instant },
    /// Owed again from this instant, after the lapses counted for it.
    Lapsed { from: Instant },
    /// The fold refused its instruction: not asked again in the run.
    Refused,
}

/// What the live run carries of the recording set, and what it is owed.
#[derive(Default)]
pub struct Carried {
    /// The acts of the set, by what they are.
    wanted: BTreeMap<Key, Wanted>,
    /// The act each instruction of the run is of, by the instruction's identity in hexadecimal.
    instructions: BTreeMap<Vec<u8>, Key>,
    /// Where each act stands.
    standing: BTreeMap<Key, Carriage>,
    /// The lapses in a row of each act.
    lapses: BTreeMap<Key, u32>,
    /// The subscriptions open on each stream, by the place of its opening.
    on_stream: BTreeMap<u64, BTreeSet<Key>>,
}

/// A stream's place, as a natural number the kernel holds; none past 64 bits.
fn place(stream: &Mag) -> Option<u64> {
    match stream {
        Mag::Small { value } => Some(*value),
        Mag::Wide { .. } => None,
    }
}

impl Carried {
    /// Add acts to the recording set, as the run states the scopes they are asked under.
    pub fn want(&mut self, set: Vec<Wanted>) {
        for wanted in set {
            let key = Key::of(&wanted.origin, wanted.credential.as_deref(), &wanted.act);
            self.wanted.insert(key, wanted);
        }
    }

    /// The acts the run is owed now.
    pub fn owed(&self, now: Instant) -> Vec<&Wanted> {
        self.wanted
            .iter()
            .filter(|(key, _)| match self.standing.get(*key) {
                None => true,
                Some(Carriage::Lapsed { from }) => now >= *from + self.wait(key),
                Some(
                    Carriage::Awaiting { .. }
                    | Carriage::Asked
                    | Carriage::Open { .. }
                    | Carriage::Refused,
                ) => false,
            })
            .map(|(_, wanted)| wanted)
            .collect()
    }

    /// The desk instructed an act: it awaits its instruction's admission, tie and use.
    pub fn instructed(&mut self, instruction: Digest, wanted: &Wanted) {
        let key = Key::of(&wanted.origin, wanted.credential.as_deref(), &wanted.act);
        self.instructions
            .insert(instruction.lower_hex(), key.clone());
        self.standing
            .insert(key, Carriage::Awaiting { instruction });
    }

    /// The act whose standing instruction this is, where it stands awaiting it.
    fn awaiting(&self, instruction: &Digest) -> Option<Key> {
        let key = self.instructions.get(&instruction.lower_hex())?;
        match self.standing.get(key) {
            Some(Carriage::Awaiting {
                instruction: awaited,
            }) if awaited == instruction => Some(key.clone()),
            Some(_) | None => None,
        }
    }

    /// How long an act owed again waits, after its lapses in a row.
    fn wait(&self, key: &Key) -> Duration {
        match self.lapses.get(key).copied() {
            None | Some(0) => Duration::ZERO,
            // A second after the first lapse, doubling with each, up to the longest: 2^10 seconds
            // is past it already.
            Some(lapses) => Duration::from_secs(1u64 << (lapses - 1).min(10)).min(LONGEST),
        }
    }

    /// The act lapsed without being carried: owed again once its wait has passed.
    fn lapsed(&mut self, key: Key, now: Instant) {
        let lapses = self.lapses.entry(key.clone()).or_insert(0);
        *lapses = lapses
            .checked_add(1)
            .expect("lapses are counted in 32 bits");
        self.standing.insert(key, Carriage::Lapsed { from: now });
    }

    /// What one record of the live run, as the fold took it, does to what the run carries; `view`
    /// is the fold's view after the record.
    pub fn took(&mut self, what: &What, took: &Took, view: &View, now: Instant) {
        // A stream's end ends every subscription open on it.
        if let What::Ended { stream, .. } = what {
            if let Some(keys) = self.on_stream.remove(&stream.0 .0) {
                for key in keys {
                    let lived = matches!(
                        self.standing.get(&key),
                        Some(Carriage::Open { since, .. }) if now.duration_since(*since) >= LIVED
                    );
                    if lived {
                        self.lapses.insert(key.clone(), 0);
                        self.standing.insert(key, Carriage::Lapsed { from: now });
                    } else {
                        self.lapsed(key, now);
                    }
                }
            }
        }
        let expired: &[Digest] = match took {
            Took::Gave { expired, .. }
            | Took::Carried { expired, .. }
            | Took::Custody { expired, .. } => expired.as_slice(),
            Took::NotAfter => &[],
        };
        if let Took::Gave { gave, .. } = took {
            self.gave(gave, view, now);
        }
        for instruction in expired {
            if let Some(key) = self.awaiting(instruction) {
                self.lapsed(key, now);
            }
        }
    }

    /// What a frame of the desk's own channels gave the view.
    fn gave(&mut self, gave: &Gave, view: &View, now: Instant) {
        match gave {
            Gave::Instructed {
                instruction,
                judged,
            } => match judged {
                Judged::Admitted => {
                    let Some(act) = view.act(instruction) else {
                        return;
                    };
                    let Ok(key) = Key::of_intent(act.act()) else {
                        return;
                    };
                    self.instructions
                        .insert(instruction.lower_hex(), key.clone());
                    self.standing.insert(
                        key,
                        Carriage::Awaiting {
                            instruction: instruction.clone(),
                        },
                    );
                }
                Judged::Refused => {
                    if let Some(key) = self.awaiting(instruction) {
                        self.standing.insert(key, Carriage::Refused);
                    }
                }
                Judged::Unmeetable => {
                    if let Some(key) = self.awaiting(instruction) {
                        self.lapsed(key, now);
                    }
                }
                Judged::Again => {}
            },
            Gave::Tied { tie, verdict } => match verdict {
                Verdict::Late | Verdict::NotAwaited => {
                    if let Some(key) = self.awaiting(&tie.instruction) {
                        self.lapsed(key, now);
                    }
                }
                Verdict::Eligible { .. } => {}
            },
            Gave::Attempted { attempt, .. } => {
                let Some(key) = self.awaiting(&attempt.instruction) else {
                    return;
                };
                match &attempt.returned {
                    Returned::Whole { .. } => {
                        let subscribes = self
                            .wanted
                            .get(&key)
                            .is_some_and(|wanted| wanted.act.opens == Opens::Subscription);
                        match (subscribes, place(&attempt.stream)) {
                            (true, Some(stream)) => {
                                self.on_stream
                                    .entry(stream)
                                    .or_default()
                                    .insert(key.clone());
                                self.standing
                                    .insert(key, Carriage::Open { stream, since: now });
                            }
                            (true, None) => self.lapsed(key, now),
                            (false, _) => {
                                self.lapses.insert(key.clone(), 0);
                                self.standing.insert(key, Carriage::Asked);
                            }
                        }
                    }
                    Returned::Failed { .. } => self.lapsed(key, now),
                }
            }
            Gave::Withheld { withhold, .. } => {
                if let Some(key) = self.awaiting(&withhold.instruction) {
                    self.lapsed(key, now);
                }
            }
            Gave::World { .. } | Gave::Holding { .. } | Gave::Owed { .. } => {}
        }
    }
}
