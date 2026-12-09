//! The desk: the process that decides.
//!
//! It holds no venue key and no socket. It reads the tape the custodian writes, as the tape grows,
//! each record once and in the tape's order, through intake's fold: the door, and the desk's own
//! view of the world. Every record steps the view, whose cut and time move past each one. On what
//! each frame of a flow gave the view it steps its learned state, beside that view, and on every
//! other record the state takes the view's cut and nothing else, so the state stands at the view's
//! cut after every record. So what the desk decides from is the tape, and a reading of the tape
//! from its first record is the desk again: live and replay are one fold.
//!
//! It keeps the count of what it has taken, which is the count of the tape read whole.
//!
//! The desk reads a record once a mark of the tape covers it: the custodian's sync before an
//! act's bytes leave, or its interval between marks.
//!
//! Its acts, the instructions it states to the custodian, come with the kernel's form of an act.

pub mod carried;
pub mod settlement;

use std::fmt;
use std::path::Path;

use exact::view::View;
use intake::count::Count;
use intake::door::{clock_of, stamp_of, Custody};
use intake::fold::{Fold, NotTaken, Took};
use intake::forecast::Forecast;
use latent::{Arrival, Latent, LatentError, LatentState};
use tape::directory::{self, Delivery, End, Reader};
use tape::record::{Cut, Seq, Stamp};

/// Why the desk stopped reading its tape.
#[derive(Debug)]
pub enum Stopped {
    /// The tape could not be read on.
    Tape(directory::Error),
    /// The fold took a record no further: the tape holds a record no reader reads, and the desk
    /// folds no tape it cannot read whole; or the fold was given a record past its view's cut.
    Fold(NotTaken),
    /// The learned state could not take what a record gave.
    Latent(LatentError),
    /// The desk stopped before this call, and reads no further.
    Before,
}

impl fmt::Display for Stopped {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Stopped::Tape(error) => write!(f, "the tape could not be read on: {error}"),
            Stopped::Fold(not_taken) => write!(f, "the fold took a record no further: {not_taken}"),
            Stopped::Latent(error) => write!(f, "the learned state did not take a record: {error}"),
            Stopped::Before => write!(f, "the desk stopped before, and reads no further"),
        }
    }
}

impl std::error::Error for Stopped {}

/// A marked prefix whose records the desk has taken, or the current end of the tape.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Reached {
    Mark { cut: Cut, written: Stamp },
    End(End),
}

/// The desk, at the record of its tape it has reached.
pub struct Desk {
    reader: Reader,
    fold: Fold,
    latent: Latent,
    state: LatentState,
    count: Count,
    cut: Cut,
    forecasts: Vec<(Seq, Box<Forecast>)>,
    /// How many times the learned state was stepped: once for each frame the view applied.
    stepped: u64,
    /// It stopped, and reads no further.
    stopped: bool,
}

impl Desk {
    /// The desk at the first record of a tape, with its fold and its learned state's model.
    pub fn new(tape: &Path, fold: Fold, latent: Latent) -> Desk {
        Desk {
            reader: Reader::open(tape),
            fold,
            latent,
            state: LatentState::new(),
            count: Count::default(),
            cut: Cut::empty(),
            forecasts: Vec::new(),
            stepped: 0,
            stopped: false,
        }
    }

    /// Take every record the tape holds now, in its order, and say where the tape stands once
    /// it gives no more for now. Asking again takes what has been written since.
    pub fn catch_up(&mut self) -> Result<End, Stopped> {
        loop {
            if let Reached::End(end) = self.next_mark()? {
                return Ok(end);
            }
        }
    }

    /// Advance the same view and learned state that `catch_up` advances, to one authenticated
    /// prefix. A read issued here can name its tape digest before any later record enters the desk.
    pub fn next_mark(&mut self) -> Result<Reached, Stopped> {
        if self.stopped {
            return Err(Stopped::Before);
        }
        self.forecasts.clear();
        let reached = self.read_on();
        self.stopped = reached.is_err();
        reached
    }

    fn read_on(&mut self) -> Result<Reached, Stopped> {
        loop {
            match self.reader.next_delivered().map_err(Stopped::Tape)? {
                Delivery::Record(delivered) => {
                    let took = self.fold.take(&delivered).map_err(Stopped::Fold)?;
                    match &took {
                        Took::Gave { flow, gave, .. } => {
                            let clock = clock_of(&delivered.writer);
                            let stamp = stamp_of(delivered.record.at);
                            let arrival = Arrival {
                                flow,
                                clock: &clock,
                                stamp: &stamp,
                            };
                            self.latent
                                .step(&mut self.state, self.fold.view(), gave, &arrival)
                                .map_err(Stopped::Latent)?;
                            self.stepped += 1;
                        }
                        Took::Carried { .. } | Took::Custody { .. } => {
                            self.state.pass(self.fold.view());
                        }
                        Took::NotAfter => {}
                    }
                    self.count.took(&took);
                    if let Took::Custody { custody: Custody::Forecast(Ok(forecast)), .. } = took {
                        self.forecasts.push((delivered.record.seq, forecast));
                    }
                }
                Delivery::Marked { cut, written } => {
                    self.count.marked();
                    self.cut = cut;
                    return Ok(Reached::Mark { cut, written });
                }
                Delivery::End(end) => return Ok(Reached::End(end)),
            }
        }
    }

    /// The desk's view of the world, after every record taken.
    pub fn view(&self) -> &View {
        self.fold.view()
    }

    /// The authenticated tape prefix reached by the desk and its learned state.
    pub fn cut(&self) -> Option<Cut> {
        if self.stopped || *self.view().next() != exact::num::Mag::from_u64(self.cut.next.0) {
            return None;
        }
        Some(self.cut)
    }

    /// Forecast statements included in the mark just delivered.
    fn take_forecasts(&mut self) -> Vec<(Seq, Box<Forecast>)> {
        std::mem::take(&mut self.forecasts)
    }

    /// The learned state, after every record taken.
    pub fn state(&self) -> &LatentState {
        &self.state
    }

    /// The weights advancing and reading this state.
    pub fn latent(&self) -> &Latent {
        &self.latent
    }

    /// Every record taken, filed under what it is.
    pub fn count(&self) -> &Count {
        &self.count
    }

    /// How many times the learned state was stepped.
    pub fn stepped(&self) -> u64 {
        self.stepped
    }
}
