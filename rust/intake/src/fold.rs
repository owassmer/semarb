//! The fold: each record of a tape through the door, and each frame of a flow into the view.
//!
//! Both processes of the desk fold their tape this one way: the custodian, whose view releases
//! what it sends, and the desk, whose view and learned state decide. A record is taken once, in
//! the tape's order, and comes out as what it was: what a frame of a flow gave the view, or that
//! the view had taken a record at or after it already, or what a stream carries beside its
//! units, or the tape's own custody.

use std::fmt;

use codec::rows_description::LoadedCatalog;
use exact::evidence::{Descriptions, Flow};
use exact::schema::Digest;
use exact::view::{Applied, Gave, View};
use tape::directory::Delivered;

use crate::door::{Carried, Custody, Door, NotOfItsGrammar, Passed, Refused};

/// What a record came to.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is made for a record and taken apart at once by the caller"
)]
pub enum Took {
    /// A frame of a flow, applied to the view: what it gave, each act of the desk's its reading
    /// expired, and how it is not of its grammar where it is not.
    Gave {
        flow: Flow,
        gave: Gave,
        expired: Vec<Digest>,
        not_of_its_grammar: Option<NotOfItsGrammar>,
    },
    /// A frame of a flow at or before a record the view had applied: the view is as it was.
    NotAfter {
        flow: Flow,
        not_of_its_grammar: Option<NotOfItsGrammar>,
    },
    /// What a stream carries beside its whole units.
    Carried(Carried),
    /// The tape's own custody.
    Custody(Custody),
}

/// Why a compiled catalog's bytes are no catalog the door can read a tape by: the codec's
/// words.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NotACatalog {
    pub detail: String,
}

impl fmt::Display for NotACatalog {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "not a catalog: {}", self.detail)
    }
}

impl std::error::Error for NotACatalog {}

/// The door and the view, at the record the fold has reached.
pub struct Fold {
    door: Door,
    /// The view after every record taken. It is out of its place only while a frame is applied.
    view: Option<View>,
}

fn loaded(catalog: &[u8]) -> Result<LoadedCatalog, NotACatalog> {
    LoadedCatalog::from_json_bytes(catalog).map_err(|error| NotACatalog {
        detail: error.to_string(),
    })
}

impl Fold {
    /// The fold at a tape's first record, of this door and this view.
    pub fn new(door: Door, view: View) -> Fold {
        Fold {
            door,
            view: Some(view),
        }
    }

    /// The fold at a tape's first record, by a compiled catalog: the door reads streams by its
    /// channels, and the view is the caller's, made of its descriptions.
    pub fn of_catalog(
        catalog: &[u8],
        view: impl FnOnce(Descriptions) -> View,
    ) -> Result<Fold, NotACatalog> {
        let door = Door::new(loaded(catalog)?);
        let descriptions = loaded(catalog)?.into_descriptions();
        Ok(Fold::new(door, view(descriptions)))
    }

    /// The view after every record taken.
    pub fn view(&self) -> &View {
        self.view
            .as_ref()
            .expect("the fold holds its view between records")
    }

    /// What a record comes to. Records are given in the tape's order, from its first.
    pub fn take(&mut self, delivered: &Delivered) -> Result<Took, Refused> {
        match self.door.take(delivered)? {
            Passed::Arrived {
                arrived,
                not_of_its_grammar,
            } => {
                let flow = arrived.flow().clone();
                let view = self
                    .view
                    .take()
                    .expect("the fold holds its view between records");
                match view.apply(arrived) {
                    Applied::After { now, gave, expired } => {
                        self.view = Some(now);
                        Ok(Took::Gave {
                            flow,
                            gave,
                            expired,
                            not_of_its_grammar,
                        })
                    }
                    Applied::NotAfter { as_it_was } => {
                        self.view = Some(as_it_was);
                        Ok(Took::NotAfter {
                            flow,
                            not_of_its_grammar,
                        })
                    }
                }
            }
            Passed::Carried(carried) => Ok(Took::Carried(carried)),
            Passed::Custody(custody) => Ok(Took::Custody(custody)),
        }
    }
}
