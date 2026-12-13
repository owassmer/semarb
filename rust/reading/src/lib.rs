//! System One, the reader of governing text (`docs/SYSTEM_ONE.md`).
//!
//! It turns every governing text on every venue into the joint settlement relation over one
//! shared world: per claim, cash as a function of the world, three-valued, so a void stays a
//! void; coordinates unified across every claim, venue and source; credal weights only where the
//! text itself leaves the answer open. No text is generated anywhere: spans are marked by an
//! encoder, judgments are probabilities over options that partition the possibilities, and the
//! result is a graph over verbatim spans.
//!
//! What it computes is the desk's own derived state, a function of the archived documents and the
//! reader's version (the weights' digests, the decision model's pinned deployment, the code), so
//! the same inputs give the same bytes. It is never evidence and never on the tape.
//!
//! The encoder and its checkpoint-native span and relation heads are optional.
//! Evidence addressing, joint decision records and exact lowering are independent
//! of any model or training vocabulary.

mod align;
pub mod archive;
#[cfg(feature = "encoder")]
pub mod attachment;
#[cfg(feature = "encoder")]
pub mod boundary;
pub mod calendar;
pub mod clause;
pub mod combination;
pub mod comparison;
pub mod corpus;
pub mod decision;
#[cfg(feature = "encoder")]
pub mod encoder;
#[cfg(feature = "encoder")]
pub mod extraction;
pub mod factor;
pub mod formula;
#[cfg(feature = "encoder")]
pub mod governance;
pub mod governing;
pub mod measurement;
pub mod outcome;
pub mod pdf;
pub mod prefill;
#[cfg(feature = "encoder")]
pub mod processor;
pub mod quantity;
pub mod relation;
pub mod rules;
pub mod safetensors;
pub mod semantic;
pub mod settlement;
pub mod source_text;
pub mod spool;
pub mod validation;
