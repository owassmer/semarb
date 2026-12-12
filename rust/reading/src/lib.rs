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
//! The parts, each a module:
//! - [`safetensors`]: the weights' file format, read whole and checked;
//! - [`encoder`]: GLiNER2.5's encoder, DeBERTa-v3-base, in Burn, which the span heads, the clause
//!   head and the learned state all read;
//! - [`relation`]: the seven-way question the relation graph is made of, its two orders, their
//!   pool, and the probability each joint outcome is empty.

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
pub mod governing;
#[cfg(feature = "encoder")]
pub mod induction;
#[cfg(feature = "encoder")]
pub mod joint;
#[cfg(feature = "encoder")]
pub mod judgment;
#[cfg(feature = "encoder")]
pub mod measurement;
#[cfg(feature = "encoder")]
pub mod notation;
pub mod pdf;
pub mod prefill;
#[cfg(feature = "encoder")]
pub mod processor;
#[cfg(feature = "encoder")]
pub mod program;
pub mod quantity;
pub mod relation;
pub mod rules;
pub mod safetensors;
pub mod settlement;
pub mod source_text;
#[cfg(feature = "encoder")]
pub mod structure;
pub mod validation;
