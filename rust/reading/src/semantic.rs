//! Open-vocabulary compositional semantic understanding for System One.
//!
//! System One learns *what governing evidence says, what its constituents refer to,
//! and how they compose into executable economic meaning*. That is distinct from Z*,
//! which learns how the world evolves, how observations relate, what interventions do,
//! and what opportunities are worth. Both exchange economic supervision on one shared
//! differentiable backbone, without collapsing the reader into a pooled document vector
//! or a closed vocabulary of hand-written contract classes.
//!
//! - [`shard`] verifies and loads causal, family-partitioned Schema-2 corpus shards
//!   (exact SHA-256 verification, strict `usable_from.seq < cut`, shared-choice
//!   version deduplication, and observation-level deduplication).
//! - [`family`] aligns the texts of one family of siblings, as a function of its members alone:
//!   the slots where they differ, each member's fill of each slot, and which declared field each
//!   slot writes, narrowed by co-variation.
//! - [`model`] (under the `encoder` feature) defines the trainable open-vocabulary
//!   compositional graph model over the shared `Reader` backbone: boundary-aware
//!   contextual span encoding, open-vocabulary descriptor encoding, a calibrated
//!   null/abstention anchor, schema-conditioned directional relational scoring,
//!   architecturally permutation-invariant subgraph composition, and established-pair
//!   semantic equivalence / intervention contrast.

pub(crate) mod claim_table;
pub mod cross_venue;
pub mod depends;
pub mod determination;
pub mod direct;
pub mod egraph;
pub mod execution;
pub mod family;
#[cfg(feature = "encoder")]
pub mod fitting;
pub mod graph;
pub mod index;
pub mod intervention;
pub mod live;
pub mod native;
pub mod observed;
pub mod witness;
#[cfg(feature = "encoder")]
pub mod model;
pub mod publication;
pub mod relation;
pub mod root;
pub mod semgen;
pub mod shard;
pub mod wire;
