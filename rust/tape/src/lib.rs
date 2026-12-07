//! The tape: the one store of what arrived and what was sent.
//!
//! Every byte the desk receives or sends is a record, kept exactly, with when and from where.
//! Every other table is a fold of the tape, and a decision is replayed as of a cut of it.
//!
//! `jsonl` reads segments of JSON lines, the format `semarb/live/record_tape.py` writes.

pub mod jsonl;
