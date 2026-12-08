//! The custodian: the one process that holds the venue keys and the sockets. It is the tape's one
//! appender and its one sender. It appends every frame of every stream it holds and the
//! statements the desk submits on its channel, folds its tape through `intake` with `exact` as its
//! gate, and sends only the hand-offs that fold releases, each tied on its own channel before its
//! bytes leave, through `wire`'s transports under the right the tie and the fold's verdict make
//! (`tape::gate`).
//!
//! In every run it carries out reads and cancels; an act that opens exposure or moves money (an
//! order, an amend, a transfer) it carries out only in a run started on Owen's word, and in any
//! other run it ties such a hand-off and withholds it.
//!
//! Not built yet. Every read is an act the desk instructs and the fold releases, like any other
//! act, so nothing is recorded until the custodian, `intake` and the desk loop run.

#![forbid(unsafe_code)]
