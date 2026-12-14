//! `exact`'s integration tests, one test binary. Each file here was its own binary, and
//! each compiled and linked every generic it used again; as modules of one crate they share
//! one compile. nextest still runs every test in its own process. A file added here is a
//! test only once it is declared below, and xtask's checks refuse a file that is not.

mod amount;
mod arithmetic;
mod circuit;
mod conservation;
mod decimal;
mod factored;
mod growth_certificate;
mod incremental;
mod instant;
mod logarithm;
mod policy_certificate;
mod quotient;
mod sparse;
