//! The proved mathematical and financial kernel.
//!
//! Pure `#![no_std]` Rust with zero dependencies: arbitrary-precision exact rational arithmetic,
//! dimensional units, exact timestamps, exact scalar/leg expression evaluation, contractual payout
//! worlds, exact venue fee schedules, cash conservation, and worst-case funding admission.
//!
//! Every module here translates cleanly through Charon and Aeneas into `lean/Exact/{Types,Funs}.lean`
//! with zero external templates (`FunsExternal_Template.lean`), zero `sorryAx`, and standard Lean
//! axioms only.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod amount;
pub mod certificate;
pub mod circuit;
pub mod conservation;
pub mod cumulative;
pub mod decimal;
pub mod factored;
pub mod fees;
pub mod funding;
pub mod growth_certificate;
pub mod instant;
pub mod liquidity;
pub mod logarithm;
pub mod name;
pub mod num;
pub mod opt;
pub mod payout;
pub mod policy_certificate;
pub mod schema;
pub mod sparse;
pub mod text;
pub mod unit;
