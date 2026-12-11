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
pub mod conservation;
pub mod cumulative;
pub mod decimal;
pub mod fee_expression;
pub mod fee_group;
pub mod fee_posting;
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
pub mod policy_bellman;
pub mod policy_binding;
pub mod policy_certificate;
pub mod policy_domain;
pub mod policy_entropy;
pub mod policy_expression;
pub mod policy_growth;
pub mod policy_initial;
pub mod policy_interval;
pub mod policy_invariant;
pub mod policy_log_bound;
pub mod policy_map;
pub mod policy_map_program;
pub mod policy_normalization;
pub mod policy_operator;
pub mod policy_residual;
pub mod policy_residual_implication;
pub mod policy_state;
pub mod schema;
pub mod sparse;
pub mod text;
pub mod unit;
