//! Governing provenance carried on each [`crate::semantic::egraph::LoweredClaim`] so wire-speed
//! `SemanticGuard`s (`CONSTITUTION.md` §6.3) bind every ancestor agreement and external governing
//! source that a claim's reading depends on.
//!
//! Client-side lag withholding (`Index`, `Key`, `keys_of`, `tick_keys`, `scope_keys`, `moved`) is
//! permanently deleted: in ONE-`View` execution (`DirectSystemOne`), System One and `desk::Engine`
//! share the exact same `View` cut (`withheld == 0` by construction).

/// Governing ancestors and external sources that a lowered claim's reading depends on.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Depends {
    /// Every agreement this listing inherits governing terms from (declared parents + ancestors).
    pub ancestors: Vec<view::Key>,
    /// Every external governing source `(registry, code)` bound into this claim's reading.
    pub sources: Vec<(String, String)>,
}
