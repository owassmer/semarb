//! Factorized settlement of contracts on other claims. Compile, never authorize.
//! Programs use the selected side's *settlement fraction*, not a trade price,
//! a probability, the parent resolution or an assumed complement. One code image
//! is shared by every instance of a rule with the same cardinalities. Names and
//! public source versions are attached separately when binding a declaration.

pub mod authority;
pub mod circuit;
mod dependency;
pub mod evaluate;
pub mod induction;
pub mod network;
mod production;
mod projection;
pub mod selection;
pub mod terms;
#[cfg(test)]
mod tests;
pub mod timeline;
