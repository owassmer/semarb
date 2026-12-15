//! Exact rational conditional payoff graphs, polyhedral separation, and version-space synthesis.
pub mod alternatives;
pub mod cells;
mod expression;
mod graph;
pub mod image;
pub mod separate;
pub mod synthesis;

pub use expression::{Bindings, Statement, ValueExpr};
pub use graph::{
    Awards, Clock, Difference, Failure, Flow, Graph, Key as FlowKey, Program, Programs, Requirement,
    Violation,
};
