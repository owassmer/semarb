//! Exact multiplicative separation over a network of executable units.
//!
//! A circuit paying P units per input unit after k transfers is extremal
//! if positive potentials satisfy p[u] r(u,v)^k ≤ P p[v] on every arc.
//! Multiplication around any walk cancels the potentials. Integer lots,
//! common depth and fee deductions can only narrow this at-limit envelope.
//! The witness itself is sized separately on the native lot lattice.

use crate::qmath::{q_div, q_gt, q_pow_u64, ProposerError};
use exact::amount::Rounding;
use exact::funding::transfer::{Conversion, Movement};
use exact::num::{PosQ, Q};
use exact::opt::Opt;
use std::collections::BTreeSet;

mod market;
mod orders;
pub use market::{Barrier, Ladder, Market, OrderChain, Return, Threshold};

/// One particular limit and its admissible whole-lot interval, identified
/// by its original public order slot.
pub struct Offer {
    pub id: usize,
    pub exchange: Conversion,
}

type Result<T> = std::result::Result<T, ProposerError>;

fn invalid(message: &str) -> ProposerError {
    ProposerError::InvalidInput(message.into())
}

/// The endpoint includes the clearing account or venue. Two equal currency
/// names at separate custodians have no implicit conversion between them.
pub struct Arc {
    pub from: usize,
    pub to: usize,
    pub resource: usize,
    pub exchange: Conversion,
}

impl Arc {
    fn rate(&self) -> Result<Q> {
        q_div(&self.exchange.receive.to_q(), &self.exchange.spend.to_q())
    }
}

/// An empty circuit and product 1 certify the absence of any improving
/// closed walk. Otherwise the exact maximum per-transfer factor is the
/// positive k-th root of product, where k is the length of the circuit.
pub struct Envelope {
    pub circuit: Vec<usize>,
    pub product: Q,
    pub potentials: Vec<Q>,
}

fn validate(vertices: usize, arcs: &[Arc]) -> Result<()> {
    if arcs
        .iter()
        .any(|a| a.from >= vertices || a.to >= vertices || !a.exchange.valid())
    {
        return Err(invalid(
            "foreign conversion endpoint or invalid lot interval",
        ));
    }
    Ok(())
}

fn product(arcs: &[Arc], route: &[usize]) -> Result<Q> {
    let mut value = Q::one();
    let mut visited = BTreeSet::new();
    for (i, &slot) in route.iter().enumerate() {
        let edge = arcs
            .get(slot)
            .ok_or_else(|| invalid("missing conversion"))?;
        let next = arcs
            .get(route[(i + 1) % route.len()])
            .ok_or_else(|| invalid("missing successor"))?;
        if edge.to != next.from || !visited.insert(edge.from) {
            return Err(invalid("non-simple or disconnected conversion circuit"));
        }
        value = value.mul(&edge.rate()?);
    }
    Ok(value)
}

fn power(route: &[usize]) -> Result<u64> {
    u64::try_from(route.len().max(1)).map_err(|_| invalid("conversion length"))
}

impl Envelope {
    /// Check every supplied edge, not just the improving predecessor chain.
    pub fn verify(&self, vertices: usize, arcs: &[Arc]) -> Result<()> {
        validate(vertices, arcs)?;
        if self.potentials.len() != vertices
            || self.potentials.iter().any(|p| !p.is_positive())
            || product(arcs, &self.circuit)? != self.product
            || (!self.circuit.is_empty() && !q_gt(&self.product, &Q::one()))
        {
            return Err(invalid("invalid conversion witness"));
        }
        let k = power(&self.circuit)?;
        for edge in arcs {
            let lhs = self.potentials[edge.from].mul(&q_pow_u64(&edge.rate()?, k));
            let rhs = self.potentials[edge.to].mul(&self.product);
            if q_gt(&lhs, &rhs) {
                return Err(invalid("conversion violates a dual price"));
            }
        }
        Ok(())
    }
}

enum Separation {
    Improve(Vec<usize>),
    Bound(Vec<Q>),
}

/// Starting every vertex at one includes disconnected venues. Predecessors
/// form a forest until a strict improvement closes a cycle. At that instant
/// every old edge on the chain has current source potential at least its
/// original one, so the product around this cycle is strictly greater than
/// one. Without such a cycle a repeated pass eventually changes nothing.
fn separate(vertices: usize, arcs: &[Arc], factor: &[Q]) -> Separation {
    let mut labels = vec![Q::one(); vertices];
    let mut predecessor = vec![None; vertices];
    loop {
        let mut changed = false;
        for (i, (edge, multiplier)) in arcs.iter().zip(factor).enumerate() {
            let proposed = labels[edge.from].mul(multiplier);
            if !q_gt(&proposed, &labels[edge.to]) {
                continue;
            }
            changed = true;
            labels[edge.to] = proposed;
            predecessor[edge.to] = Some(i);
            let mut cursor = edge.from;
            while cursor != edge.to {
                let Some(j) = predecessor[cursor] else { break };
                cursor = arcs[j].from;
            }
            if cursor == edge.to {
                let mut route = Vec::new();
                while let Some(j) = predecessor[cursor] {
                    route.push(j);
                    cursor = arcs[j].from;
                    if cursor == edge.to {
                        break;
                    }
                }
                route.reverse();
                return Separation::Improve(route);
            }
        }
        if !changed {
            return Separation::Bound(labels);
        }
    }
}

/// Each improvement strictly increases the geometric mean of a simple
/// circuit. Finiteness follows from the input graph, with no length cap
/// or floating-point root in either the solve or the certificate.
pub fn separate_conversions(vertices: usize, arcs: &[Arc]) -> Result<Envelope> {
    validate(vertices, arcs)?;
    let rates = arcs.iter().map(Arc::rate).collect::<Result<Vec<_>>>()?;
    let mut circuit = Vec::new();
    let mut best = Q::one();
    loop {
        let k = power(&circuit)?;
        let adjusted = rates
            .iter()
            .map(|r| q_div(&q_pow_u64(r, k), &best))
            .collect::<Result<Vec<_>>>()?;
        match separate(vertices, arcs, &adjusted) {
            Separation::Improve(route) => {
                let value = product(arcs, &route)?;
                if !q_gt(&q_pow_u64(&value, k), &q_pow_u64(&best, power(&route)?)) {
                    return Err(invalid("non-improving conversion pivot"));
                }
                circuit = route;
                best = value;
            }
            Separation::Bound(potentials) => {
                let envelope = Envelope {
                    circuit,
                    product: best,
                    potentials,
                };
                envelope.verify(vertices, arcs)?;
                return Ok(envelope);
            }
        }
    }
}

/// Each step receives its own quantity in the delivered asset. The only
/// quote-valued gain is the final credit less the original debit.
pub struct Sizing {
    pub steps: Vec<Movement>,
    pub gain: Q,
}

impl Sizing {
    pub fn verify(&self, arcs: &[Arc], route: &[usize], available: Option<&Q>) -> Result<()> {
        let _ = product(arcs, route)?;
        let first = self.steps.first().ok_or_else(|| invalid("empty sizing"))?;
        let last = self.steps.last().ok_or_else(|| invalid("empty sizing"))?;
        if self.steps.len() != route.len() || self.gain != last.delivered.sub(&first.paid) {
            return Err(invalid("incorrect conversion gain"));
        }
        let mut resources = BTreeSet::new();
        let mut cash = match available {
            Some(x) => x,
            None => &first.paid,
        };
        for (&slot, movement) in route.iter().zip(&self.steps) {
            let arc = &arcs[slot];
            if !resources.insert(arc.resource) || !arc.exchange.within(cash, movement, &Q::zero()) {
                return Err(invalid("unfunded conversion or duplicated physical book"));
            }
            cash = &movement.delivered;
        }
        Ok(())
    }
}

/// Size a circuit with one stated limit per leg. The same search also
/// covers the full ladder when additional prices are registered.
pub fn size_circuit(
    arcs: &[Arc],
    route: &[usize],
    available: Option<&Q>,
) -> Result<Option<Sizing>> {
    let rate = product(arcs, route)?;
    if !q_gt(&rate, &Q::one()) {
        return Ok(None);
    }
    let mut used = BTreeSet::new();
    let mut legs = Vec::with_capacity(route.len());
    for &slot in route {
        let a = &arcs[slot];
        if !used.insert(a.resource) {
            return Err(invalid("shared book requires joint inventory clearing"));
        }
        legs.push(orders::Leg {
            levels: vec![Offer {
                id: slot,
                exchange: a.exchange.clone(),
            }],
            strict: false,
        });
    }
    let Some(best) = orders::size(&legs, available, &Q::zero(), false)? else {
        return Ok(None);
    };
    best.sizing.verify(arcs, route, available)?;
    Ok(Some(best.sizing))
}
