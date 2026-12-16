//! A conditional reading is a relation on a shared history, not a price or a
//! release certificate. A cash award of zero, inaction and delivery of a
//! security occupy different cells. Do not sum competing interpretations.
use super::{
    expression::{le, truth, Environment},
    separate::witness,
    Bindings, ValueExpr,
};
use crate::{calendar::Day, source_text::PassageText};
use exact::{amount::ScalarExpr as E, num::Q};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Clock {
    /// Civil day before any applicable adjustment or postponement.
    Scheduled(Day),
    /// A named event, deliberately not a timestamp or a capital release.
    Event(String),
}
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Key {
    pub obligation: String,
    pub asset: (Vec<u8>, Vec<u8>),
    pub observation: Clock,
    pub due: Clock,
}
#[derive(Clone, PartialEq, Eq)]
pub struct Flow {
    pub key: Key,
    pub when: ValueExpr,
    pub amount: ValueExpr,
    pub evidence: Vec<PassageText>,
}
/// Every required consequence needs a positive basis, independently of the
/// set of clauses the reader happened to find. Alternatives can settle in
/// different assets; parallel obligations use distinct requirement names.
#[derive(Clone, PartialEq, Eq)]
pub struct Requirement {
    pub obligation: String,
    pub when: ValueExpr,
    pub evidence: Vec<PassageText>,
}
#[derive(Clone, PartialEq, Eq)]
pub struct Graph {
    pub requirements: Vec<Requirement>,
    pub flows: Vec<Flow>,
}

/// A program held once and named by its digest: the SHA-256 of its graph's encoding in
/// `view::encoding`'s form (as `crate::semantic::wire` writes it). However many claims,
/// readings, constructions and lessons name a program, its graph is one allocation, and two
/// programs are equal exactly when their digests are, which is when their graphs are.
#[derive(Clone)]
pub struct Program {
    id: [u8; 32],
    graph: std::sync::Arc<Graph>,
}

impl Program {
    /// The program `graph` is, named by its digest.
    pub fn new(graph: Graph) -> Self {
        Self {
            id: Self::digest_of(&graph),
            graph: std::sync::Arc::new(graph),
        }
    }

    /// The digest a program of `graph` is named by.
    pub fn digest_of(graph: &Graph) -> [u8; 32] {
        use sha2::Digest as _;
        use view::encoding::Encoded as _;
        let mut bytes = Vec::new();
        graph.encode(&mut bytes);
        sha2::Sha256::digest(&bytes).into()
    }

    /// Its digest.
    pub fn id(&self) -> &[u8; 32] {
        &self.id
    }

    /// Its graph.
    pub fn graph(&self) -> &Graph {
        &self.graph
    }

    /// Whether `self` and `other` hold their graph in one allocation.
    pub fn shares(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.graph, &other.graph)
    }

    /// The address of the allocation its graph is held in: equal for two programs exactly when
    /// they share one.
    pub fn allocation(&self) -> usize {
        std::sync::Arc::as_ptr(&self.graph).addr()
    }
}

impl std::ops::Deref for Program {
    type Target = Graph;
    fn deref(&self) -> &Graph {
        &self.graph
    }
}

impl PartialEq for Program {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl Eq for Program {}

impl std::fmt::Debug for Program {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Program(")?;
        for b in &self.id {
            write!(f, "{b:02x}")?;
        }
        write!(f, ")")
    }
}

/// The fold's programs, each held once: a graph met again under its digest is given the
/// allocation already held, so every reading, construction and pool that names one program
/// shares it. A program no holder names any longer leaves at the next [`Programs::sweep`].
#[derive(Default)]
pub struct Programs {
    held: std::collections::HashMap<[u8; 32], std::sync::Weak<Graph>>,
    /// How many it held after its last sweep: it sweeps again once it holds twice that.
    swept: usize,
}

impl Programs {
    /// The program `graph` is, sharing the allocation of the one held under its digest.
    pub fn intern(&mut self, graph: Graph) -> Program {
        let id = Program::digest_of(&graph);
        if let Some(graph) = self.held.get(&id).and_then(std::sync::Weak::upgrade) {
            return Program { id, graph };
        }
        let graph = std::sync::Arc::new(graph);
        self.held.insert(id, std::sync::Arc::downgrade(&graph));
        self.grown();
        Program { id, graph }
    }

    /// `program`, sharing the allocation of the one held under its digest.
    pub fn share(&mut self, program: &Program) -> Program {
        if let Some(graph) = self.held.get(&program.id).and_then(std::sync::Weak::upgrade) {
            return Program { id: program.id, graph };
        }
        self.held.insert(program.id, std::sync::Arc::downgrade(&program.graph));
        self.grown();
        program.clone()
    }

    /// Forget every program nothing holds.
    pub fn sweep(&mut self) {
        self.held.retain(|_, graph| graph.strong_count() > 0);
        self.swept = self.held.len();
    }

    /// Sweep once it holds twice what it held after the last sweep, so a fold that makes and
    /// drops programs for ever holds no more entries than twice the programs alive.
    fn grown(&mut self) {
        if self
            .swept
            .checked_add(self.swept)
            .is_none_or(|twice| self.held.len() > twice)
        {
            self.sweep();
        }
    }

    /// How many programs are held, and their graphs' encoded bytes.
    pub fn census(&self) -> (usize, usize) {
        use view::encoding::Encoded as _;
        let mut bytes = 0usize;
        let mut count = 0usize;
        for graph in self.held.values().filter_map(std::sync::Weak::upgrade) {
            let mut out = Vec::new();
            graph.encode(&mut out);
            count += 1;
            bytes += out.len();
        }
        (count, bytes)
    }
}
pub type Awards = BTreeMap<Key, Q>;
#[derive(Clone, PartialEq, Eq)]
pub struct Difference {
    pub history: Bindings,
    pub left: Awards,
    pub right: Awards,
}
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Violation {
    Missing(String),
    Extraneous(String),
    Conflict(Key),
}
pub struct Failure {
    pub history: Bindings,
    pub violation: Violation,
}

pub(super) fn switch(guard: ValueExpr, yes: ValueExpr, no: ValueExpr) -> ValueExpr {
    E::IfLe {
        a: Box::new(guard),
        b: Box::new(truth(false)),
        when_le: Box::new(no),
        otherwise: Box::new(yes),
    }
}
pub(super) fn not(a: ValueExpr) -> ValueExpr {
    le(a, truth(false), true)
}
pub(super) fn and(a: ValueExpr, b: ValueExpr) -> ValueExpr {
    switch(a, b, truth(false))
}
pub(super) fn or(a: ValueExpr, b: ValueExpr) -> ValueExpr {
    switch(a, truth(true), b)
}
/// In the region where a requirement holds, (requirement ∧ local)
/// reduces to local. Outside it, this guard is false by construction.
/// Check the exact switch shape; no converse inferred from a failed parse.
fn residual<'a>(guard: &'a ValueExpr, requirement: &ValueExpr) -> Option<&'a ValueExpr> {
    if let E::IfLe {
        a,
        b,
        when_le,
        otherwise,
    } = guard
    {
        if a.as_ref() == requirement
            && b.as_ref() == &truth(false)
            && when_le.as_ref() == &truth(false)
        {
            return Some(otherwise);
        }
    }
    None
}
pub(super) fn different(a: &ValueExpr, b: &ValueExpr) -> ValueExpr {
    or(
        le(a.clone(), b.clone(), false),
        le(b.clone(), a.clone(), false),
    )
}
fn boolean(e: &ValueExpr) -> bool {
    match e {
        E::Const { value } => value.is_zero() || value == &Q::one(),
        E::IfLe {
            when_le, otherwise, ..
        } => boolean(when_le) && boolean(otherwise),
        E::Least { a, b } | E::Greatest { a, b } => boolean(a) && boolean(b),
        E::Input { .. }
        | E::Mul { .. }
        | E::Neg { .. }
        | E::Add { .. }
        | E::DivOr { .. }
        | E::Round { .. } => false,
    }
}
fn enabled(guard: &ValueExpr, env: &Environment<'_>) -> Result<bool, String> {
    let value = guard.eval(env);
    if value != Q::one() && !value.is_zero() {
        return Err("non-boolean activation".into());
    }
    Ok(!value.is_zero())
}
fn search(
    domain: &[ValueExpr],
    fixed: &Bindings,
    goal: ValueExpr,
) -> Result<Option<Bindings>, String> {
    let mut all = domain.to_vec();
    all.push(goal);
    witness(&all, fixed)
}
impl Graph {
    pub fn ports(&self) -> BTreeSet<&str> {
        let mut ports = BTreeSet::new();
        for term in self
            .requirements
            .iter()
            .map(|r| &r.when)
            .chain(self.flows.iter().flat_map(|f| [&f.when, &f.amount]))
        {
            super::expression::names(term, &mut ports);
        }
        ports
    }
    pub(crate) fn check_shape(&self) -> Result<(), String> {
        if self.requirements.is_empty() {
            return Err("no obligation inventory".into());
        }
        let mut seen = BTreeSet::new();
        for r in &self.requirements {
            if r.obligation.is_empty() || r.evidence.is_empty() || !seen.insert(&r.obligation) {
                return Err("non-unique or uncited obligation".into());
            }
        }
        for f in &self.flows {
            if f.evidence.is_empty()
                || f.key.asset.0.is_empty()
                || f.key.asset.1.is_empty()
                || !seen.contains(&f.key.obligation)
            {
                return Err("unbound consequence".into());
            }
        }
        Ok(())
    }
    /// Repeated statements of one entitlement never pay twice. Missing and
    /// conflicting statements stop the reading, including in the last row.
    pub fn evaluate(&self, facts: &Bindings) -> Result<Awards, String> {
        self.check_shape()?;
        for port in self.ports() {
            if !facts.contains_key(port) {
                return Err(format!("unbound {port}"));
            }
        }
        // Every port, including those in inactive branches, was checked above.
        // Evaluate the borrowed expressions in that same environment.
        let env = Environment(facts);
        let mut paid = Awards::new();
        let mut active = BTreeSet::new();
        for f in &self.flows {
            if enabled(&f.when, &env)? {
                let amount = f.amount.eval(&env);
                if paid
                    .insert(f.key.clone(), amount.clone())
                    .is_some_and(|old| old != amount)
                {
                    return Err(format!("conflicting awards {:?}", f.key));
                }
                active.insert(&f.key.obligation);
            }
        }
        for r in &self.requirements {
            if active.contains(&r.obligation) != enabled(&r.when, &env)? {
                return Err(format!("activation mismatch: {}", r.obligation));
            }
        }
        Ok(paid)
    }
    /// Search for a missing, spurious or inconsistent consequence under the
    /// supplied *joint* support restrictions. Empty support is not a pass.
    pub fn audit(&self, domain: &[ValueExpr], fixed: &Bindings) -> Result<Option<Failure>, String> {
        self.check_shape()?;
        if witness(domain, fixed)?.is_none() {
            return Err("empty support".into());
        }
        for g in self
            .requirements
            .iter()
            .map(|r| &r.when)
            .chain(self.flows.iter().map(|f| &f.when))
        {
            if !boolean(g)
                && search(
                    domain,
                    fixed,
                    and(different(g, &truth(false)), different(g, &truth(true))),
                )?
                .is_some()
            {
                return Err("non-boolean guard on support".into());
            }
        }
        let failure = |mut history: Bindings, violation| {
            self.fill(&mut history);
            Ok(Some(Failure { history, violation }))
        };
        for r in &self.requirements {
            let one = truth(true);
            let mut covered = truth(false);
            let mut previous: Vec<(&Flow, &ValueExpr)> = vec![];
            for f in self
                .flows
                .iter()
                .filter(|f| f.key.obligation == r.obligation)
            {
                // Search for a local contradiction *before* traversing the
                // common survival history. It may have exponentially many
                // descriptions of the same fact: no earlier call occurred.
                let local = if f.when == r.when {
                    &one
                } else if let Some(inner) = residual(&f.when, &r.when) {
                    inner
                } else {
                    if let Some(h) =
                        search(domain, fixed, and(f.when.clone(), not(r.when.clone())))?
                    {
                        return failure(h, Violation::Extraneous(r.obligation.clone()));
                    }
                    &f.when
                };
                for (g, guard) in &previous {
                    if g.key == f.key && g.amount != f.amount {
                        let goal = and(
                            local.clone(),
                            and(
                                (*guard).clone(),
                                and(r.when.clone(), different(&f.amount, &g.amount)),
                            ),
                        );
                        if let Some(h) = search(domain, fixed, goal)? {
                            return failure(h, Violation::Conflict(f.key.clone()));
                        }
                    }
                }
                previous.push((f, local));
                covered = or(local.clone(), covered);
            }
            if let Some(h) = search(domain, fixed, and(not(covered), r.when.clone()))? {
                return failure(h, Violation::Missing(r.obligation.clone()));
            }
        }
        Ok(None)
    }
    pub(super) fn not_in(&self, other: &Self) -> ValueExpr {
        let mut any = truth(false);
        for f in &self.flows {
            let mut goal = f.when.clone();
            let mut same = false;
            for g in other.flows.iter().filter(|g| g.key == f.key) {
                if f.when == g.when && f.amount == g.amount {
                    same = true;
                    break;
                }
                goal = and(
                    goal,
                    or(not(g.when.clone()), different(&f.amount, &g.amount)),
                );
            }
            if !same {
                any = or(any, goal);
            }
        }
        any
    }
    pub(super) fn fill(&self, h: &mut Bindings) {
        for p in self.ports() {
            h.entry(p.to_owned()).or_insert_with(Q::zero);
        }
    }
    /// For each active flow seek a witness where no identical flow exists
    /// on the other side. Check both inclusions. Replay the entire history
    /// through exact::amount before returning any counterexample.
    pub fn separate(
        &self,
        other: &Self,
        domain: &[ValueExpr],
        fixed: &Bindings,
    ) -> Result<Option<Difference>, String> {
        let Some(mut s) = super::alternatives::separate(
            std::slice::from_ref(self),
            std::slice::from_ref(other),
            domain,
            fixed,
        )?
        else {
            return Ok(None);
        };
        Ok(Some(Difference {
            history: s.history,
            left: s.left.pop().ok_or("no left award")?,
            right: s.right.pop().ok_or("no right award")?,
        }))
    }
}
