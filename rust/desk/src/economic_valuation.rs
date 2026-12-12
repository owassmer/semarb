//! Public conditional effects carried beside a native problem. Never serialized
//! into the authenticated exact decision, used to suppress a funding world,
//! multiplied by an assumed probability, or mistaken for spendable funds.
use exact::name::Agreement;
use reading::{
    corpus::{Closure, Corpus, Rulebook},
    formula::{Awards, Bindings, Graph},
    governing::{Delta, Public},
};
use std::collections::{BTreeMap, BTreeSet};
use view::{scoped_key, Key, View};

/// An exploratory implication carries the specific reason it needs more
/// evidence. It cannot be consumed as the filed reading of a claim.
pub struct Inquiry<'a> {
    pub reason: &'a str,
    pub effects: Awards,
}
/// One simultaneous measurement intervention. An empty award set means
/// that no cited consequence activated, distinct from a zero award.
pub struct Projection<'a> {
    pub cut: u64,
    pub inferred: BTreeMap<Key, Awards>,
    pub exploratory: BTreeMap<Key, Inquiry<'a>>,
}
#[derive(Default)]
pub struct Valuation {
    cut: u64,
    public: Public,
    faults: BTreeMap<Key, String>,
    candidates: BTreeMap<Key, Graph>,
    ports: BTreeMap<String, BTreeSet<Key>>,
}
impl Valuation {
    pub(super) fn new(cut: u64) -> Self {
        Self {
            cut,
            ..Self::default()
        }
    }
    pub fn cut(&self) -> u64 {
        self.cut
    }
    pub fn filed(&self) -> &Public {
        &self.public
    }
    pub fn faults(&self) -> &BTreeMap<Key, String> {
        &self.faults
    }
    pub fn inquiry(&self, key: &Key) -> Option<(&Graph, &str)> {
        Some((self.candidates.get(key)?, self.faults.get(key)?.as_str()))
    }
    fn remove(&mut self, key: &Key) {
        self.faults.remove(key);
        if let Some(g) = self.candidates.remove(key) {
            for port in g.ports() {
                if let Some(group) = self.ports.get_mut(port) {
                    group.remove(key);
                    if group.is_empty() {
                        self.ports.remove(port);
                    }
                }
            }
        }
    }
    fn apply(&mut self, delta: Delta) {
        for k in delta
            .updated
            .iter()
            .chain(&delta.retired)
            .chain(delta.faults.keys())
        {
            self.remove(k);
        }
        self.faults.extend(delta.faults);
        for (k, g) in delta.conditional {
            for port in g.ports() {
                self.ports
                    .entry(port.to_owned())
                    .or_default()
                    .insert(k.clone());
            }
            self.candidates.insert(k, g);
        }
    }
    pub(super) fn observe(&mut self, b: &Rulebook<'_>, s: &Closure<'_>) {
        match self.public.observe(b, s) {
            Ok(delta) => self.apply(delta),
            Err(reason) => {
                let key = scoped_key(b.listing.agreement.id());
                self.remove(&key);
                self.faults.insert(key, reason);
            }
        }
    }
    /// Advance a uniquely held working projection from the changed public
    /// agreements and the affected sources returned by the corpus operation.
    /// An immutable issued decision always retains its own evidence cut.
    pub fn refresh(
        &mut self,
        view: &View,
        corpus: &Corpus,
        changed: &[Agreement],
        sources: &[Key],
    ) -> Result<(), String> {
        if view.cut_u64() < self.cut {
            return Err("valuation cut regressed".into());
        }
        let delta = self.public.refresh(view, corpus, changed, sources)?;
        self.apply(delta);
        self.cut = view.cut_u64();
        Ok(())
    }
    /// Only claims incident to changed ports are evaluated. All operands of
    /// those claims must be supplied together at the valuation cut.
    pub fn reprice<'a>(
        &self,
        cut: u64,
        changed: impl IntoIterator<Item = &'a str>,
        world: &Bindings,
    ) -> Result<Projection<'_>, String> {
        if cut != self.cut {
            return Err("valuation and evidence cuts disagree".into());
        }
        let changed = changed.into_iter().collect::<BTreeSet<_>>();
        let inferred = self.public.project(changed.iter().copied(), world)?;
        let keys = changed
            .into_iter()
            .flat_map(|port| self.ports.get(port).into_iter().flatten())
            .collect::<BTreeSet<_>>();
        let mut exploratory = BTreeMap::new();
        for key in keys {
            let (graph, reason) = self.inquiry(key).ok_or("missing exploratory dependency")?;
            let effects = graph.evaluate(world)?;
            exploratory.insert(key.clone(), Inquiry { reason, effects });
        }
        Ok(Projection {
            cut,
            inferred,
            exploratory,
        })
    }
}
