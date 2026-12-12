//! A finite relation of named, coupled semantic choices. Each row binds an arbitrary
//! number of operands. A repeated name is the *same* choice everywhere, including
//! across different programs. No assumption of independence between different names.
//! The natural join is streamed. A marginal is retained once at its source, not turned
//! into a product weight for each use. Neither support nor weights are venue constraints.
use crate::prefill::{IntervalQuestion, Reply};
use crate::program::{Binding, Fault, Kind, Node, Operand, Program};
use std::collections::{BTreeMap, BTreeSet};

pub type Key = [u8; 32];

/// Text equality cannot couple two different contracts' disclosures. Share by the
/// source, version, layer and byte address of the semantic dependency itself.
pub fn dependency(site: &crate::source_text::PassageText, role: &str) -> Result<Key, String> {
    use sha2::{Digest, Sha256};
    let address = crate::prefill::address(site).map_err(|e| e.to_string())?;
    Ok(Sha256::digest(serde_json::json!([address, role]).to_string().as_bytes()).into())
}
pub type Assignment = BTreeMap<Key, String>;
pub type Reports = BTreeMap<Key, BTreeMap<String, f64>>;

/// A row in a factor. Atom names come from the source partition or publication address.
#[derive(Clone)]
pub struct Row<'a> {
    pub choices: Assignment,
    pub inputs: Vec<(&'a Operand, Binding)>,
}

/// A conditional effect relation, not independent probabilities for its paths. A
/// marginal appears exactly once. The support records the full shared assignment.
pub struct Projection<'a> {
    pub marginals: BTreeMap<Key, BTreeMap<String, f64>>,
    pub effects: BTreeMap<Assignment, Vec<(&'a Node, bool)>>,
    pub conditional: BTreeMap<Assignment, Reports>,
}

impl crate::prefill::AttachmentQuestion {
    /// One latent binding choice for the entire graph. Computationally identical
    /// consequences still retain their supporting readings for subsequent revisions.
    /// A source which cannot bind one alternative invalidates the projection, rather
    /// than silently conditioning the law on the successful ones.
    pub fn project<'a>(
        &'a self,
        reply: Option<&Reply>,
        mut observations: impl FnMut(&'a Program) -> Result<Joint<'a>, String>,
    ) -> Result<Projection<'a>, String> {
        let mut effects = BTreeMap::new();
        let mut conditional = BTreeMap::new();
        let mut marginals = BTreeMap::new();
        let mut names = BTreeMap::new();
        match (&self.question, reply) {
            (Some(question), Some(answer)) => {
                let law = question.read(answer).map_err(|e| format!("{e:?}"))?;
                let mut atoms = BTreeMap::new();
                for (i, p) in law {
                    let atom = format!("binding_{i}");
                    atoms.insert(atom.clone(), p);
                    names.insert(i, (question.digest(), atom));
                }
                if names.len() != self.programs.len() {
                    return Err("incomplete attachment law".to_owned());
                }
                marginals.insert(question.digest(), atoms);
            }
            (None, None) if self.programs.len() == 1 => {}
            _ => return Err("response does not match residual dependency".to_owned()),
        }
        for (i, p) in self.programs.iter().enumerate() {
            let inputs = observations(p)?;
            // A distribution conditional on a different attachment is not a global
            // marginal. Do not pool such reports under the same name.
            if !inputs.marginals().is_empty() {
                if let Some((source, atom)) = names.get(&i) {
                    conditional.insert(
                        BTreeMap::from([(*source, atom.clone())]),
                        inputs.marginals().clone(),
                    );
                } else {
                    marginals.extend(inputs.marginals().clone());
                }
            }
            let mut conflict = false;
            inputs.visit(&[p], |assignment, values| {
                let mut key = assignment.clone();
                if let Some((source, atom)) = names.get(&i) {
                    conflict |= key.insert(*source, atom.clone()).is_some();
                }
                conflict |= effects.insert(key, values[0].clone()).is_some();
            })?;
            if conflict {
                return Err("repeated or aliased assignment".to_owned());
            }
        }
        Ok(Projection {
            marginals,
            effects,
            conditional,
        })
    }
}

#[derive(Default)]
pub struct Joint<'a> {
    factors: Vec<Vec<Row<'a>>>,
    marginals: BTreeMap<Key, BTreeMap<String, f64>>,
}

impl<'a> Joint<'a> {
    pub fn marginals(&self) -> &BTreeMap<Key, BTreeMap<String, f64>> {
        &self.marginals
    }

    pub fn factor(&mut self, rows: Vec<Row<'a>>) -> Result<(), String> {
        let first = rows.first().ok_or("empty factor")?;
        if first.inputs.is_empty() || (rows.len() > 1 && first.choices.is_empty()) {
            return Err("unaddressed factor".to_owned());
        }
        let mut seen = BTreeSet::new();
        for row in &rows {
            if !first.choices.keys().eq(row.choices.keys())
                || !seen.insert(&row.choices)
                || row.choices.values().any(String::is_empty)
                || !first
                    .inputs
                    .iter()
                    .map(|(i, _)| *i)
                    .eq(row.inputs.iter().map(|(i, _)| *i))
            {
                return Err("inconsistent factor schema or repeated joint assignment".to_owned());
            }
        }
        let mut rows = rows;
        rows.sort_by(|a, b| a.choices.cmp(&b.choices));
        self.factors.push(rows);
        Ok(())
    }

    pub fn bind(&mut self, input: &'a Operand, binding: Binding) -> Result<(), String> {
        self.factor(vec![Row {
            choices: Assignment::new(),
            inputs: vec![(input, binding)],
        }])
    }

    /// Use the complete, version-checked distribution, including zero entries. A teacher's
    /// score is a marginal report to calibrate, not a license to discard the other atoms.
    pub fn interval(
        &mut self,
        program: &'a Program,
        site: &IntervalQuestion,
        reply: &Reply,
    ) -> Result<(), String> {
        let inputs = program.inputs();
        let lower = inputs
            .get(site.lower_slot)
            .ok_or("missing lower endpoint")?;
        let upper = inputs
            .get(site.upper_slot)
            .ok_or("missing upper endpoint")?;
        if site.operands != [lower.cite.clone(), upper.cite.clone()]
            || site.clause != *program.clause()
        {
            return Err("question belongs to different operands".to_owned());
        }
        let id = site.question.digest();
        let law = site.question.read(reply).map_err(|e| format!("{e:?}"))?;
        let mut probabilities = BTreeMap::new();
        let mut rows = Vec::new();
        for (atom, p) in law {
            let name = format!(
                "membership_{}{}",
                u8::from(atom.lower),
                u8::from(atom.upper)
            );
            probabilities.insert(name.clone(), p);
            rows.push(Row {
                choices: BTreeMap::from([(id, name)]),
                inputs: vec![
                    (lower, Binding::Included(atom.lower)),
                    (upper, Binding::Included(atom.upper)),
                ],
            });
        }
        if self
            .marginals
            .get(&id)
            .is_some_and(|old| old != &probabilities)
        {
            return Err("inconsistent marginal at shared decision".to_owned());
        }
        self.factor(rows)?;
        self.marginals.insert(id, probabilities);
        Ok(())
    }

    /// Unweighted support of an interval. An identical lower and upper number has only
    /// one equality cell. Repeated uses must provide the same semantic dependency key.
    pub fn membership(
        &mut self,
        key: Key,
        lower: &'a Operand,
        upper: &'a Operand,
    ) -> Result<(), String> {
        let (
            Kind::Boundary {
                operator: a,
                bound: lo,
                lower: true,
            },
            Kind::Boundary {
                operator: b,
                bound: hi,
                lower: false,
            },
        ) = (&lower.kind, &upper.kind)
        else {
            return Err("not an interval".to_owned());
        };
        if a != b || lower.cite.original().version != upper.cite.original().version {
            return Err("different intervals".to_owned());
        }
        let mut rows = Vec::new();
        for l in [false, true] {
            for u in [false, true] {
                if lo == hi && l != u {
                    continue;
                }
                rows.push(Row {
                    choices: BTreeMap::from([(
                        key,
                        format!("membership_{}{}", u8::from(l), u8::from(u)),
                    )]),
                    inputs: vec![(lower, Binding::Included(l)), (upper, Binding::Included(u))],
                });
            }
        }
        self.factor(rows)
    }

    /// Evaluate every claim under *one* shared assignment. Do not silently condition a
    /// reported law on the join: a lost positive-mass atom is an inconsistent report.
    pub fn visit(
        &self,
        programs: &[&'a Program],
        mut emit: impl FnMut(&Assignment, &[Vec<(&'a Node, bool)>]),
    ) -> Result<(), String> {
        if programs.is_empty() {
            return Err("no programs".to_owned());
        }
        // Validate slot identity and the support of every reported marginal before
        // publishing the first row. An error on a later row cannot leak a prefix.
        let mut addressed = BTreeSet::new();
        for factor in &self.factors {
            let first = factor.first().ok_or("empty factor")?;
            for (slot, _) in &first.inputs {
                if !addressed.insert(std::ptr::from_ref(*slot))
                    || !programs
                        .iter()
                        .any(|p| p.inputs().iter().any(|o| std::ptr::eq(o, *slot)))
                {
                    return Err("repeated or foreign slot".to_owned());
                }
            }
            for row in factor {
                for ((slot, binding), (expected, _)) in row.inputs.iter().zip(&first.inputs) {
                    if !std::ptr::eq(*slot, *expected) {
                        return Err("foreign input in factor".to_owned());
                    }
                    let valid = match (&slot.kind, binding) {
                        (Kind::Measurement, Binding::Measurement(_))
                        | (Kind::Parameter, Binding::Parameter(_))
                        | (Kind::Midpoint { .. }, Binding::MidpointUp(_))
                        | (Kind::Boundary { .. }, Binding::Included(_))
                        | (Kind::Proposition, Binding::Proposition(_)) => true,
                        (Kind::Samples { count, .. }, Binding::Samples(xs)) => {
                            xs.len() == *count && *count != 0
                        }
                        _ => false,
                    };
                    if !valid {
                        return Err("binding type differs from declared operand".to_owned());
                    }
                }
            }
        }
        if programs
            .iter()
            .flat_map(|p| p.inputs())
            .any(|slot| !addressed.contains(&std::ptr::from_ref(slot)))
        {
            return Err("unbound input".to_owned());
        }
        if !self.marginals.is_empty() {
            let mut support = BTreeSet::new();
            self.join(
                0,
                &mut Assignment::new(),
                &mut Vec::new(),
                &mut |choice, _| {
                    for (k, v) in choice {
                        if self.marginals.contains_key(k) {
                            support.insert((*k, v.clone()));
                        }
                    }
                    Ok(())
                },
            )
            .map_err(|e| format!("{e:?}"))?;
            for (k, m) in &self.marginals {
                for (v, p) in m {
                    if *p > 0.0 && !support.contains(&(*k, v.clone())) {
                        return Err("join excluded a reported atom".to_owned());
                    }
                }
            }
        }
        let mut any = false;
        self.join(
            0,
            &mut Assignment::new(),
            &mut Vec::new(),
            &mut |choice, bindings| {
                let effects = programs
                    .iter()
                    .map(|p| {
                        let inputs = bindings
                            .iter()
                            .filter(|(o, _)| p.inputs().iter().any(|v| std::ptr::eq(*o, v)))
                            .cloned();
                        p.evaluate(inputs)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                any = true;
                emit(choice, &effects);
                Ok(())
            },
        )
        .map_err(|e| format!("{e:?}"))?;
        if !any {
            return Err("incompatible semantic factors".to_owned());
        }
        Ok(())
    }

    fn join(
        &self,
        depth: usize,
        choices: &mut Assignment,
        bindings: &mut Vec<(&'a Operand, Binding)>,
        emit: &mut impl FnMut(&Assignment, &[(&'a Operand, Binding)]) -> Result<(), Fault>,
    ) -> Result<(), Fault> {
        let Some(rows) = self.factors.get(depth) else {
            return emit(choices, bindings);
        };
        for row in rows {
            if row
                .choices
                .iter()
                .any(|(k, v)| choices.get(k).is_some_and(|x| x != v))
            {
                continue;
            }
            let mut added = Vec::new();
            for (k, v) in &row.choices {
                if let std::collections::btree_map::Entry::Vacant(e) = choices.entry(*k) {
                    e.insert(v.clone());
                    added.push(*k);
                }
            }
            let start = bindings.len();
            bindings.extend(row.inputs.iter().cloned());
            self.join(depth + 1, choices, bindings, emit)?;
            bindings.truncate(start);
            for k in added {
                choices.remove(&k);
            }
        }
        Ok(())
    }
}
