//! Type-directed interpretation of a grounded derivation. Signed returns and
//! non-unit amounts go into ScalarExpr, not through a [0,1] probability port.
//! A guard that is false licenses no payment and does not imply its converse.
use super::{Derivation, Forest};
use crate::source_text::PassageText;
use exact::{
    amount::{Inputs, ScalarExpr as Expr},
    num::{PosMag, Sign, Q},
};
use std::collections::{BTreeMap, BTreeSet};

pub type Bindings = BTreeMap<String, Q>;
pub type ValueExpr = Expr<String>;
#[derive(Clone, PartialEq, Eq)]
pub enum Statement {
    Value(ValueExpr),
    Predicate(ValueExpr),
    Definition(String, ValueExpr),
    Award { when: ValueExpr, amount: ValueExpr },
}
/// Rules may refer to declared variables more than once. Each occurrence
/// reads the same binding. Reject free ports even in inactive branches.
struct Environment<'a>(&'a Bindings);
impl Inputs<String> for Environment<'_> {
    fn value(&self, key: &String) -> Q {
        self.0[key].clone()
    }
}
pub(super) fn names<'a>(expr: &'a ValueExpr, set: &mut BTreeSet<&'a str>) {
    use Expr::*;
    match expr {
        Const { .. } => (),
        Input { name } => {
            set.insert(name);
        }
        Neg { a } | Round { a, .. } => names(a, set),
        Add { a, b } | Mul { a, b } | Least { a, b } | Greatest { a, b } => {
            names(a, set);
            names(b, set);
        }
        DivOr { a, b, otherwise } => {
            names(a, set);
            names(b, set);
            names(otherwise, set);
        }
        IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            names(a, set);
            names(b, set);
            names(when_le, set);
            names(otherwise, set);
        }
    }
}
impl Statement {
    pub fn inputs(&self) -> BTreeSet<&str> {
        let mut set = BTreeSet::new();
        match self {
            Self::Value(v) | Self::Predicate(v) | Self::Definition(_, v) => names(v, &mut set),
            Self::Award { when, amount } => {
                names(when, &mut set);
                names(amount, &mut set);
            }
        }
        set
    }
    /// Substitute named definitions transitively. A cycle, even in an
    /// inactive arm, is a binding error. The valuation environment supplies
    /// only the free variables that remain after this pass.
    pub fn resolve(&self, defs: &BTreeMap<String, ValueExpr>) -> Result<Self, String> {
        fn bind(
            x: &mut ValueExpr,
            defs: &BTreeMap<String, ValueExpr>,
            pending: &mut BTreeSet<String>,
        ) -> Result<(), String> {
            use Expr::*;
            match x {
                Const { .. } => (),
                Input { name } => {
                    if let Some(expr) = defs.get(name) {
                        if !pending.insert(name.clone()) {
                            return Err(format!("cycle at {name}"));
                        }
                        let mut y = expr.clone();
                        bind(&mut y, defs, pending)?;
                        pending.remove(name);
                        *x = y;
                    }
                }
                Neg { a } | Round { a, .. } => bind(a, defs, pending)?,
                Add { a, b } | Mul { a, b } | Least { a, b } | Greatest { a, b } => {
                    bind(a, defs, pending)?;
                    bind(b, defs, pending)?;
                }
                DivOr { a, b, otherwise } => {
                    bind(a, defs, pending)?;
                    bind(b, defs, pending)?;
                    bind(otherwise, defs, pending)?;
                }
                IfLe {
                    a,
                    b,
                    when_le,
                    otherwise,
                } => {
                    for child in [a, b, when_le, otherwise] {
                        bind(child, defs, pending)?;
                    }
                }
            }
            Ok(())
        }
        let mut term = self.clone();
        let mut seen = BTreeSet::new();
        match &mut term {
            Self::Value(x) | Self::Predicate(x) | Self::Definition(_, x) => {
                bind(x, defs, &mut seen)?
            }
            Self::Award { when, amount } => {
                bind(when, defs, &mut seen)?;
                bind(amount, defs, &mut seen)?;
            }
        }
        Ok(term)
    }
    pub fn evaluate(&self, facts: &Bindings) -> Result<Option<Q>, String> {
        for n in self.inputs() {
            if !facts.contains_key(n) {
                return Err(format!("missing {n}"));
            }
        }
        let env = Environment(facts);
        Ok(match self {
            Self::Award { when, amount } => (!when.eval(&env).is_zero()).then(|| amount.eval(&env)),
            Self::Value(v) | Self::Predicate(v) | Self::Definition(_, v) => Some(v.eval(&env)),
        })
    }
}
pub(super) fn constant(x: Q) -> ValueExpr {
    Expr::Const { value: x }
}
pub(super) fn truth(v: bool) -> ValueExpr {
    constant(if v { Q::one() } else { Q::zero() })
}
pub(super) fn le(a: ValueExpr, b: ValueExpr, positive: bool) -> ValueExpr {
    Expr::IfLe {
        a: Box::new(a),
        b: Box::new(b),
        when_le: Box::new(truth(positive)),
        otherwise: Box::new(truth(!positive)),
    }
}
fn value(stack: &mut Vec<Statement>) -> Result<Box<ValueExpr>, String> {
    match stack.pop() {
        Some(Statement::Value(x)) => Ok(Box::new(x)),
        None
        | Some(Statement::Predicate(_) | Statement::Award { .. } | Statement::Definition(..)) => {
            Err("expected a value".into())
        }
    }
}
fn predicate(stack: &mut Vec<Statement>) -> Result<Box<ValueExpr>, String> {
    match stack.pop() {
        Some(Statement::Predicate(x)) => Ok(Box::new(x)),
        None | Some(Statement::Value(_) | Statement::Award { .. } | Statement::Definition(..)) => {
            Err("expected a proposition".into())
        }
    }
}
// Associativity is exact over Q. Reassociate adjacent identical operators
// only: no distribution through a guard or past a rounding site. Thus two
// derivations of (a × b × c) coalesce without choosing a parse by order.
fn product(a: Box<ValueExpr>, b: ValueExpr) -> ValueExpr {
    if let Expr::Mul { a: x, b: y } = b {
        product(Box::new(product(a, *x)), *y)
    } else {
        Expr::Mul { a, b: Box::new(b) }
    }
}
fn sum(a: Box<ValueExpr>, b: ValueExpr) -> ValueExpr {
    if let Expr::Add { a: x, b: y } = b {
        sum(Box::new(sum(a, *x)), *y)
    } else {
        Expr::Add { a, b: Box::new(b) }
    }
}
pub(super) fn apply(code: &[String], children: &[Statement]) -> Result<Statement, String> {
    use Expr::*;
    use Statement::{Predicate, Value};
    let mut stack = vec![];
    let mut used = vec![false; children.len()];
    for token in code {
        let op = token.as_str();
        let next = match op.split_once(':') {
            Some(("input", x)) if !x.is_empty() => Value(Input { name: x.to_owned() }),
            Some(("define", x)) if !x.is_empty() => {
                Statement::Definition(x.to_owned(), *value(&mut stack)?)
            }
            Some(("arg", n)) => {
                let i = n.parse::<usize>().map_err(|_| "invalid operand")?;
                let v = children.get(i).ok_or("unbound child")?;
                used[i] = true;
                v.clone()
            }
            Some(_) => return Err(format!("unknown operation {op}")),
            None => match op {
                "one" => Value(truth(true)),
                "zero" => Value(truth(false)),
                "percent" => Value(Mul {
                    a: value(&mut stack)?,
                    b: Box::new(constant(Q::from_u64_ratio(
                        Sign::Pos,
                        1,
                        PosMag::from_u64(100).expect("one hundred"),
                    ))),
                }),
                "neg" => Value(Neg {
                    a: value(&mut stack)?,
                }),
                "abs" => {
                    let a = value(&mut stack)?;
                    Value(Greatest {
                        a: a.clone(),
                        b: Box::new(Neg { a }),
                    })
                }
                "not" => Predicate(le(*predicate(&mut stack)?, truth(false), true)),
                "add" | "mul" | "min" | "max" | "gt" | "lt" | "le" | "ge" | "eq" => {
                    let b = value(&mut stack)?;
                    let a = value(&mut stack)?;
                    match op {
                        "add" => Value(sum(a, *b)),
                        "mul" => Value(product(a, *b)),
                        "min" => Value(Least { a, b }),
                        "max" => Value(Greatest { a, b }),
                        "le" => Predicate(le(*a, *b, true)),
                        "ge" => Predicate(le(*b, *a, true)),
                        "gt" => Predicate(le(*a, *b, false)),
                        "lt" => Predicate(le(*b, *a, false)),
                        "eq" => Predicate(Least {
                            a: Box::new(le(*a.clone(), *b.clone(), true)),
                            b: Box::new(le(*b, *a, true)),
                        }),
                        _ => unreachable!(),
                    }
                }
                "and" | "or" => {
                    let b = predicate(&mut stack)?;
                    let a = predicate(&mut stack)?;
                    Predicate(if op == "and" {
                        Least { a, b }
                    } else {
                        Greatest { a, b }
                    })
                }
                "choose" => {
                    let no = value(&mut stack)?;
                    let yes = value(&mut stack)?;
                    let guard = predicate(&mut stack)?;
                    Value(IfLe {
                        a: guard,
                        b: Box::new(truth(false)),
                        when_le: no,
                        otherwise: yes,
                    })
                }
                "ratio" => {
                    // A literal divisor can be checked before lowering. A
                    // variable divisor requires an explicit zero outcome.
                    let divisor = value(&mut stack)?;
                    let Const {
                        value: Q::Of { sign, size },
                    } = *divisor
                    else {
                        return Err("nonliteral or zero divisor".into());
                    };
                    Value(Mul {
                        a: value(&mut stack)?,
                        b: Box::new(constant(Q::one().over(sign, &size))),
                    })
                }
                "div_or" => {
                    let otherwise = value(&mut stack)?;
                    let b = value(&mut stack)?;
                    let a = value(&mut stack)?;
                    Value(DivOr { a, b, otherwise })
                }
                "pay" => {
                    let amount = *value(&mut stack)?;
                    let when = *predicate(&mut stack)?;
                    Statement::Award { when, amount }
                }
                _ => return Err(format!("unknown operator {op}")),
            },
        };
        stack.push(next);
    }
    if stack.len() != 1 || used.contains(&false) {
        return Err("unaccounted operand".into());
    }
    stack.pop().ok_or_else(|| "missing result".into())
}
impl Forest<'_> {
    /// Select once per packed node. A competing derivation cannot silently
    /// take the place of a missing operand, or switch between uses.
    pub fn lower(
        &self,
        root: usize,
        assignment: &BTreeMap<usize, usize>,
    ) -> Result<(Statement, Vec<PassageText>), String> {
        let mut values = BTreeMap::<usize, Statement>::new();
        let mut evidence = Vec::new();
        let mut definition = None;
        let mut work = vec![(root, false)];
        while let Some((i, reduce)) = work.pop() {
            if values.contains_key(&i) {
                continue;
            }
            let node = self.entries.get(i).ok_or("foreign constituent")?;
            let choices: Vec<_> = if let Some(&id) = assignment.get(&i) {
                vec![node
                    .alternatives
                    .iter()
                    .nth(id)
                    .ok_or("nonexistent reading")?]
            } else {
                node.alternatives.iter().collect()
            };
            if !reduce {
                work.push((i, true));
                for d in choices {
                    if let Derivation::Apply(_, args) = d {
                        work.extend(args.iter().rev().map(|j| (*j, false)));
                    }
                }
                continue;
            }
            let mut result = None;
            for d in choices {
                let term = match d {
                    Derivation::Literal => {
                        let raw = self
                            .source
                            .text_at(&self.cite(i)?)
                            .map_err(|e| e.to_string())?;
                        Statement::Value(constant(
                            super::quantity(raw).ok_or("invalid numeric operand")?,
                        ))
                    }
                    Derivation::Relative(k) => {
                        let r = &self.relative[*k];
                        if r.literal.is_none()
                            && definition.replace(&r.site).is_some_and(|s| s != &r.site)
                        {
                            return Err(
                                "separate relative-change definitions need separate axes".into()
                            );
                        }
                        evidence.push(
                            self.source
                                .cite(self.page, r.site.clone())
                                .map_err(|e| e.to_string())?,
                        );
                        evidence.push(
                            self.source
                                .cite(self.page, r.label.clone())
                                .map_err(|e| e.to_string())?,
                        );
                        match &r.literal {
                            Some(x) => apply(&r.code, &[Statement::Value(constant(x.clone()))])?,
                            None => apply(&r.code, &[])?,
                        }
                    }
                    Derivation::Apply(p, args) => {
                        let xs: Vec<_> = args.iter().map(|j| values[j].clone()).collect();
                        apply(&self.grammar.productions[*p].action, &xs)?
                    }
                };
                if result.as_ref().is_some_and(|old| old != &term) {
                    return Err(format!(
                        "competing readings at node {i} {}: {}",
                        node.key.kind,
                        self.source
                            .text_at(&self.cite(i)?)
                            .map_err(|e| e.to_string())?
                    ));
                }
                result = Some(term);
            }
            evidence.push(self.cite(i)?);
            values.insert(i, result.ok_or("empty derivation")?);
        }
        Ok((values.remove(&root).ok_or("missing root")?, evidence))
    }
}
