//! A straight-line program over the exact scalar algebra. Slots 0..inputs.len()
//! are external; step i produces slot inputs.len()+i. Every operator argument,
//! including the untaken arm of a choice, must name an earlier slot. Reading
//! only emits instructions; no float conversion or numerical evaluation here.
use exact::amount::{LegCombine, Rounding, ScalarExpr, Shapes};
use exact::num::{PosQ, Q};
use exact::unit::{Denominator, Dimension, Shape, UnitSpec};
use std::collections::{BTreeMap, BTreeSet};

pub type Slot = usize;
type Step = ScalarExpr<Slot>;

/// Meaning of a port, scoped to a declaration by the leg index or the cited
/// provision requiring it. The settlement fraction is a value of the selected
/// side. A pending component has no such observation yet.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Field {
    Determined(usize),
    Selected(usize),
    /// An external event, exercise of discretion, adjudication or other fact.
    Fact(usize),
    /// An external scalar (including the holder's original consideration).
    Amount(usize),
}

pub use exact::circuit::Sort;

pub struct Port {
    pub field: Field,
    pub sort: Sort,
}

pub struct Circuit {
    inputs: Vec<Port>,
    pub(super) units: Vec<UnitSpec>,
    steps: Vec<Step>,
    pub(super) sorts: Vec<Sort>,
    uses: Vec<Vec<usize>>,
}
impl Circuit {
    pub fn inputs(&self) -> &[Port] {
        &self.inputs
    }
    pub fn steps(&self) -> &[Step] {
        &self.steps
    }
    pub fn sort(&self, at: Slot) -> Option<Sort> {
        self.sorts.get(at).copied()
    }
    /// Direct consumers, including condition operands. A change can be
    /// propagated in slot order without enumerating assignments or all legs.
    pub fn consumers(&self, at: Slot) -> Option<&[Slot]> {
        self.uses.get(at).map(Vec::as_slice)
    }
    pub fn slots(&self) -> usize {
        self.sorts.len()
    }
}

struct Prior(usize);
impl Shapes<usize> for Prior {
    fn shape(&self, input: &usize) -> Option<Shape> {
        (*input < self.0).then(Shape::pure)
    }
}

/// Every step in this normalized program is a pure ratio or predicate. The
/// parent settlement asset/face and any conversions remain explicit bindings;
/// quantities of incompatible assets are not scalar inputs to this language.
pub struct Builder {
    code: Circuit,
    ports: BTreeMap<Field, Slot>,
    constants: Vec<(Q, Sort, Slot)>,
}

fn read(name: usize) -> Box<Step> {
    Box::new(Step::Input { name })
}

impl Builder {
    pub fn new(fields: impl IntoIterator<Item = Field>) -> Result<Self, String> {
        let mut inputs = Vec::new();
        let mut ports = BTreeMap::new();
        let mut sorts = Vec::new();
        for field in fields {
            if ports.insert(field, inputs.len()).is_some() {
                return Err("duplicate external port".into());
            }
            let sort = match field {
                Field::Determined(_) | Field::Fact(_) => Sort::Flag,
                Field::Selected(_) | Field::Amount(_) => Sort::Scalar,
            };
            sorts.push(sort);
            inputs.push(Port { field, sort });
        }
        let uses = vec![Vec::new(); inputs.len()];
        Ok(Self {
            code: Circuit {
                units: (0..inputs.len())
                    .map(|_| UnitSpec::of(Dimension::Ratio, Denominator::One, PosQ::one()))
                    .collect(),
                inputs,
                steps: Vec::new(),
                sorts,
                uses,
            },
            ports,
            constants: Vec::new(),
        })
    }
    pub fn slots(&self) -> usize {
        self.code.slots()
    }
    pub fn port(&self, key: Field) -> Result<Slot, String> {
        self.ports
            .get(&key)
            .copied()
            .ok_or_else(|| format!("unbound port {key:?}"))
    }
    fn require(&self, i: Slot, sort: Sort) -> Result<(), String> {
        if self.code.sort(i) != Some(sort) {
            return Err(format!("wrong sort or non-prior slot {i}"));
        }
        Ok(())
    }
    fn push(&mut self, expr: Step, sort: Sort, dependencies: &[Slot]) -> Result<Slot, String> {
        let at = self.code.slots();
        if !expr.shape(&Prior(at)).is_some_and(|d| d.is(&Shape::pure())) {
            return Err("invalid scalar expression or forward reference".into());
        }
        for &i in dependencies {
            let used = self.code.uses.get_mut(i).ok_or("foreign dependency")?;
            if used.last() != Some(&at) {
                used.push(at);
            }
        }
        self.code.uses.push(Vec::new());
        self.code.sorts.push(sort);
        self.code.steps.push(expr);
        Ok(at)
    }
    fn constant(&mut self, value: Q, sort: Sort) -> Result<Slot, String> {
        if let Some((_, _, i)) = self
            .constants
            .iter()
            .find(|(q, s, _)| q == &value && *s == sort)
        {
            return Ok(*i);
        }
        let i = self.push(
            Step::Const {
                value: value.clone(),
            },
            sort,
            &[],
        )?;
        self.constants.push((value, sort, i));
        Ok(i)
    }
    pub fn scalar(&mut self, x: Q) -> Result<Slot, String> {
        self.constant(x, Sort::Scalar)
    }
    pub fn flag(&mut self, b: bool) -> Result<Slot, String> {
        self.constant(if b { Q::one() } else { Q::zero() }, Sort::Flag)
    }
    pub fn count(&mut self, n: usize) -> Result<Slot, String> {
        self.scalar(Q::from_u64(u64::try_from(n).map_err(|_| "count overflow")?))
    }
    pub fn neg(&mut self, i: Slot) -> Result<Slot, String> {
        self.require(i, Sort::Scalar)?;
        self.push(Step::Neg { a: read(i) }, Sort::Scalar, &[i])
    }
    pub fn round(&mut self, i: Slot, mode: Rounding, quantum: PosQ) -> Result<Slot, String> {
        self.require(i, Sort::Scalar)?;
        self.push(
            Step::Round {
                mode,
                quantum,
                a: read(i),
            },
            Sort::Scalar,
            &[i],
        )
    }
    pub fn divide(&mut self, i: Slot, j: Slot, otherwise: Slot) -> Result<Slot, String> {
        for k in [i, j, otherwise] {
            self.require(k, Sort::Scalar)?;
        }
        self.push(
            Step::DivOr {
                a: read(i),
                b: read(j),
                otherwise: read(otherwise),
            },
            Sort::Scalar,
            &[i, j, otherwise],
        )
    }
    pub fn combine(&mut self, op: LegCombine, i: Slot, j: Slot) -> Result<Slot, String> {
        let sort = self.code.sort(i).ok_or("unknown operand")?;
        self.require(j, sort)?;
        if sort == Sort::Flag && matches!(op, LegCombine::Sum | LegCombine::Product) {
            return Err("convert a predicate to an indicator before arithmetic".into());
        }
        let (a, b) = (read(i), read(j));
        let expr = match op {
            LegCombine::Sum => Step::Add { a, b },
            LegCombine::Product => Step::Mul { a, b },
            LegCombine::Least => Step::Least { a, b },
            LegCombine::Greatest => Step::Greatest { a, b },
        };
        self.push(expr, sort, &[i, j])
    }
    pub fn le(&mut self, i: Slot, j: Slot) -> Result<Slot, String> {
        self.require(i, Sort::Scalar)?;
        self.require(j, Sort::Scalar)?;
        let yes = self.flag(true)?;
        let no = self.flag(false)?;
        self.push(
            Step::IfLe {
                a: read(i),
                b: read(j),
                when_le: read(yes),
                otherwise: read(no),
            },
            Sort::Flag,
            &[i, j, yes, no],
        )
    }
    pub fn choose(&mut self, guard: Slot, yes: Slot, no: Slot) -> Result<Slot, String> {
        self.require(guard, Sort::Flag)?;
        let sort = self.code.sort(yes).ok_or("unknown continuation")?;
        self.require(no, sort)?;
        let zero = self.flag(false)?;
        self.push(
            Step::IfLe {
                a: read(guard),
                b: read(zero),
                when_le: read(no),
                otherwise: read(yes),
            },
            sort,
            &[guard, zero, no, yes],
        )
    }
    pub fn not(&mut self, guard: Slot) -> Result<Slot, String> {
        let yes = self.flag(true)?;
        let no = self.flag(false)?;
        self.choose(guard, no, yes)
    }
    pub fn indicator(&mut self, guard: Slot) -> Result<Slot, String> {
        let one = self.scalar(Q::one())?;
        let zero = self.scalar(Q::zero())?;
        self.choose(guard, one, zero)
    }
    pub fn fold(&mut self, op: LegCombine, values: &[Slot]) -> Result<Slot, String> {
        match values {
            [] => Err("empty aggregation without a declared identity".into()),
            [only] => {
                self.code.sort(*only).ok_or("foreign singleton")?;
                Ok(*only)
            }
            xs => {
                let (a, b) = xs.split_at(xs.len() / 2);
                let x = self.fold(op, a)?;
                let y = self.fold(op, b)?;
                self.combine(op, x, y)
            }
        }
    }
    /// Fuse a rank prefix with a commutative reduction. For all-but-one,
    /// carry the minimum (or maximum) up a balanced tournament. The other
    /// outputs of those n-1 comparisons are exactly the retained multiset,
    /// including ties. No division by a possibly zero tail value.
    pub fn rank_fold(
        &mut self,
        kind: LegCombine,
        xs: &[Slot],
        down: bool,
        keep: usize,
        discarded: &mut Vec<(Slot, Sort)>,
    ) -> Result<Slot, String> {
        if keep == 0 || keep > xs.len() {
            return Err("invalid retained count".into());
        }
        for &slot in xs {
            self.require(slot, Sort::Scalar)?;
        }
        let (ahead, behind) = if down {
            (LegCombine::Greatest, LegCombine::Least)
        } else {
            (LegCombine::Least, LegCombine::Greatest)
        };
        if keep == xs.len() {
            return self.fold(kind, xs);
        }
        if keep == 1 {
            return self.fold(ahead, xs);
        }
        let mut work = xs.to_vec();
        if keep == xs.len() - 1 {
            let mut retained = Vec::with_capacity(keep);
            while work.len() > 1 {
                let mut next = Vec::with_capacity(work.len().div_ceil(2));
                let (pairs, rest) = work.as_chunks::<2>();
                for pair in pairs {
                    retained.push(self.combine(ahead, pair[0], pair[1])?);
                    next.push(self.combine(behind, pair[0], pair[1])?);
                }
                next.extend_from_slice(rest);
                work = next;
            }
            discarded.push((work[0], Sort::Scalar));
            self.fold(kind, &retained)
        } else {
            self.order(&mut work, down)?;
            discarded.extend(work[keep..].iter().map(|&i| (i, Sort::Scalar)));
            self.fold(kind, &work[..keep])
        }
    }
    /// Fixed topology, independent of realized values. Batcher's bitonic
    /// merge on arbitrary length: compare across the largest power of two
    /// strictly smaller than n, then merge both halves without padding.
    pub fn order(&mut self, values: &mut [Slot], descending: bool) -> Result<(), String> {
        // classified(wire_fact): sorting network base case (0 or 1 element is already ordered)
        if values.len() < 2 {
            if let Some(&i) = values.first() {
                self.require(i, Sort::Scalar)?;
            }
            return Ok(());
        }
        let (left, right) = values.split_at_mut(values.len() / 2);
        self.order(left, !descending)?;
        self.order(right, descending)?;
        self.merge(values, descending)
    }
    fn merge(&mut self, x: &mut [Slot], down: bool) -> Result<(), String> {
        // classified(wire_fact): bitonic merge base case (0 or 1 element requires no comparator)
        if x.len() < 2 {
            return Ok(());
        }
        let gap = 1usize << (usize::BITS - 1 - (x.len() - 1).leading_zeros());
        for i in 0..x.len() - gap {
            let j = i + gap;
            let hi = self.combine(LegCombine::Greatest, x[i], x[j])?;
            let lo = self.combine(LegCombine::Least, x[i], x[j])?;
            (x[i], x[j]) = if down { (hi, lo) } else { (lo, hi) };
        }
        let (left, right) = x.split_at_mut(gap);
        self.merge(left, down)?;
        self.merge(right, down)
    }
    pub fn finish(self, outputs: &[(Slot, Sort)]) -> Result<Circuit, String> {
        if outputs.is_empty() {
            return Err("no circuit outputs".into());
        }
        let mut declared = BTreeSet::new();
        for &(i, s) in outputs {
            self.require(i, s)?;
            declared.insert(i);
        }
        // Reject a discarded computation, even if the other outputs type-check.
        for (i, users) in self.code.uses.iter().enumerate() {
            if users.is_empty() && !declared.contains(&i) {
                return Err(format!("detached slot {i}"));
            }
        }
        Ok(self.code)
    }
}
