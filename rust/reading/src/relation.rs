//! Joint support of two predicates under a condition (`docs/SYSTEM_ONE.md`, section 3).
//!
//! Two statements A and B, each of which can be true and can be false, have four joint outcomes:
//! both true, A alone, B alone, neither. Which of them are possible is the relation. Of the sixteen
//! sets of joint outcomes, the empty set is no world, and eight make a statement constant (A never
//! false, say), so seven remain, and they exclude one another and cover every case: MacCartney and
//! Manning's inventory. Once the compiled rules establish the support, the relation is a
//! projection of that support. A choice is for programs that disagree about it.
//!
//! It is asked in both orders, A first and B first, since its options are symmetric under that
//! exchange: the answer with B first is read from A to B by exchanging its two implications, and
//! the two are pooled geometrically. Both orders and the pool are kept whole: no top choice, no
//! cutoff. Where the two orders give no relation positive probability together, there is no pool,
//! and that is said as what it is.
//!
//! An empty cell is a wall, a linear restriction on prices: both-true empty gives
//! P(A) + P(B) ≤ 1, A-alone empty P(A) ≤ P(B), B-alone empty P(B) ≤ P(A), neither empty
//! P(A) + P(B) ≥ 1. A reading gives each cell the probability that it is empty, in each order and
//! pooled. A wall that rests on a reading, this question's or a compile's, is a credal restriction
//! at that reader version's measured soundness; only a restriction every record establishes (the
//! venue's own stated and enforced structure) is certified. Which walls are acted on is the
//! funding law's decision, not the reader's.

use std::fmt;

use serde_json::{json, Value};

/// One of the four joint outcomes of two statements.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Cell {
    /// A true and B true.
    Both,
    /// A true and B false.
    AAlone,
    /// A false and B true.
    BAlone,
    /// A false and B false.
    Neither,
}

impl Cell {
    /// The four cells, in this order.
    pub const ALL: [Cell; 4] = [Cell::Both, Cell::AAlone, Cell::BAlone, Cell::Neither];

    pub fn of(a: bool, b: bool) -> Self {
        match (a, b) {
            (true, true) => Self::Both,
            (true, false) => Self::AAlone,
            (false, true) => Self::BAlone,
            (false, false) => Self::Neither,
        }
    }

    fn bit(self) -> usize {
        match self {
            Self::Both => 1,
            Self::AAlone => 2,
            Self::BAlone => 4,
            Self::Neither => 8,
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::Both => "A and B both hold",
            Self::AAlone => "A holds and B does not",
            Self::BAlone => "B holds and A does not",
            Self::Neither => "neither A nor B holds",
        }
    }

    /// The cell read with B first: A alone and B alone exchange.
    pub fn swapped(self) -> Cell {
        match self {
            Cell::Both => Cell::Both,
            Cell::AAlone => Cell::BAlone,
            Cell::BAlone => Cell::AAlone,
            Cell::Neither => Cell::Neither,
        }
    }
}

/// The seven relations two contingent statements can stand in.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Relation {
    /// True in exactly the same worlds.
    Equivalent,
    /// A implies B, and not the reverse.
    AImpliesB,
    /// B implies A, and not the reverse.
    BImpliesA,
    /// Each is the negation of the other.
    Negation,
    /// Mutually exclusive, and both can be false.
    MutuallyExclusive,
    /// Collectively exhaustive, and both can be true.
    CollectivelyExhaustive,
    /// Every joint outcome is possible.
    Independent,
}

impl Relation {
    /// The seven, in the order the question names them.
    pub const ALL: [Relation; 7] = [
        Relation::Equivalent,
        Relation::AImpliesB,
        Relation::BImpliesA,
        Relation::Negation,
        Relation::MutuallyExclusive,
        Relation::CollectivelyExhaustive,
        Relation::Independent,
    ];

    /// Its place among the seven.
    pub fn index(self) -> usize {
        match self {
            Relation::Equivalent => 0,
            Relation::AImpliesB => 1,
            Relation::BImpliesA => 2,
            Relation::Negation => 3,
            Relation::MutuallyExclusive => 4,
            Relation::CollectivelyExhaustive => 5,
            Relation::Independent => 6,
        }
    }

    /// The option's key in the question.
    pub fn key(self) -> &'static str {
        match self {
            Relation::Equivalent => "equivalent",
            Relation::AImpliesB => "a_implies_b",
            Relation::BImpliesA => "b_implies_a",
            Relation::Negation => "negation",
            Relation::MutuallyExclusive => "mutually_exclusive",
            Relation::CollectivelyExhaustive => "collectively_exhaustive",
            Relation::Independent => "independent",
        }
    }

    /// The option as the question names it: the relation, with the clause that keeps it apart
    /// from the others where one is needed, and nothing of how to judge it.
    pub fn label(self) -> &'static str {
        match self {
            Relation::Equivalent => "A and B are true in exactly the same cases.",
            Relation::AImpliesB => {
                "Whenever A is true B is true, and B can be true while A is false."
            }
            Relation::BImpliesA => {
                "Whenever B is true A is true, and A can be true while B is false."
            }
            Relation::Negation => "Exactly one of A and B is true in every case.",
            Relation::MutuallyExclusive => "A and B are never both true, and both can be false.",
            Relation::CollectivelyExhaustive => {
                "At least one of A and B is true in every case, and both can be true."
            }
            Relation::Independent => "A and B can each be true or false whatever the other is.",
        }
    }

    /// Whether the relation allows this joint outcome.
    pub fn allows(self, cell: Cell) -> bool {
        match (self, cell) {
            (Relation::Independent, Cell::Both | Cell::AAlone | Cell::BAlone | Cell::Neither) => {
                true
            }
            (Relation::Equivalent, Cell::Both | Cell::Neither) => true,
            (Relation::Equivalent, Cell::AAlone | Cell::BAlone) => false,
            (Relation::AImpliesB, Cell::AAlone) => false,
            (Relation::AImpliesB, Cell::Both | Cell::BAlone | Cell::Neither) => true,
            (Relation::BImpliesA, Cell::BAlone) => false,
            (Relation::BImpliesA, Cell::Both | Cell::AAlone | Cell::Neither) => true,
            (Relation::Negation, Cell::AAlone | Cell::BAlone) => true,
            (Relation::Negation, Cell::Both | Cell::Neither) => false,
            (Relation::MutuallyExclusive, Cell::Both) => false,
            (Relation::MutuallyExclusive, Cell::AAlone | Cell::BAlone | Cell::Neither) => true,
            (Relation::CollectivelyExhaustive, Cell::Neither) => false,
            (Relation::CollectivelyExhaustive, Cell::Both | Cell::AAlone | Cell::BAlone) => true,
        }
    }

    /// The relation read with B first: the two implications exchange, and every other relation
    /// is its own.
    pub fn swapped(self) -> Relation {
        match self {
            Relation::AImpliesB => Relation::BImpliesA,
            Relation::BImpliesA => Relation::AImpliesB,
            Relation::Equivalent
            | Relation::Negation
            | Relation::MutuallyExclusive
            | Relation::CollectivelyExhaustive
            | Relation::Independent => self,
        }
    }

    /// The relation whose key this is.
    pub fn of_key(key: &str) -> Option<Relation> {
        Relation::ALL.into_iter().find(|r| r.key() == key)
    }
}

const SUPPORTS: usize = 1 << Cell::ALL.len();

/// The joint outcomes realized over one program's worlds satisfying the condition. An empty
/// support establishes that the condition is impossible in that program. A support in which a
/// predicate is constant stays as it is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Support(usize);

impl Support {
    pub fn of(cells: impl IntoIterator<Item = Cell>) -> Support {
        Support(cells.into_iter().fold(0, |bits, cell| bits | cell.bit()))
    }

    pub fn relation(self) -> Option<Relation> {
        Relation::ALL
            .into_iter()
            .find(|relation| Self::from(*relation) == self)
    }

    pub fn contains(self, cell: Cell) -> bool {
        self.0 & cell.bit() != 0
    }

    pub fn swapped(self) -> Support {
        Support::of(
            Cell::ALL
                .into_iter()
                .filter(|cell| self.contains(*cell))
                .map(Cell::swapped),
        )
    }

    pub fn key(self) -> String {
        match self.relation() {
            Some(relation) => relation.key().to_owned(),
            None => format!("joint_outcomes_{:x}", self.0),
        }
    }

    fn label(self) -> String {
        if self.0 == 0 {
            return "The stated condition is impossible.".to_owned();
        }
        if let Some(relation) = self.relation() {
            return relation.label().to_owned();
        }
        let cells: Vec<&str> = Cell::ALL
            .into_iter()
            .filter(|cell| self.contains(*cell))
            .map(Cell::label)
            .collect();
        format!(
            "Exactly these joint outcomes can occur.\n{}",
            cells.join("\n")
        )
    }
}

impl From<Relation> for Support {
    fn from(relation: Relation) -> Support {
        Self::of(Cell::ALL.into_iter().filter(|cell| relation.allows(*cell)))
    }
}

/// Project the same two predicates in each independently compiled program, retaining the
/// distinct answers. Callers keep the program branches and their weights in the settlement law.
/// An absent input family gives no projection. A singleton answer needs no judgment.
pub fn project(programs: impl IntoIterator<Item = Support>) -> Option<Projection> {
    let mut options: Vec<Support> = programs.into_iter().collect();
    options.sort_unstable();
    options.dedup();
    match options.as_slice() {
        [] => None,
        [support] => Some(Projection::Determined(*support)),
        _ => Some(Projection::Open(Alternatives(options))),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Projection {
    Determined(Support),
    Open(Alternatives),
}

/// The distinct mutually exclusive outcomes of this unresolved dependency.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Alternatives(Vec<Support>);

impl Alternatives {
    pub fn supports(&self) -> &[Support] {
        &self.0
    }

    pub fn swapped(&self) -> Alternatives {
        let mut other: Vec<_> = self.0.iter().map(|support| support.swapped()).collect();
        other.sort_unstable();
        Alternatives(other)
    }

    pub(crate) fn question(&self) -> Value {
        let criteria: serde_json::Map<String, Value> = self
            .0
            .iter()
            .map(|choice| (choice.key(), Value::from(choice.label())))
            .collect();
        json!({
            "type": "choice",
            "instructions": "Which joint possibilities do the cited rules for predicates A and B establish under the stated condition?",
            "criteria": criteria,
        })
    }
}

/// Why an answer is not a reading of the seven.
#[derive(Debug, Clone, PartialEq)]
pub enum AnswerError {
    /// The answer names an option the question does not, or leaves one out.
    Options,
    /// A probability that is not a finite number in [0, 1].
    Probability { key: String },
    /// The probabilities' rounding enclosure excludes one.
    Sum { total: f64 },
}

impl fmt::Display for AnswerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AnswerError::Options => write!(f, "the answer differs from the question's partition"),
            AnswerError::Probability { key } => {
                write!(f, "the probability of {key} is not a number in [0, 1]")
            }
            AnswerError::Sum { total } => write!(f, "the probabilities sum to {total}, not one"),
        }
    }
}

impl std::error::Error for AnswerError {}

/// A distribution over joint support, read from A to B.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Reading {
    p: [f64; SUPPORTS],
}

impl Reading {
    /// The probabilities, by relation.
    pub fn of(&self, relation: Relation) -> f64 {
        self.support(Support::from(relation))
    }

    pub fn support(&self, support: Support) -> f64 {
        self.p[support.0]
    }

    /// Read an archived answer to the full two-contingent-predicate partition.
    pub fn from_answer(
        probabilities: &serde_json::Map<String, Value>,
    ) -> Result<Reading, AnswerError> {
        let supports = Relation::ALL.map(Support::from);
        Self::from_options(&supports, probabilities)
    }

    pub fn from_options(
        supports: &[Support],
        probabilities: &serde_json::Map<String, Value>,
    ) -> Result<Reading, AnswerError> {
        if probabilities.len() != supports.len() {
            return Err(AnswerError::Options);
        }
        let mut p = [0.0f64; SUPPORTS];
        for support in supports {
            let key = support.key();
            let value = probabilities.get(&key).ok_or(AnswerError::Options)?;
            let Some(x) = value.as_f64() else {
                return Err(AnswerError::Probability { key });
            };
            if !x.is_finite() || !(0.0..=1.0).contains(&x) {
                return Err(AnswerError::Probability { key });
            }
            p[support.0] = x;
        }
        Self::checked(p)
    }

    /// A reading of probabilities given by relation, which must each be in [0, 1] and sum to one.
    pub fn from_probabilities(p: [f64; 7]) -> Result<Reading, AnswerError> {
        let mut joint = [0.0f64; SUPPORTS];
        for relation in Relation::ALL {
            let x = p[relation.index()];
            if !x.is_finite() || !(0.0..=1.0).contains(&x) {
                return Err(AnswerError::Probability {
                    key: relation.key().to_owned(),
                });
            }
            joint[Support::from(relation).0] = x;
        }
        Self::checked(joint)
    }

    fn checked(p: [f64; SUPPORTS]) -> Result<Reading, AnswerError> {
        // Each parsed probability and each addition is enclosed by its adjacent representable
        // numbers. The enclosure is derived from the wire precision, with no chosen tolerance.
        let (low, high) = p.iter().fold((0.0f64, 0.0f64), |(low, high), &x| {
            (
                (low + x.next_down().max(0.0)).next_down().max(0.0),
                (high + x.next_up().min(1.0)).next_up(),
            )
        });
        if !(low..=high).contains(&1.0) {
            return Err(AnswerError::Sum {
                total: p.iter().sum(),
            });
        }
        Ok(Reading { p })
    }

    /// The reading of an answer asked with B first, read from A to B: each relation's
    /// probability moves to the relation it is with the statements exchanged.
    pub fn oriented(self) -> Reading {
        let mut p = [0.0f64; SUPPORTS];
        for (support, probability) in self.p.into_iter().enumerate() {
            p[Support(support).swapped().0] = probability;
        }
        Reading { p }
    }

    /// The probability that a cell is empty: the sum over the relations that exclude it.
    pub fn empty(&self, cell: Cell) -> f64 {
        self.p
            .iter()
            .enumerate()
            .filter(|(support, _)| !Support(*support).contains(cell))
            .map(|(_, mass)| *mass)
            .sum()
    }
}

/// The two orders pooled geometrically: each relation's probability the square root of the
/// product of its two, the seven normalized to one. Where no relation has positive probability in
/// both orders, the orders contradict one another and there is no pool.
pub fn pooled(ab: &Reading, ba_oriented: &Reading) -> Option<Reading> {
    let mut g = [0.0f64; SUPPORTS];
    for (pool, (a, b)) in g.iter_mut().zip(ab.p.into_iter().zip(ba_oriented.p)) {
        *pool = a.sqrt() * b.sqrt();
    }
    let total: f64 = g.iter().sum();
    if total > 0.0 {
        for x in g.iter_mut() {
            *x /= total;
        }
        Some(Reading { p: g })
    } else {
        None
    }
}

/// A pair's reading whole: the answer with A first, the answer with B first read from A to B,
/// and their pool where they have one.
#[derive(Debug, Clone, PartialEq)]
pub struct PairReading {
    pub ab: Reading,
    pub ba: Reading,
    pub pool: Option<Reading>,
}

impl PairReading {
    /// The reading of two answers, the second asked with B first.
    pub fn of(ab: Reading, ba_as_asked: Reading) -> PairReading {
        let ba = ba_as_asked.oriented();
        PairReading {
            ab,
            ba,
            pool: pooled(&ab, &ba),
        }
    }

    /// Each order's probability that a cell is empty, the lesser first: the credal bounds the two
    /// orders give a wall in that cell.
    pub fn wall_bounds(&self, cell: Cell) -> (f64, f64) {
        let (x, y) = (self.ab.empty(cell), self.ba.empty(cell));
        if x <= y {
            (x, y)
        } else {
            (y, x)
        }
    }
}

#[cfg(test)]
mod tests {
    //! The seven against the logic they come from, and the reading's arithmetic.

    use std::collections::BTreeSet;

    use super::{pooled, project, Cell, PairReading, Projection, Reading, Relation, Support};

    /// The seven are exactly the sets of joint outcomes in which each statement can be true and
    /// can be false: of the sixteen subsets of the four cells, none other is.
    #[test]
    fn the_seven_are_the_contingent_sets_of_joint_outcomes() {
        let mut contingent = BTreeSet::new();
        for mask in 0u8..16 {
            let set: Vec<Cell> = Cell::ALL
                .into_iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .map(|(_, c)| c)
                .collect();
            let a_true = set.iter().any(|c| matches!(c, Cell::Both | Cell::AAlone));
            let a_false = set
                .iter()
                .any(|c| matches!(c, Cell::BAlone | Cell::Neither));
            let b_true = set.iter().any(|c| matches!(c, Cell::Both | Cell::BAlone));
            let b_false = set
                .iter()
                .any(|c| matches!(c, Cell::AAlone | Cell::Neither));
            if a_true && a_false && b_true && b_false {
                contingent.insert(set);
            }
        }
        let seven: BTreeSet<Vec<Cell>> = Relation::ALL
            .into_iter()
            .map(|r| Cell::ALL.into_iter().filter(|c| r.allows(*c)).collect())
            .collect();
        assert_eq!(contingent.len(), 7);
        assert_eq!(seven, contingent);
    }

    /// Exchanging the statements maps each relation's cells to the swapped relation's cells.
    #[test]
    fn swapping_the_statements_swaps_the_cells() {
        for r in Relation::ALL {
            for c in Cell::ALL {
                assert_eq!(
                    r.allows(c),
                    r.swapped().allows(c.swapped()),
                    "{r:?} at {c:?}"
                );
            }
            assert_eq!(r.swapped().swapped(), r);
        }
    }

    /// The question names the seven, keyed as scenario-ledger keys them, and says nothing else.
    #[test]
    fn the_question_names_the_seven_and_nothing_more() {
        let Some(Projection::Open(open)) = project(Relation::ALL.map(Support::from)) else {
            panic!("the seven relations disagree");
        };
        let q = open.question();
        let criteria = q["criteria"].as_object().expect("criteria");
        assert_eq!(criteria.len(), 7);
        for r in Relation::ALL {
            assert_eq!(criteria[r.key()], r.label());
        }
        assert_eq!(
            q.as_object().expect("an object").len(),
            3,
            "type, instructions and criteria, and no field of how to judge"
        );
    }

    #[test]
    fn the_compiled_programs_determine_whether_a_judgment_is_owed() {
        let support = Support::from(Relation::BImpliesA);
        assert_eq!(
            project([support, support]),
            Some(Projection::Determined(support))
        );
        let condition_impossible = Support::of([]);
        let Some(Projection::Open(open)) = project([support, condition_impossible, support]) else {
            panic!("the condition's applicability differs between programs");
        };
        assert_eq!(open.supports(), &[condition_impossible, support]);
        assert_eq!(open.supports()[1].relation(), Some(Relation::BImpliesA));
        assert_eq!(
            open.swapped().supports()[1].relation(),
            Some(Relation::AImpliesB)
        );
    }

    fn reading(p: [f64; 7]) -> Reading {
        Reading::from_probabilities(p).expect("a reading")
    }

    /// A cell's emptiness is the sum over the relations that exclude it, which is
    /// classify.py's four marginals.
    #[test]
    fn a_cell_is_empty_with_the_probability_of_the_relations_that_exclude_it() {
        let r = reading([0.1, 0.2, 0.05, 0.15, 0.25, 0.05, 0.2]);
        let close = |a: f64, b: f64| (a - b).abs() < 1e-12;
        assert!(close(r.empty(Cell::AAlone), 0.1 + 0.2));
        assert!(close(r.empty(Cell::BAlone), 0.1 + 0.05));
        assert!(close(r.empty(Cell::Both), 0.15 + 0.25));
        assert!(close(r.empty(Cell::Neither), 0.15 + 0.05));
    }

    /// The answer with B first is turned to read from A to B; asked twice and turned twice it is
    /// itself; and the pool of a reading with itself is itself.
    #[test]
    fn orienting_and_pooling() {
        let ba = reading([0.1, 0.6, 0.1, 0.0, 0.0, 0.0, 0.2]);
        let turned = ba.oriented();
        assert_eq!(turned.of(Relation::BImpliesA), 0.6);
        assert_eq!(turned.of(Relation::AImpliesB), 0.1);
        assert_eq!(turned.oriented(), ba);
        let pool = pooled(&turned, &turned).expect("a pool");
        for r in Relation::ALL {
            assert!((pool.of(r) - turned.of(r)).abs() < 1e-12);
        }
    }

    /// Two orders that give no relation positive probability together have no pool, and the two
    /// answers are kept; a pair whose orders agree has the walls the two orders bound.
    #[test]
    fn contradicting_orders_have_no_pool_and_agreeing_orders_bound_each_wall() {
        let ab = reading([1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]);
        let ba = reading([0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0]);
        let pair = PairReading::of(ab, ba);
        assert_eq!(pair.pool, None);

        let ab = reading([0.05, 0.85, 0.0, 0.0, 0.0, 0.0, 0.1]);
        let ba_asked = reading([0.1, 0.0, 0.8, 0.0, 0.0, 0.0, 0.1]);
        let pair = PairReading::of(ab, ba_asked);
        let (low, high) = pair.wall_bounds(Cell::AAlone);
        assert!((low - 0.9).abs() < 1e-12 && (high - 0.9).abs() < 1e-12);
        assert!(pair.pool.expect("a pool").of(Relation::AImpliesB) > 0.8);
    }

    /// An answer whose options are not the seven, or whose numbers are not a distribution, is
    /// refused.
    #[test]
    fn an_answer_that_is_not_a_distribution_over_the_seven_is_refused() {
        let mut answer = serde_json::Map::new();
        for r in Relation::ALL {
            answer.insert(r.key().to_owned(), serde_json::Value::from(1.0 / 7.0));
        }
        assert!(Reading::from_answer(&answer).is_ok());
        answer.insert("equivalent".to_owned(), serde_json::Value::from(0.9));
        assert!(Reading::from_answer(&answer).is_err());
        answer.remove("equivalent");
        assert!(Reading::from_answer(&answer).is_err());
    }
}
