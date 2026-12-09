//! How two statements relate: the one question the relation graph is made of
//! (`docs/SYSTEM_ONE.md`, section 3, step 3, and section 4).
//!
//! Two statements A and B, each of which can be true and can be false, have four joint outcomes:
//! both true, A alone, B alone, neither. Which of them are possible is the relation. Of the sixteen
//! sets of joint outcomes, the empty set is no world, and eight make a statement constant (A never
//! false, say), so seven remain, and they exclude one another and cover every case: MacCartney and
//! Manning's inventory. The question names those seven and nothing of how to judge them, in the
//! wording scenario-ledger built and measured (`harness/derive/classify.py`, `SEVEN`; its
//! coordinator's `plain2` run of 514 requests, where four separate yes-or-no questions over the
//! cells fitted no distribution over the seven in 395 of them and the one choice always did).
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
            Relation::Independent => "logically_independent",
        }
    }

    /// The option as the question names it: the relation, with the clause that keeps it apart
    /// from the others where one is needed, and nothing of how to judge it.
    pub fn label(self) -> &'static str {
        match self {
            Relation::Equivalent => "Equivalent",
            Relation::AImpliesB => "A implies B, and not the reverse",
            Relation::BImpliesA => "B implies A, and not the reverse",
            Relation::Negation => "Each is the negation of the other",
            Relation::MutuallyExclusive => "Mutually exclusive, and both can be false",
            Relation::CollectivelyExhaustive => "Collectively exhaustive, and both can be true",
            Relation::Independent => "Logically independent",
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

/// The question's name in a request.
pub const NAME: &str = "seven";

/// The question, as the decision model's API takes it: a choice among the seven, named and
/// nothing more.
pub fn question() -> Value {
    let mut criteria = serde_json::Map::new();
    for relation in Relation::ALL {
        criteria.insert(relation.key().to_owned(), Value::from(relation.label()));
    }
    json!({
        "type": "choice",
        "instructions": "What is the logical relationship between Statement A and Statement B?",
        "criteria": Value::Object(criteria),
    })
}

/// Why an answer is not a reading of the seven.
#[derive(Debug, Clone, PartialEq)]
pub enum AnswerError {
    /// The answer names an option the question does not, or leaves one out.
    Options,
    /// A probability that is not a finite number in [0, 1].
    Probability { key: String },
    /// The probabilities do not sum to one within the answer's own rounding.
    Sum { total: f64 },
}

impl fmt::Display for AnswerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AnswerError::Options => write!(f, "the answer's options are not the seven"),
            AnswerError::Probability { key } => {
                write!(f, "the probability of {key} is not a number in [0, 1]")
            }
            AnswerError::Sum { total } => write!(f, "the probabilities sum to {total}, not one"),
        }
    }
}

impl std::error::Error for AnswerError {}

/// How far the seven probabilities may sum from one: the API writes each as a JSON number of a
/// float32 softmax, rounded.
const SUM_TOLERANCE: f64 = 1e-4;

/// A distribution over the seven, read from A to B.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Reading {
    p: [f64; 7],
}

impl Reading {
    /// The probabilities, by relation.
    pub fn of(&self, relation: Relation) -> f64 {
        self.p[relation.index()]
    }

    /// A reading from the answer's probabilities, keyed as the question keys them, with A first.
    pub fn from_answer(
        probabilities: &serde_json::Map<String, Value>,
    ) -> Result<Reading, AnswerError> {
        if probabilities.len() != 7 {
            return Err(AnswerError::Options);
        }
        let mut p = [0.0f64; 7];
        for (key, value) in probabilities {
            let Some(relation) = Relation::of_key(key) else {
                return Err(AnswerError::Options);
            };
            let Some(x) = value.as_f64() else {
                return Err(AnswerError::Probability { key: key.clone() });
            };
            if !x.is_finite() || !(0.0..=1.0).contains(&x) {
                return Err(AnswerError::Probability { key: key.clone() });
            }
            p[relation.index()] = x;
        }
        let total: f64 = p.iter().sum();
        if (total - 1.0).abs() > SUM_TOLERANCE {
            return Err(AnswerError::Sum { total });
        }
        Ok(Reading { p })
    }

    /// A reading of probabilities given by relation, which must each be in [0, 1] and sum to one.
    pub fn from_probabilities(p: [f64; 7]) -> Result<Reading, AnswerError> {
        for relation in Relation::ALL {
            let x = p[relation.index()];
            if !x.is_finite() || !(0.0..=1.0).contains(&x) {
                return Err(AnswerError::Probability {
                    key: relation.key().to_owned(),
                });
            }
        }
        let total: f64 = p.iter().sum();
        if (total - 1.0).abs() > SUM_TOLERANCE {
            return Err(AnswerError::Sum { total });
        }
        Ok(Reading { p })
    }

    /// The reading of an answer asked with B first, read from A to B: each relation's
    /// probability moves to the relation it is with the statements exchanged.
    pub fn oriented(self) -> Reading {
        let mut p = [0.0f64; 7];
        for relation in Relation::ALL {
            p[relation.swapped().index()] = self.p[relation.index()];
        }
        Reading { p }
    }

    /// The probability that a cell is empty: the sum over the relations that exclude it.
    pub fn empty(&self, cell: Cell) -> f64 {
        Relation::ALL
            .into_iter()
            .filter(|r| !r.allows(cell))
            .map(|r| self.p[r.index()])
            .sum()
    }
}

/// The two orders pooled geometrically: each relation's probability the square root of the
/// product of its two, the seven normalized to one. Where no relation has positive probability in
/// both orders, the orders contradict one another and there is no pool.
pub fn pooled(ab: &Reading, ba_oriented: &Reading) -> Option<Reading> {
    let mut g = [0.0f64; 7];
    for relation in Relation::ALL {
        g[relation.index()] = (ab.of(relation) * ba_oriented.of(relation)).sqrt();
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

    use super::{pooled, question, Cell, PairReading, Reading, Relation};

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
        let q = question();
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
