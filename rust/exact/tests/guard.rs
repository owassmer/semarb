//! Claims about guards: a guard has three values, and what could not be read is not read as
//! false.

use exact::decimal::Exponents;
use exact::guard::{Guard, Verdict};
use exact::num::{PosMag, Sign, Q};
use exact::text::Text;
use exact::tree::{Member, Node, Segment};

fn held(text: &str) -> Text {
    Text::from_bytes(text.as_bytes())
}

fn text(value: &str) -> Node {
    Node::Text { bytes: held(value) }
}

fn number(digits: &str) -> Node {
    Node::Number {
        bytes: held(digits),
    }
}

fn refused(reason: &str) -> Node {
    Node::Refused {
        reason: held(reason),
    }
}

fn object(members: Vec<(&str, Node)>) -> Node {
    Node::Object {
        members: members
            .into_iter()
            .map(|(key, value)| Member {
                key: held(key),
                value,
            })
            .collect(),
    }
}

fn path(keys: &[&str]) -> Vec<Segment> {
    keys.iter()
        .map(|key| Segment::Key { name: held(key) })
        .collect()
}

fn type_is(kind: &str) -> Guard {
    Guard::Text {
        path: path(&["type"]),
        bytes: held(kind),
    }
}

fn number_is(key: &str, value: u64, exponents: Exponents) -> Guard {
    Guard::Number {
        path: path(&[key]),
        value: Q::from_u64(value),
        exponents,
    }
}

fn and(left: Guard, right: Guard) -> Guard {
    Guard::And {
        left: Box::new(left),
        right: Box::new(right),
    }
}

fn or(left: Guard, right: Guard) -> Guard {
    Guard::Or {
        left: Box::new(left),
        right: Box::new(right),
    }
}

/// A settlement as a venue sends one.
fn settled() -> Node {
    object(vec![
        ("type", text("settled")),
        ("sid", number("7")),
        (
            "msg",
            object(vec![
                ("result", text("yes")),
                ("final", Node::Flag { value: true }),
                ("note", Node::Null),
            ]),
        ),
    ])
}

#[test]
fn an_equality_is_of_a_token_of_its_kind() {
    let frame = settled();
    assert!(type_is("settled").at(&frame) == Verdict::True);
    assert!(type_is("trade").at(&frame) == Verdict::False);
    assert!(type_is("settle").at(&frame) == Verdict::False);
    assert!(type_is("Settled").at(&frame) == Verdict::False);
    // A number is not a text of the same digits, nor a text a number.
    let sid_as_text = Guard::Text {
        path: path(&["sid"]),
        bytes: held("7"),
    };
    assert!(sid_as_text.at(&frame) == Verdict::False);
    assert!(number_is("type", 7, Exponents::None).at(&frame) == Verdict::False);
    let flag = |value: bool| Guard::Flag {
        path: path(&["msg", "final"]),
        value,
    };
    assert!(flag(true).at(&frame) == Verdict::True);
    assert!(flag(false).at(&frame) == Verdict::False);
    let null = |key: &str| Guard::Null {
        path: path(&["msg", key]),
    };
    assert!(null("note").at(&frame) == Verdict::True);
    assert!(null("result").at(&frame) == Verdict::False);
    assert!(Guard::Always.at(&frame) == Verdict::True);
}

/// A number is equal by its value, however it was written.
#[test]
fn a_number_is_equal_by_its_value() {
    let written = |digits: &str| object(vec![("sid", number(digits))]);
    let plain = Exponents::None;
    let with_exponents = Exponents::UpTo { greatest: 3 };
    assert!(number_is("sid", 7, plain).at(&written("7")) == Verdict::True);
    assert!(number_is("sid", 7, plain).at(&written("7.0")) == Verdict::True);
    assert!(number_is("sid", 7, plain).at(&written("007")) == Verdict::True);
    assert!(number_is("sid", 7, plain).at(&written("8")) == Verdict::False);
    assert!(number_is("sid", 7000, with_exponents).at(&written("7e3")) == Verdict::True);
    let half = Guard::Number {
        path: path(&["sid"]),
        value: Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(2).expect("two is not zero")),
        exponents: plain,
    };
    assert!(half.at(&written("0.50")) == Verdict::True);
}

#[test]
fn present_and_absent_are_of_the_path() {
    let frame = settled();
    let present = |keys: &[&str]| Guard::Present { path: path(keys) };
    let absent = |keys: &[&str]| Guard::Absent { path: path(keys) };
    assert!(present(&["msg", "result"]).at(&frame) == Verdict::True);
    assert!(absent(&["msg", "result"]).at(&frame) == Verdict::False);
    assert!(present(&["msg", "preliminary"]).at(&frame) == Verdict::False);
    assert!(absent(&["msg", "preliminary"]).at(&frame) == Verdict::True);
    // Null is a token, and so is there.
    assert!(present(&["msg", "note"]).at(&frame) == Verdict::True);
    // An equality on a path that gives nothing is false: nothing is not equal to a token.
    assert!(
        Guard::Text {
            path: path(&["msg", "preliminary"]),
            bytes: held("yes"),
        }
        .at(&frame)
            == Verdict::False
    );
}

/// The wrong system reads what it could not read as false, and so passes over the frame. Here a
/// part the codec refused, a segment of the wrong kind, and a number that is no numeral each
/// leave the guard undecided.
#[test]
fn what_could_not_be_read_is_undecided() {
    let refused_type = object(vec![("type", refused("not UTF-8")), ("sid", number("7"))]);
    assert!(type_is("settled").at(&refused_type) == Verdict::Undecided);
    assert!(
        Guard::Present {
            path: path(&["type"])
        }
        .at(&refused_type)
            == Verdict::Undecided
    );
    assert!(
        Guard::Absent {
            path: path(&["type"])
        }
        .at(&refused_type)
            == Verdict::Undecided
    );

    // A key asked of a token: the path is of the wrong kind for what is there.
    let frame = settled();
    let misplaced = Guard::Text {
        path: path(&["type", "kind"]),
        bytes: held("settled"),
    };
    assert!(misplaced.at(&frame) == Verdict::Undecided);

    // A key the frame holds twice has no one value.
    let twice = object(vec![("type", text("settled")), ("type", text("trade"))]);
    assert!(type_is("settled").at(&twice) == Verdict::Undecided);

    // A number token that is no numeral, or none its source is stated to write.
    let no_numeral = object(vec![("sid", number("7x"))]);
    assert!(number_is("sid", 7, Exponents::None).at(&no_numeral) == Verdict::Undecided);
    let exponent = object(vec![("sid", number("7e0"))]);
    assert!(number_is("sid", 7, Exponents::None).at(&exponent) == Verdict::Undecided);
    assert!(number_is("sid", 7, Exponents::UpTo { greatest: 0 }).at(&exponent) == Verdict::True);
}

/// Kleene's tables, whole, by another route: with false below undecided below true, `and` is
/// the lesser of two and `or` the greater.
#[test]
fn and_and_or_are_kleene_s() {
    let all = [Verdict::False, Verdict::Undecided, Verdict::True];
    for (left_rank, left) in all.into_iter().enumerate() {
        for (right_rank, right) in all.into_iter().enumerate() {
            assert!(left.and(right) == all[left_rank.min(right_rank)]);
            assert!(left.or(right) == all[left_rank.max(right_rank)]);
        }
    }
}

/// A side that decides the whole decides it whatever the other side is, and in either order.
#[test]
fn a_deciding_side_decides() {
    let frame = object(vec![("type", refused("not UTF-8")), ("sid", number("7"))]);
    let undecided = || type_is("settled");
    let yes = || number_is("sid", 7, Exponents::None);
    let no = || number_is("sid", 8, Exponents::None);
    assert!(and(undecided(), no()).at(&frame) == Verdict::False);
    assert!(and(no(), undecided()).at(&frame) == Verdict::False);
    assert!(or(undecided(), yes()).at(&frame) == Verdict::True);
    assert!(or(yes(), undecided()).at(&frame) == Verdict::True);
    assert!(and(undecided(), yes()).at(&frame) == Verdict::Undecided);
    assert!(or(undecided(), no()).at(&frame) == Verdict::Undecided);
    assert!(and(yes(), or(no(), undecided())).at(&frame) == Verdict::Undecided);
}
