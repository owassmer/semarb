//! Claims about the tree of a frame: what reading a path gives, and what a builder refuses.

use exact::name::Text;
use exact::tree::{Builder, Built, Kind, Misuse, Reading, Segment, Tree};

/// A frame as a test writes it down.
enum J {
    Text(&'static str),
    Number(&'static str),
    Flag(bool),
    Null,
    Refused(&'static str),
    Object(Vec<(&'static str, J)>),
    Array(Vec<J>),
}

fn grow(builder: &mut Builder, value: &J) {
    match value {
        J::Text(text) => builder.text(text.as_bytes()),
        J::Number(digits) => builder.number(digits.as_bytes()),
        J::Flag(value) => builder.flag(*value),
        J::Null => builder.null(),
        J::Refused(reason) => builder.refused(reason.as_bytes()),
        J::Object(members) => {
            builder.open_object();
            for (key, member) in members {
                builder.key(key.as_bytes());
                grow(builder, member);
            }
            builder.close();
        }
        J::Array(items) => {
            builder.open_array();
            for item in items {
                grow(builder, item);
            }
            builder.close();
        }
    }
}

fn tree(value: &J) -> Tree {
    let mut builder = Builder::empty();
    grow(&mut builder, value);
    match builder.finish() {
        Built::Tree { tree } => tree,
        Built::Misbuilt { .. } => panic!("the test's frame did not build"),
    }
}

fn k(name: &str) -> Segment {
    Segment::Key {
        name: Text::from_bytes(name.as_bytes()),
    }
}

fn p(position: usize) -> Segment {
    Segment::Position { position }
}

/// The bytes at a path, where it gives a text or number token.
fn bytes_at<'a>(tree: &'a Tree, path: &[Segment]) -> &'a [u8] {
    match tree.read(tree.root(), path) {
        Reading::Node { index } => tree.bytes(index).expect("the node is a text or a number"),
        Reading::Absent | Reading::Refused | Reading::Misplaced => panic!("the path gave no node"),
    }
}

/// A book snapshot as Kalshi sends one, with no levels on the other side.
fn snapshot() -> J {
    J::Object(vec![
        ("type", J::Text("orderbook_snapshot")),
        ("sid", J::Number("7")),
        ("seq", J::Number("1")),
        (
            "msg",
            J::Object(vec![
                ("market_ticker", J::Text("KXBTC15M-26DEC071215-15")),
                (
                    "yes_dollars_fp",
                    J::Array(vec![
                        J::Array(vec![J::Text("0.5300"), J::Text("12.00")]),
                        J::Array(vec![J::Text("0.5200"), J::Text("3.50")]),
                    ]),
                ),
                ("clock", J::Number("123")),
            ]),
        ),
    ])
}

#[test]
fn a_path_gives_the_node_it_names() {
    let tree = tree(&snapshot());
    assert_eq!(bytes_at(&tree, &[k("type")]), b"orderbook_snapshot");
    assert_eq!(bytes_at(&tree, &[k("msg"), k("yes_dollars_fp"), p(0), p(0)]), b"0.5300");
    assert_eq!(bytes_at(&tree, &[k("msg"), k("yes_dollars_fp"), p(1), p(1)]), b"3.50");
    assert!(tree.read(tree.root(), &[]) == Reading::Node { index: tree.root() });
}

/// What was written is what is kept: `12.00` is not `12`, and a key's number is its digits.
#[test]
fn a_number_is_kept_as_written() {
    let tree = tree(&snapshot());
    assert_eq!(bytes_at(&tree, &[k("msg"), k("yes_dollars_fp"), p(0), p(1)]), b"12.00");
    assert_eq!(bytes_at(&tree, &[k("sid")]), b"7");
    let Reading::Node { index } = tree.read(tree.root(), &[k("sid")]) else {
        panic!("sid is there");
    };
    assert!(tree.kind(index) == Some(Kind::Number));
    let Reading::Node { index } = tree.read(tree.root(), &[k("type")]) else {
        panic!("type is there");
    };
    assert!(tree.kind(index) == Some(Kind::Text));
}

#[test]
fn what_is_not_there_is_absent() {
    let tree = tree(&snapshot());
    assert!(tree.read(tree.root(), &[k("msg"), k("no_dollars_fp")]) == Reading::Absent);
    assert!(tree.read(tree.root(), &[k("msg"), k("yes_dollars_fp"), p(2)]) == Reading::Absent);
    assert!(tree.read(tree.root(), &[k("msg"), k("no_dollars_fp"), p(0)]) == Reading::Absent);
    assert!(tree.read(tree.root(), &[k("")]) == Reading::Absent);
    assert!(tree.read(999, &[]) == Reading::Absent);
}

/// A key is not a prefix of a key, nor a key in another case.
#[test]
fn a_key_is_its_bytes_whole() {
    let tree = tree(&snapshot());
    assert!(tree.read(tree.root(), &[k("typ")]) == Reading::Absent);
    assert!(tree.read(tree.root(), &[k("types")]) == Reading::Absent);
    assert!(tree.read(tree.root(), &[k("Type")]) == Reading::Absent);
}

#[test]
fn a_segment_of_the_wrong_kind_is_misplaced() {
    let tree = tree(&snapshot());
    assert!(tree.read(tree.root(), &[k("msg"), k("market_ticker"), k("x")]) == Reading::Misplaced);
    assert!(tree.read(tree.root(), &[k("sid"), p(0)]) == Reading::Misplaced);
    assert!(tree.read(tree.root(), &[k("msg"), p(0)]) == Reading::Misplaced);
    assert!(tree.read(tree.root(), &[k("msg"), k("yes_dollars_fp"), k("a")]) == Reading::Misplaced);
    assert!(tree.read(tree.root(), &[p(0)]) == Reading::Misplaced);
}

#[test]
fn a_refused_part_is_refused_and_the_rest_stands() {
    let tree = tree(&J::Object(vec![
        ("a", J::Refused("not UTF-8")),
        ("b", J::Object(vec![("c", J::Number("1"))])),
    ]));
    assert!(tree.read(tree.root(), &[k("a")]) == Reading::Refused);
    assert!(tree.read(tree.root(), &[k("a"), k("x")]) == Reading::Refused);
    assert!(tree.read(tree.root(), &[k("a"), p(0)]) == Reading::Refused);
    assert_eq!(bytes_at(&tree, &[k("b"), k("c")]), b"1");
    let refused = tree.child(tree.root(), 0).expect("the object has a first child");
    assert!(tree.kind(refused) == Some(Kind::Refused));
    assert_eq!(tree.reason(refused), Some(b"not UTF-8".as_slice()));
    assert!(tree.bytes(refused).is_none());
}

/// A projection that gives one key twice cannot choose which value is read.
#[test]
fn a_key_held_twice_is_refused() {
    let tree = tree(&J::Object(vec![
        ("k", J::Number("1")),
        ("other", J::Number("3")),
        ("k", J::Number("2")),
    ]));
    assert!(tree.read(tree.root(), &[k("k")]) == Reading::Refused);
    assert_eq!(bytes_at(&tree, &[k("other")]), b"3");
}

#[test]
fn null_and_flags_are_tokens_and_empty_containers_have_no_children() {
    let tree = tree(&J::Object(vec![
        ("nothing", J::Null),
        ("yes", J::Flag(true)),
        ("no", J::Flag(false)),
        ("object", J::Object(vec![])),
        ("array", J::Array(vec![])),
    ]));
    let at = |name: &str| match tree.read(tree.root(), &[k(name)]) {
        Reading::Node { index } => index,
        Reading::Absent | Reading::Refused | Reading::Misplaced => panic!("{name} is there"),
    };
    assert!(tree.kind(at("nothing")) == Some(Kind::Null));
    assert!(tree.kind(at("yes")) == Some(Kind::Flag { value: true }));
    assert!(tree.kind(at("no")) == Some(Kind::Flag { value: false }));
    assert_eq!(tree.count(at("object")), Some(0));
    assert_eq!(tree.count(at("array")), Some(0));
    assert_eq!(tree.count(at("yes")), None);
    assert!(tree.read(tree.root(), &[k("object"), k("x")]) == Reading::Absent);
    assert!(tree.read(tree.root(), &[k("array"), p(0)]) == Reading::Absent);
    assert!(tree.read(tree.root(), &[k("nothing"), k("x")]) == Reading::Misplaced);
}

/// Two events in one frame, each with its own updates: nothing assumes there is one.
#[test]
fn nested_arrays_are_read_by_position_at_each_depth() {
    let update = |side: &'static str, price: &'static str| {
        J::Object(vec![
            ("side", J::Text(side)),
            ("price_level", J::Text(price)),
            ("new_quantity", J::Text("0")),
        ])
    };
    let event = |product: &'static str, updates: Vec<J>| {
        J::Object(vec![
            ("type", J::Text("update")),
            ("product_id", J::Text(product)),
            ("updates", J::Array(updates)),
        ])
    };
    let tree = tree(&J::Object(vec![
        ("channel", J::Text("l2_data")),
        (
            "events",
            J::Array(vec![
                event("BTC-USD", vec![update("bid", "1"), update("offer", "2")]),
                event("ETH-USD", vec![update("bid", "3")]),
            ]),
        ),
    ]));
    assert_eq!(bytes_at(&tree, &[k("events"), p(0), k("updates"), p(1), k("side")]), b"offer");
    assert_eq!(bytes_at(&tree, &[k("events"), p(1), k("product_id")]), b"ETH-USD");
    assert_eq!(bytes_at(&tree, &[k("events"), p(1), k("updates"), p(0), k("price_level")]), b"3");
    assert!(tree.read(tree.root(), &[k("events"), p(1), k("updates"), p(1)]) == Reading::Absent);
    assert!(tree.read(tree.root(), &[k("events"), p(2)]) == Reading::Absent);

    // A path can be read from a node inside the tree, as a group's element is.
    let Reading::Node { index: second } = tree.read(tree.root(), &[k("events"), p(1)]) else {
        panic!("the second event is there");
    };
    assert!(matches!(tree.read(second, &[k("updates"), p(0), k("side")]), Reading::Node { .. }));
}

#[test]
fn an_object_s_keys_are_in_the_order_written() {
    let tree = tree(&J::Object(vec![
        ("z", J::Number("1")),
        ("a", J::Number("2")),
        ("m", J::Number("3")),
    ]));
    let keys: Vec<&[u8]> = (0..3)
        .map(|position| {
            let child = tree.child(tree.root(), position).expect("three children");
            tree.key(child).expect("an object's child has a key")
        })
        .collect();
    assert_eq!(keys, vec![b"z".as_slice(), b"a".as_slice(), b"m".as_slice()]);
    assert_eq!(tree.child(tree.root(), 3), None);
    assert_eq!(tree.key(tree.root()), None);
}

#[test]
fn a_token_alone_is_a_tree() {
    let tree = tree(&J::Number("5"));
    assert_eq!(bytes_at(&tree, &[]), b"5");
    assert!(tree.read(tree.root(), &[k("a")]) == Reading::Misplaced);
}

fn misbuilt(build: impl FnOnce(&mut Builder)) -> Misuse {
    let mut builder = Builder::empty();
    build(&mut builder);
    match builder.finish() {
        Built::Misbuilt { misuse } => misuse,
        Built::Tree { .. } => panic!("a misused builder gave a tree"),
    }
}

#[test]
fn a_builder_holds_the_shape_of_a_tree() {
    assert!(misbuilt(|_| {}) == Misuse::Unfinished);
    assert!(misbuilt(|b| b.open_object()) == Misuse::Unfinished);
    assert!(
        misbuilt(|b| {
            b.number(b"1");
            b.number(b"2");
        }) == Misuse::SecondRoot
    );
    assert!(
        misbuilt(|b| {
            b.open_object();
            b.number(b"1");
            b.close();
        }) == Misuse::ValueWithoutKey
    );
    assert!(
        misbuilt(|b| {
            b.open_array();
            b.key(b"k");
            b.number(b"1");
            b.close();
        }) == Misuse::KeyOutOfPlace
    );
    assert!(
        misbuilt(|b| {
            b.open_object();
            b.key(b"k");
            b.key(b"k");
            b.number(b"1");
            b.close();
        }) == Misuse::KeyOutOfPlace
    );
    assert!(misbuilt(|b| b.key(b"k")) == Misuse::KeyOutOfPlace);
    assert!(
        misbuilt(|b| {
            b.open_object();
            b.key(b"k");
            b.close();
        }) == Misuse::CloseOutOfPlace
    );
    assert!(misbuilt(|b| b.close()) == Misuse::CloseOutOfPlace);
    assert!(
        misbuilt(|b| {
            b.open_array();
            b.close();
            b.close();
        }) == Misuse::CloseOutOfPlace
    );
}

/// The first misuse is the one kept, whatever follows it.
#[test]
fn the_first_misuse_is_kept() {
    assert!(
        misbuilt(|b| {
            b.close();
            b.number(b"1");
            b.number(b"2");
            b.key(b"k");
        }) == Misuse::CloseOutOfPlace
    );
}
