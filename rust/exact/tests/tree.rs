//! Claims about the tree of a frame: what reading a path gives.

use exact::text::Text;
use exact::tree::{Member, Node, Reading, Segment};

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

fn array(items: Vec<Node>) -> Node {
    Node::Array { items }
}

fn k(name: &str) -> Segment {
    Segment::Key { name: held(name) }
}

fn p(position: usize) -> Segment {
    Segment::Position { position }
}

/// The bytes at a path, where it gives a text or number token.
fn bytes_at<'a>(tree: &'a Node, path: &[Segment]) -> &'a [u8] {
    match tree.read(path) {
        Reading::Node {
            node: Node::Text { bytes } | Node::Number { bytes },
        } => bytes.bytes(),
        Reading::Node { .. } => panic!("the node is not a text or a number"),
        Reading::Absent | Reading::Refused | Reading::Misplaced => panic!("the path gave no node"),
    }
}

fn is_absent(reading: Reading<'_>) -> bool {
    matches!(reading, Reading::Absent)
}

fn is_refused(reading: Reading<'_>) -> bool {
    matches!(reading, Reading::Refused)
}

fn is_misplaced(reading: Reading<'_>) -> bool {
    matches!(reading, Reading::Misplaced)
}

/// A book snapshot as Kalshi sends one, with no levels on the other side.
fn snapshot() -> Node {
    object(vec![
        ("type", text("orderbook_snapshot")),
        ("sid", number("7")),
        ("seq", number("1")),
        (
            "msg",
            object(vec![
                ("market_ticker", text("KXBTC15M-26DEC071215-15")),
                (
                    "yes_dollars_fp",
                    array(vec![
                        array(vec![text("0.5300"), text("12.00")]),
                        array(vec![text("0.5200"), text("3.50")]),
                    ]),
                ),
                ("clock", number("123")),
            ]),
        ),
    ])
}

#[test]
fn a_path_gives_the_node_it_names() {
    let tree = snapshot();
    assert_eq!(bytes_at(&tree, &[k("type")]), b"orderbook_snapshot");
    assert_eq!(
        bytes_at(&tree, &[k("msg"), k("yes_dollars_fp"), p(0), p(0)]),
        b"0.5300"
    );
    assert_eq!(
        bytes_at(&tree, &[k("msg"), k("yes_dollars_fp"), p(1), p(1)]),
        b"3.50"
    );
    let Reading::Node { node } = tree.read(&[]) else {
        panic!("the empty path gives the node itself");
    };
    assert!(core::ptr::eq(node, &tree));
}

/// What was written is what is kept: `12.00` is not `12`, and a number token is not a text one.
#[test]
fn a_number_is_kept_as_written() {
    let tree = snapshot();
    assert_eq!(
        bytes_at(&tree, &[k("msg"), k("yes_dollars_fp"), p(0), p(1)]),
        b"12.00"
    );
    assert!(
        matches!(tree.read(&[k("sid")]), Reading::Node { node: Node::Number { bytes } } if bytes.is(b"7"))
    );
    assert!(matches!(
        tree.read(&[k("type")]),
        Reading::Node {
            node: Node::Text { .. }
        }
    ));
}

#[test]
fn what_is_not_there_is_absent() {
    let tree = snapshot();
    assert!(is_absent(tree.read(&[k("msg"), k("no_dollars_fp")])));
    assert!(is_absent(tree.read(&[k("msg"), k("yes_dollars_fp"), p(2)])));
    assert!(is_absent(tree.read(&[k("msg"), k("no_dollars_fp"), p(0)])));
    assert!(is_absent(tree.read(&[k("")])));
}

/// A key is not a prefix of a key, nor a key in another case.
#[test]
fn a_key_is_its_bytes_whole() {
    let tree = snapshot();
    assert!(is_absent(tree.read(&[k("typ")])));
    assert!(is_absent(tree.read(&[k("types")])));
    assert!(is_absent(tree.read(&[k("Type")])));
}

#[test]
fn a_segment_of_the_wrong_kind_is_misplaced() {
    let tree = snapshot();
    assert!(is_misplaced(tree.read(&[
        k("msg"),
        k("market_ticker"),
        k("x")
    ])));
    assert!(is_misplaced(tree.read(&[k("sid"), p(0)])));
    assert!(is_misplaced(tree.read(&[k("msg"), p(0)])));
    assert!(is_misplaced(tree.read(&[
        k("msg"),
        k("yes_dollars_fp"),
        k("a")
    ])));
    assert!(is_misplaced(tree.read(&[p(0)])));
}

#[test]
fn a_refused_part_is_refused_and_the_rest_stands() {
    let tree = object(vec![
        ("a", refused("not UTF-8")),
        ("b", object(vec![("c", number("1"))])),
    ]);
    assert!(is_refused(tree.read(&[k("a")])));
    assert!(is_refused(tree.read(&[k("a"), k("x")])));
    assert!(is_refused(tree.read(&[k("a"), p(0)])));
    assert_eq!(bytes_at(&tree, &[k("b"), k("c")]), b"1");
    assert!(is_refused(refused("the whole frame").read(&[])));
}

/// A frame that holds one key twice does not have one value under it.
#[test]
fn a_key_held_twice_is_refused() {
    let tree = object(vec![
        ("k", number("1")),
        ("other", number("3")),
        ("k", number("2")),
    ]);
    assert!(is_refused(tree.read(&[k("k")])));
    assert_eq!(bytes_at(&tree, &[k("other")]), b"3");
    let thrice = object(vec![
        ("k", number("1")),
        ("k", number("2")),
        ("k", number("3")),
    ]);
    assert!(is_refused(thrice.read(&[k("k")])));
}

#[test]
fn null_and_flags_are_tokens_and_empty_containers_have_no_children() {
    let tree = object(vec![
        ("nothing", Node::Null),
        ("yes", Node::Flag { value: true }),
        ("no", Node::Flag { value: false }),
        ("object", object(vec![])),
        ("array", array(vec![])),
    ]);
    assert!(matches!(
        tree.read(&[k("nothing")]),
        Reading::Node { node: Node::Null }
    ));
    assert!(matches!(
        tree.read(&[k("yes")]),
        Reading::Node {
            node: Node::Flag { value: true }
        }
    ));
    assert!(matches!(
        tree.read(&[k("no")]),
        Reading::Node {
            node: Node::Flag { value: false }
        }
    ));
    assert!(is_absent(tree.read(&[k("object"), k("x")])));
    assert!(is_absent(tree.read(&[k("array"), p(0)])));
    assert!(is_misplaced(tree.read(&[k("nothing"), k("x")])));
}

/// Two events in one frame, each with its own updates: nothing assumes there is one.
#[test]
fn nested_arrays_are_read_by_position_at_each_depth() {
    let update = |side: &str, price: &str| {
        object(vec![
            ("side", text(side)),
            ("price_level", text(price)),
            ("new_quantity", text("0")),
        ])
    };
    let event = |product: &str, updates: Vec<Node>| {
        object(vec![
            ("type", text("update")),
            ("product_id", text(product)),
            ("updates", array(updates)),
        ])
    };
    let tree = object(vec![
        ("channel", text("l2_data")),
        (
            "events",
            array(vec![
                event("BTC-USD", vec![update("bid", "1"), update("offer", "2")]),
                event("ETH-USD", vec![update("bid", "3")]),
            ]),
        ),
    ]);
    assert_eq!(
        bytes_at(&tree, &[k("events"), p(0), k("updates"), p(1), k("side")]),
        b"offer"
    );
    assert_eq!(
        bytes_at(&tree, &[k("events"), p(1), k("product_id")]),
        b"ETH-USD"
    );
    assert_eq!(
        bytes_at(
            &tree,
            &[k("events"), p(1), k("updates"), p(0), k("price_level")]
        ),
        b"3"
    );
    assert!(is_absent(tree.read(&[
        k("events"),
        p(1),
        k("updates"),
        p(1)
    ])));
    assert!(is_absent(tree.read(&[k("events"), p(2)])));

    // A path is read from a node inside the tree, as a group's element is.
    let Reading::Node { node: second } = tree.read(&[k("events"), p(1)]) else {
        panic!("the second event is there");
    };
    assert_eq!(bytes_at(second, &[k("updates"), p(0), k("side")]), b"bid");
}

#[test]
fn a_token_alone_is_a_tree() {
    let tree = number("5");
    assert_eq!(bytes_at(&tree, &[]), b"5");
    assert!(is_misplaced(tree.read(&[k("a")])));
}
