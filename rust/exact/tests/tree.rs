//! Claims about the tree of a frame: where a path leads, and how often an object holds a key.

use exact::text::Text;
use exact::tree::{held_under, Held, Member, Node, Segment};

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

/// The bytes at a path, where it leads to a text or number token.
fn bytes_at<'a>(tree: &'a Node, path: &[Segment]) -> &'a [u8] {
    match tree.follow(path) {
        Some(Node::Text { bytes } | Node::Number { bytes }) => bytes.bytes(),
        Some(_) => panic!("the node is not a text or a number"),
        None => panic!("the path led nowhere"),
    }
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
fn a_path_leads_to_the_node_it_names() {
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
    let itself = tree
        .follow(&[])
        .expect("the empty path leads to the node itself");
    assert!(core::ptr::eq(itself, &tree));
}

/// What was written is what is kept: `12.00` is not `12`, and a number token is not a text one.
#[test]
fn a_number_is_kept_as_written() {
    let tree = snapshot();
    assert_eq!(
        bytes_at(&tree, &[k("msg"), k("yes_dollars_fp"), p(0), p(1)]),
        b"12.00"
    );
    assert!(matches!(tree.follow(&[k("sid")]), Some(Node::Number { bytes }) if bytes.is(b"7")));
    assert!(matches!(tree.follow(&[k("type")]), Some(Node::Text { .. })));
}

/// A path leads to a node or it does not: a key that is not held, a position past the end, and a
/// segment of the wrong kind for the node it meets all lead nowhere.
#[test]
fn a_path_that_cannot_be_followed_leads_nowhere() {
    let tree = snapshot();
    assert!(tree.follow(&[k("msg"), k("no_dollars_fp")]).is_none());
    assert!(tree
        .follow(&[k("msg"), k("yes_dollars_fp"), p(2)])
        .is_none());
    assert!(tree.follow(&[k("")]).is_none());
    assert!(tree
        .follow(&[k("msg"), k("market_ticker"), k("x")])
        .is_none());
    assert!(tree.follow(&[k("sid"), p(0)]).is_none());
    assert!(tree.follow(&[k("msg"), p(0)]).is_none());
    assert!(tree
        .follow(&[k("msg"), k("yes_dollars_fp"), k("a")])
        .is_none());
    assert!(tree.follow(&[p(0)]).is_none());
}

/// A key is not a prefix of a key, nor a key in another case.
#[test]
fn a_key_is_its_bytes_whole() {
    let tree = snapshot();
    assert!(tree.follow(&[k("typ")]).is_none());
    assert!(tree.follow(&[k("types")]).is_none());
    assert!(tree.follow(&[k("Type")]).is_none());
}

/// A frame may hold a key twice, and the tree keeps what was written. How often is said as it
/// is, and a path does not lead through such a key to either value.
#[test]
fn how_often_an_object_holds_a_key() {
    let tree = object(vec![
        ("k", number("1")),
        ("other", number("3")),
        ("k", number("2")),
    ]);
    let Node::Object { members } = &tree else {
        panic!("the tree is an object");
    };
    assert!(matches!(held_under(members, b"k"), Held::Twice));
    assert!(
        matches!(held_under(members, b"other"), Held::Once { value: Node::Number { bytes } } if bytes.is(b"3"))
    );
    assert!(matches!(held_under(members, b"missing"), Held::Never));
    assert!(tree.follow(&[k("k")]).is_none());
    assert_eq!(bytes_at(&tree, &[k("other")]), b"3");
    let thrice = object(vec![
        ("k", number("1")),
        ("k", number("2")),
        ("k", number("3")),
    ]);
    let Node::Object { members } = &thrice else {
        panic!("the tree is an object");
    };
    assert!(matches!(held_under(members, b"k"), Held::Twice));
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
    assert!(matches!(tree.follow(&[k("nothing")]), Some(Node::Null)));
    assert!(matches!(
        tree.follow(&[k("yes")]),
        Some(Node::Flag { value: true })
    ));
    assert!(matches!(
        tree.follow(&[k("no")]),
        Some(Node::Flag { value: false })
    ));
    assert!(tree.follow(&[k("object"), k("x")]).is_none());
    assert!(tree.follow(&[k("array"), p(0)]).is_none());
    assert!(tree.follow(&[k("nothing"), k("x")]).is_none());
}

/// Two events in one frame, each with its own updates: nothing assumes there is one.
#[test]
fn nested_arrays_are_followed_by_position_at_each_depth() {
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
    assert!(tree
        .follow(&[k("events"), p(1), k("updates"), p(1)])
        .is_none());
    assert!(tree.follow(&[k("events"), p(2)]).is_none());

    // A path is followed from a node inside the tree, as a list's element is.
    let second = tree
        .follow(&[k("events"), p(1)])
        .expect("the second event is there");
    assert_eq!(bytes_at(second, &[k("updates"), p(0), k("side")]), b"bid");
}

#[test]
fn a_token_alone_is_a_tree() {
    let tree = number("5");
    assert_eq!(bytes_at(&tree, &[]), b"5");
    assert!(tree.follow(&[k("a")]).is_none());
}
