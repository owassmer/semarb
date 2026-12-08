//! The tree of a frame.
//!
//! A codec projects a frame to a tree, and the tree is all the kernel sees of the bytes. What a
//! frame means is not here: that is a row, read by `evidence`.
//!
//! A node is one of:
//!
//! - an **object**: its members in the order written, each a key and a node;
//! - an **array**: nodes in order;
//! - a token: **text** (bytes), a **number** (its bytes as written; `decimal` reads their value
//!   where it is wanted), a **flag**, or **null**.
//!
//! A codec for a format that is not JSON gives the same tree: a number from a binary field
//! written out as its exact decimal, a positional field as an element of an array, a response's
//! status and headers as nodes like any other.
//!
//! **The tree is of the whole frame.** A codec gives the tree of the frame, or says the frame is
//! not of its grammar. There is no node that stands for a part that was not read: a frame read in
//! part is a frame the desk's description does not describe, and no value here says otherwise.
//!
//! The type is the definition, so every value of it is a tree and a codec builds one as a value.
//! There is no handle into a tree other than a borrow of one of its nodes.
//!
//! An object holds its members as written, so it may hold a key twice, since a frame may. This
//! module says how often an object holds a key (`held_under`) and where a path leads (`follow`).
//! Whether a frame is the message a row describes is `evidence`'s one question, and a key held
//! twice is among the ways it is not.

use alloc::vec::Vec;

use crate::text::Text;

/// A node of a frame's tree.
pub enum Node {
    Object { members: Vec<Member> },
    Array { items: Vec<Node> },
    Text { bytes: Text },
    Number { bytes: Text },
    Flag { value: bool },
    Null,
}

/// One member of an object: a key as written, and what it holds.
pub struct Member {
    pub key: Text,
    pub value: Node,
}

// A tree copied whole, and two trees compared whole. A derived copy or comparison would go over an
// object's members and an array's items through the vector's own, which calls back into the
// node's; these go over each by calling themselves on the rest (see `fit`).

impl Clone for Node {
    fn clone(&self) -> Node {
        copied(self)
    }
}

impl PartialEq for Node {
    fn eq(&self, other: &Node) -> bool {
        same(self, other)
    }
}

impl Eq for Node {}

/// A node, copied whole.
fn copied(node: &Node) -> Node {
    match node {
        Node::Object { members } => Node::Object {
            members: members_copied(members, 0, Vec::new()),
        },
        Node::Array { items } => Node::Array {
            items: items_copied(items, 0, Vec::new()),
        },
        Node::Text { bytes } => Node::Text {
            bytes: bytes.clone(),
        },
        Node::Number { bytes } => Node::Number {
            bytes: bytes.clone(),
        },
        Node::Flag { value } => Node::Flag { value: *value },
        Node::Null => Node::Null,
    }
}

fn members_copied(members: &[Member], from: usize, so_far: Vec<Member>) -> Vec<Member> {
    if from < members.len() {
        let mut out = so_far;
        out.push(Member {
            key: members[from].key.clone(),
            value: copied(&members[from].value),
        });
        members_copied(members, from + 1, out)
    } else {
        so_far
    }
}

fn items_copied(items: &[Node], from: usize, so_far: Vec<Node>) -> Vec<Node> {
    if from < items.len() {
        let mut out = so_far;
        out.push(copied(&items[from]));
        items_copied(items, from + 1, out)
    } else {
        so_far
    }
}

fn both(left: bool, right: bool) -> bool {
    if left {
        right
    } else {
        false
    }
}

/// Whether two nodes are one tree: of one kind, with the same members in the same order, the
/// same items, or the same token.
fn same(left: &Node, right: &Node) -> bool {
    match left {
        Node::Object { members } => match right {
            Node::Object { members: others } => both(
                members.len() == others.len(),
                members_same(members, others, 0),
            ),
            Node::Array { items: _ }
            | Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null => false,
        },
        Node::Array { items } => match right {
            Node::Array { items: others } => {
                both(items.len() == others.len(), items_same(items, others, 0))
            }
            Node::Object { members: _ }
            | Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null => false,
        },
        Node::Text { bytes } => match right {
            Node::Text { bytes: others } => bytes.is(others.bytes()),
            Node::Object { members: _ }
            | Node::Array { items: _ }
            | Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null => false,
        },
        Node::Number { bytes } => match right {
            Node::Number { bytes: others } => bytes.is(others.bytes()),
            Node::Object { members: _ }
            | Node::Array { items: _ }
            | Node::Text { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null => false,
        },
        Node::Flag { value } => match right {
            Node::Flag { value: other } => *value == *other,
            Node::Object { members: _ }
            | Node::Array { items: _ }
            | Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Null => false,
        },
        Node::Null => match right {
            Node::Null => true,
            Node::Object { members: _ }
            | Node::Array { items: _ }
            | Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Flag { value: _ } => false,
        },
    }
}

/// Whether the members from `from` on are the same, key and node, where there are as many.
fn members_same(left: &[Member], right: &[Member], from: usize) -> bool {
    if from < left.len() {
        if from < right.len() {
            let key = left[from].key.is(right[from].key.bytes());
            let value = same(&left[from].value, &right[from].value);
            both(both(key, value), members_same(left, right, from + 1))
        } else {
            false
        }
    } else {
        true
    }
}

/// Whether the items from `from` on are the same, where there are as many.
fn items_same(left: &[Node], right: &[Node], from: usize) -> bool {
    if from < left.len() {
        if from < right.len() {
            both(
                same(&left[from], &right[from]),
                items_same(left, right, from + 1),
            )
        } else {
            false
        }
    } else {
        true
    }
}

/// One step of a path.
#[derive(Clone)]
pub enum Segment {
    Key { name: Text },
    Position { position: usize },
}

/// How often an object holds a key: never, once (and what it holds there), or more.
pub enum Held<'a> {
    Never,
    Once { value: &'a Node },
    Twice,
}

/// How often a key has been met among an object's members, and where the first time.
enum Met {
    Never,
    Once { place: usize },
    Twice,
}

/// One more member seen, which is or is not under the key looked for.
fn seen(met: Met, place: usize, under: bool) -> Met {
    if under {
        match met {
            Met::Never => Met::Once { place },
            Met::Once { place: _ } | Met::Twice => Met::Twice,
        }
    } else {
        met
    }
}

/// How often these members hold `key`.
pub fn held_under<'a>(members: &'a [Member], key: &[u8]) -> Held<'a> {
    let mut met = Met::Never;
    let mut i: usize = 0;
    while i < members.len() {
        let under = members[i].key.is(key);
        met = seen(met, i, under);
        i += 1;
    }
    match met {
        Met::Never => Held::Never,
        Met::Once { place } => Held::Once {
            value: &members[place].value,
        },
        Met::Twice => Held::Twice,
    }
}

impl Node {
    /// The node `path` leads to from this one, where it leads to one: each key is of an object
    /// that holds it once, and each position is within an array.
    pub fn follow(&self, path: &[Segment]) -> Option<&Node> {
        self.follow_onward(path, 0)
    }

    fn follow_onward(&self, path: &[Segment], done: usize) -> Option<&Node> {
        if done < path.len() {
            match self.step(&path[done]) {
                Some(node) => node.follow_onward(path, done + 1),
                None => None,
            }
        } else {
            Some(self)
        }
    }

    /// The node one segment leads to from this one.
    fn step(&self, segment: &Segment) -> Option<&Node> {
        match self {
            Node::Object { members } => match segment {
                Segment::Key { name } => match held_under(members, name.bytes()) {
                    Held::Once { value } => Some(value),
                    Held::Never | Held::Twice => None,
                },
                Segment::Position { position: _ } => None,
            },
            Node::Array { items } => match segment {
                Segment::Position { position } => {
                    if *position < items.len() {
                        Some(&items[*position])
                    } else {
                        None
                    }
                }
                Segment::Key { name: _ } => None,
            },
            Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null => None,
        }
    }
}
