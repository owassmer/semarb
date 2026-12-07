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
//!   where it is wanted), a **flag**, or **null**;
//! - **refused**: a part the codec could not read, with the codec's reason. The rest of the tree
//!   stands.
//!
//! A codec for a format that is not JSON gives the same tree: a number from a binary field
//! written out as its exact decimal, a positional field as an element of an array, a response's
//! status and headers as nodes like any other.
//!
//! The type is the definition, so every value of it is a tree and a codec builds one as a value.
//! There is no handle into a tree other than a borrow of one of its nodes.
//!
//! A **path** is a list of segments, each a key or a position in an array. Reading a path from a
//! node gives exactly one of:
//!
//! | Result | When |
//! |---|---|
//! | a node | every segment resolves, and the node it ends at is not refused |
//! | absent | a key is not in its object, or a position is past its array's end |
//! | refused | the walk meets or ends at a refused node, or a key that its object holds twice |
//! | misplaced | a key meets a node that is not an object, or a position one that is not an array |
//!
//! An object may hold a key twice, since a frame may. A path through that key reads as refused,
//! so neither a codec nor a row chooses which of two values is read.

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
    Refused { reason: Text },
}

/// One member of an object: a key as written, and what it holds.
pub struct Member {
    pub key: Text,
    pub value: Node,
}

/// One step of a path.
pub enum Segment {
    Key { name: Text },
    Position { position: usize },
}

/// What reading a path gives.
pub enum Reading<'a> {
    Node { node: &'a Node },
    Absent,
    Refused,
    Misplaced,
}

/// How often an object holds a key: never, once (at this place among its members), or more.
enum Held {
    Never,
    Once { place: usize },
    Twice,
}

/// One more member seen, which is or is not under the key looked for.
fn seen(held: Held, place: usize, under: bool) -> Held {
    if under {
        match held {
            Held::Never => Held::Once { place },
            Held::Once { place: _ } | Held::Twice => Held::Twice,
        }
    } else {
        held
    }
}

fn held_under(members: &[Member], name: &[u8]) -> Held {
    let mut held = Held::Never;
    let mut i: usize = 0;
    while i < members.len() {
        let under = members[i].key.is(name);
        held = seen(held, i, under);
        i += 1;
    }
    held
}

impl Node {
    /// What reading `path` from this node gives.
    pub fn read(&self, path: &[Segment]) -> Reading<'_> {
        self.read_onward(path, 0)
    }

    /// What reading `path` from its segment `done` on gives, from this node.
    fn read_onward(&self, path: &[Segment], done: usize) -> Reading<'_> {
        if done < path.len() {
            match self.step(&path[done]) {
                Reading::Node { node } => node.read_onward(path, done + 1),
                Reading::Absent => Reading::Absent,
                Reading::Refused => Reading::Refused,
                Reading::Misplaced => Reading::Misplaced,
            }
        } else {
            match self {
                Node::Refused { reason: _ } => Reading::Refused,
                Node::Object { members: _ }
                | Node::Array { items: _ }
                | Node::Text { bytes: _ }
                | Node::Number { bytes: _ }
                | Node::Flag { value: _ }
                | Node::Null => Reading::Node { node: self },
            }
        }
    }

    /// What one segment names from this node. The node it gives may itself be refused; that is
    /// read where the path goes on from it or ends at it.
    fn step(&self, segment: &Segment) -> Reading<'_> {
        match self {
            Node::Refused { reason: _ } => Reading::Refused,
            Node::Object { members } => match segment {
                Segment::Key { name } => match held_under(members, name.bytes()) {
                    Held::Once { place } => Reading::Node {
                        node: &members[place].value,
                    },
                    Held::Never => Reading::Absent,
                    Held::Twice => Reading::Refused,
                },
                Segment::Position { position: _ } => Reading::Misplaced,
            },
            Node::Array { items } => match segment {
                Segment::Position { position } => {
                    if *position < items.len() {
                        Reading::Node {
                            node: &items[*position],
                        }
                    } else {
                        Reading::Absent
                    }
                }
                Segment::Key { name: _ } => Reading::Misplaced,
            },
            Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null => Reading::Misplaced,
        }
    }
}
