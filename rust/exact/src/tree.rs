//! The tree of a frame.
//!
//! A codec projects a frame to a tree, and the tree is all the kernel sees of the bytes. What a
//! frame means is not here: that is a row, read by `evidence`.
//!
//! - A node is an **object** (keys in the order written, each with a node), an **array** (nodes
//!   in order), or a **token**.
//! - A token is **text** (bytes), a **number** (its bytes as written, in RFC 8259's grammar), a
//!   **flag** or **null**. A number's value is read from its bytes by `decimal`, where it is
//!   wanted; the tree keeps what was written.
//! - Where the codec could not read a part, the node at that place is **refused**, with the
//!   codec's reason. The rest of the tree stands.
//! - A codec for a format that is not JSON gives the same tree: a number from a binary field
//!   written out as its exact decimal, a positional field as an element of an array, a response's
//!   status and headers as nodes like any other.
//!
//! A **path** is a list of segments, each a key or a position in an array. Reading a path from a
//! node gives exactly one of:
//!
//! | Result | When |
//! |---|---|
//! | a node | every segment resolves, and the node it ends at is not refused |
//! | absent | a key is not in its object, or a position is past its array's end |
//! | refused | the walk meets a refused node, or a key that its object holds twice |
//! | misplaced | a key meets a node that is not an object, or a position one that is not an array |
//!
//! A codec gives each key of an object once. The kernel does not rest on that: a key held twice
//! reads as refused, so a faulty projection cannot choose which of two values is read.
//!
//! A tree is built through `Builder`, which holds its shape: one root, a key before each value of
//! an object and before no value of an array, and every container closed. A misuse is kept, and
//! `finish` gives it in place of a tree.
//!
//! How it is held: nodes in the order they were given, each a few numbers, and each container's
//! children as one run of `kids`. So a node is read out whole before any branch on it, and an
//! array's element is found in one step. What is to be proved of a `Tree`: every place a node
//! names (its bytes, its key, its run of children) is within the tree, which `Builder` makes so.

use alloc::vec::Vec;

use crate::name::Text;

/// What a node is.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Text,
    Number,
    Flag { value: bool },
    Null,
    Object,
    Array,
    Refused,
}

/// What a node is, with where its bytes are in `texts`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum What {
    Text { bytes: usize },
    Number { bytes: usize },
    Flag { value: bool },
    Null,
    Object,
    Array,
    Refused { reason: usize },
}

/// How a node's parent holds it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Held {
    Root,
    Under { key: usize },
    Item,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Node {
    what: What,
    held: Held,
    /// A container's children are `kids[start .. start + count]`.
    start: usize,
    count: usize,
}

/// The tree of one frame.
#[derive(Clone, PartialEq, Eq)]
pub struct Tree {
    nodes: Vec<Node>,
    texts: Vec<Text>,
    kids: Vec<usize>,
}

/// One step of a path.
#[derive(Clone, PartialEq, Eq)]
pub enum Segment {
    Key { name: Text },
    Position { position: usize },
}

/// What reading a path gives.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Reading {
    Node { index: usize },
    Absent,
    Refused,
    Misplaced,
}

/// A key looked for among an object's children: not met yet, met once (there), or met again.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Sought {
    NotYet,
    Once { index: usize },
    Twice,
}

/// A walk along a path: at a node, or stopped with what the reading is. A loop carries this and
/// does not return from inside itself: Aeneas refuses returns from the arms of a match in a loop
/// (nightly-2026.12.06).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Walk {
    At { index: usize, node: Node },
    Stopped { reading: Reading },
}

fn same_bytes(left: &[u8], right: &[u8]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < left.len() {
        if left[i] != right[i] {
            return false;
        }
        i += 1;
    }
    true
}

impl Tree {
    /// The root. A tree has one by construction.
    pub fn root(&self) -> usize {
        0
    }

    /// The node at `index`, where the tree has one there. An index a caller holds may be any
    /// number; one the tree itself names is always within it.
    fn node(&self, index: usize) -> Option<Node> {
        if index < self.nodes.len() {
            Some(self.nodes[index])
        } else {
            None
        }
    }

    /// What the node at `index` is.
    pub fn kind(&self, index: usize) -> Option<Kind> {
        match self.node(index) {
            Some(node) => Some(match node.what {
                What::Text { bytes: _ } => Kind::Text,
                What::Number { bytes: _ } => Kind::Number,
                What::Flag { value } => Kind::Flag { value },
                What::Null => Kind::Null,
                What::Object => Kind::Object,
                What::Array => Kind::Array,
                What::Refused { reason: _ } => Kind::Refused,
            }),
            None => None,
        }
    }

    /// The bytes of the text or number token at `index`.
    pub fn bytes(&self, index: usize) -> Option<&[u8]> {
        match self.node(index) {
            Some(node) => match node.what {
                What::Text { bytes } | What::Number { bytes } => Some(self.texts[bytes].bytes()),
                What::Flag { value: _ }
                | What::Null
                | What::Object
                | What::Array
                | What::Refused { reason: _ } => None,
            },
            None => None,
        }
    }

    /// The codec's reason for the refused node at `index`.
    pub fn reason(&self, index: usize) -> Option<&[u8]> {
        match self.node(index) {
            Some(node) => match node.what {
                What::Refused { reason } => Some(self.texts[reason].bytes()),
                What::Text { bytes: _ }
                | What::Number { bytes: _ }
                | What::Flag { value: _ }
                | What::Null
                | What::Object
                | What::Array => None,
            },
            None => None,
        }
    }

    /// How many children the object or array at `index` has.
    pub fn count(&self, index: usize) -> Option<usize> {
        match self.node(index) {
            Some(node) => match node.what {
                What::Object | What::Array => Some(node.count),
                What::Text { bytes: _ }
                | What::Number { bytes: _ }
                | What::Flag { value: _ }
                | What::Null
                | What::Refused { reason: _ } => None,
            },
            None => None,
        }
    }

    /// The child at `position` of the object or array at `index`.
    pub fn child(&self, index: usize, position: usize) -> Option<usize> {
        match self.node(index) {
            Some(node) => {
                if position < node.count {
                    Some(self.kids[node.start + position])
                } else {
                    None
                }
            }
            None => None,
        }
    }

    /// The key the node at `index` is held under, where its parent is an object.
    pub fn key(&self, index: usize) -> Option<&[u8]> {
        match self.node(index) {
            Some(node) => match node.held {
                Held::Under { key } => Some(self.texts[key].bytes()),
                Held::Root | Held::Item => None,
            },
            None => None,
        }
    }

    /// Whether `node` is held under `name`.
    fn is_under(&self, node: Node, name: &[u8]) -> bool {
        match node.held {
            Held::Under { key } => same_bytes(self.texts[key].bytes(), name),
            Held::Root | Held::Item => false,
        }
    }

    /// The child of the object `parent` under `name`: absent where there is none, refused where
    /// there are two.
    fn child_under(&self, parent: Node, name: &[u8]) -> Reading {
        let mut found = Sought::NotYet;
        let mut i: usize = 0;
        while i < parent.count {
            let index = self.kids[parent.start + i];
            let child = self.nodes[index];
            if self.is_under(child, name) {
                found = match found {
                    Sought::NotYet => Sought::Once { index },
                    Sought::Once { index: _ } | Sought::Twice => Sought::Twice,
                };
            }
            i += 1;
        }
        match found {
            Sought::Once { index } => Reading::Node { index },
            Sought::NotYet => Reading::Absent,
            Sought::Twice => Reading::Refused,
        }
    }

    /// One step of a path from `node`.
    fn step(&self, node: Node, segment: &Segment) -> Reading {
        match node.what {
            What::Refused { reason: _ } => Reading::Refused,
            What::Object => match segment {
                Segment::Key { name } => self.child_under(node, name.bytes()),
                Segment::Position { position: _ } => Reading::Misplaced,
            },
            What::Array => match segment {
                Segment::Position { position } => {
                    if *position < node.count {
                        Reading::Node {
                            index: self.kids[node.start + *position],
                        }
                    } else {
                        Reading::Absent
                    }
                }
                Segment::Key { name: _ } => Reading::Misplaced,
            },
            What::Text { bytes: _ } | What::Number { bytes: _ } | What::Flag { value: _ } | What::Null => {
                Reading::Misplaced
            }
        }
    }

    /// What reading `path` from the node at `from` gives. A `from` the tree has no node at reads
    /// as absent.
    pub fn read(&self, from: usize, path: &[Segment]) -> Reading {
        let mut walk = match self.node(from) {
            Some(node) => Walk::At { index: from, node },
            None => Walk::Stopped {
                reading: Reading::Absent,
            },
        };
        let mut i: usize = 0;
        while i < path.len() {
            walk = match walk {
                Walk::At { index: _, node } => match self.step(node, &path[i]) {
                    Reading::Node { index } => Walk::At {
                        index,
                        node: self.nodes[index],
                    },
                    Reading::Absent => Walk::Stopped {
                        reading: Reading::Absent,
                    },
                    Reading::Refused => Walk::Stopped {
                        reading: Reading::Refused,
                    },
                    Reading::Misplaced => Walk::Stopped {
                        reading: Reading::Misplaced,
                    },
                },
                Walk::Stopped { reading } => Walk::Stopped { reading },
            };
            i += 1;
        }
        match walk {
            Walk::Stopped { reading } => reading,
            Walk::At { index, node } => match node.what {
                What::Refused { reason: _ } => Reading::Refused,
                What::Text { bytes: _ }
                | What::Number { bytes: _ }
                | What::Flag { value: _ }
                | What::Null
                | What::Object
                | What::Array => Reading::Node { index },
            },
        }
    }
}

/// How a `Builder` was misused.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Misuse {
    /// A second value was given at the root.
    SecondRoot,
    /// A value was given in an object with no key before it.
    ValueWithoutKey,
    /// A key was given where no object is open, or twice before one value.
    KeyOutOfPlace,
    /// `close` was called with nothing open, or with a key waiting for its value.
    CloseOutOfPlace,
    /// `finish` was called with no root, or with a container still open.
    Unfinished,
}

/// What `Builder::finish` gives.
#[derive(Clone, PartialEq, Eq)]
pub enum Built {
    Tree { tree: Tree },
    Misbuilt { misuse: Misuse },
}

/// The key waiting for the next value of an open object, or that none is.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Waiting {
    Nothing,
    Key { key: usize },
}

/// A container being filled: where it is, whether it is an object, where its children begin
/// among those not yet given a run, and the key waiting.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Open {
    container: usize,
    object: bool,
    base: usize,
    waiting: Waiting,
}

/// Whether a builder has been misused, and how first.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Fault {
    Sound,
    Misused { misuse: Misuse },
}

/// Whether a value was put in the tree, and where.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Placed {
    At { index: usize },
    Nowhere,
}

/// Builds a tree, a value at a time, in the order a frame is read.
pub struct Builder {
    nodes: Vec<Node>,
    texts: Vec<Text>,
    kids: Vec<usize>,
    /// The children of the open containers, outermost first, in the first `unsettled` places.
    children: Vec<usize>,
    unsettled: usize,
    /// The open containers, outermost first, in the first `depth` places.
    open: Vec<Open>,
    depth: usize,
    fault: Fault,
}

impl Builder {
    pub fn empty() -> Builder {
        Builder {
            nodes: Vec::new(),
            texts: Vec::new(),
            kids: Vec::new(),
            children: Vec::new(),
            unsettled: 0,
            open: Vec::new(),
            depth: 0,
            fault: Fault::Sound,
        }
    }

    /// Keep the first misuse.
    fn misused(&mut self, misuse: Misuse) {
        if self.is_sound() {
            self.fault = Fault::Misused { misuse };
        }
    }

    fn is_sound(&self) -> bool {
        match self.fault {
            Fault::Sound => true,
            Fault::Misused { misuse: _ } => false,
        }
    }

    fn keep(&mut self, bytes: &[u8]) -> usize {
        let index = self.texts.len();
        self.texts.push(Text::from_bytes(bytes));
        index
    }

    /// Put a node where the next value goes. A builder already misused places nothing.
    fn place(&mut self, what: What) -> Placed {
        if !self.is_sound() {
            return Placed::Nowhere;
        }
        let index = self.nodes.len();
        if self.depth == 0 {
            if index != 0 {
                self.misused(Misuse::SecondRoot);
                return Placed::Nowhere;
            }
            self.nodes.push(Node {
                what,
                held: Held::Root,
                start: 0,
                count: 0,
            });
            return Placed::At { index };
        }
        let top = self.depth - 1;
        let open = self.open[top];
        let held = if open.object {
            match open.waiting {
                Waiting::Key { key } => Held::Under { key },
                Waiting::Nothing => {
                    self.misused(Misuse::ValueWithoutKey);
                    return Placed::Nowhere;
                }
            }
        } else {
            Held::Item
        };
        self.nodes.push(Node {
            what,
            held,
            start: 0,
            count: 0,
        });
        if self.unsettled < self.children.len() {
            self.children[self.unsettled] = index;
        } else {
            self.children.push(index);
        }
        self.unsettled += 1;
        self.open[top] = Open {
            container: open.container,
            object: open.object,
            base: open.base,
            waiting: Waiting::Nothing,
        };
        Placed::At { index }
    }

    /// Place a container and open it.
    fn open_container(&mut self, what: What, object: bool) {
        match self.place(what) {
            Placed::At { index } => {
                let open = Open {
                    container: index,
                    object,
                    base: self.unsettled,
                    waiting: Waiting::Nothing,
                };
                if self.depth < self.open.len() {
                    self.open[self.depth] = open;
                } else {
                    self.open.push(open);
                }
                self.depth += 1;
            }
            // The misuse is kept by `place`; a container that was not placed is not opened.
            Placed::Nowhere => {}
        }
    }

    /// A text token.
    pub fn text(&mut self, bytes: &[u8]) {
        if self.is_sound() {
            let kept = self.keep(bytes);
            self.place(What::Text { bytes: kept });
        }
    }

    /// A number token, as written.
    pub fn number(&mut self, bytes: &[u8]) {
        if self.is_sound() {
            let kept = self.keep(bytes);
            self.place(What::Number { bytes: kept });
        }
    }

    pub fn flag(&mut self, value: bool) {
        self.place(What::Flag { value });
    }

    pub fn null(&mut self) {
        self.place(What::Null);
    }

    /// A part the codec could not read, with its reason.
    pub fn refused(&mut self, reason: &[u8]) {
        if self.is_sound() {
            let kept = self.keep(reason);
            self.place(What::Refused { reason: kept });
        }
    }

    pub fn open_object(&mut self) {
        self.open_container(What::Object, true);
    }

    pub fn open_array(&mut self) {
        self.open_container(What::Array, false);
    }

    /// The key of the next value of the object that is open.
    pub fn key(&mut self, name: &[u8]) {
        if !self.is_sound() {
            return;
        }
        if self.depth == 0 {
            self.misused(Misuse::KeyOutOfPlace);
            return;
        }
        let top = self.depth - 1;
        let open = self.open[top];
        let free = match open.waiting {
            Waiting::Nothing => true,
            Waiting::Key { key: _ } => false,
        };
        if !open.object || !free {
            self.misused(Misuse::KeyOutOfPlace);
            return;
        }
        let key = self.keep(name);
        self.open[top] = Open {
            container: open.container,
            object: open.object,
            base: open.base,
            waiting: Waiting::Key { key },
        };
    }

    /// Close the object or array that is open: its children become its run.
    pub fn close(&mut self) {
        if !self.is_sound() {
            return;
        }
        if self.depth == 0 {
            self.misused(Misuse::CloseOutOfPlace);
            return;
        }
        let open = self.open[self.depth - 1];
        match open.waiting {
            Waiting::Key { key: _ } => self.misused(Misuse::CloseOutOfPlace),
            Waiting::Nothing => {
                let start = self.kids.len();
                let mut i: usize = open.base;
                while i < self.unsettled {
                    let child = self.children[i];
                    self.kids.push(child);
                    i += 1;
                }
                let mut container = self.nodes[open.container];
                container.start = start;
                container.count = self.unsettled - open.base;
                self.nodes[open.container] = container;
                self.unsettled = open.base;
                self.depth -= 1;
            }
        }
    }

    /// The tree, where it was built whole.
    pub fn finish(self) -> Built {
        match self.fault {
            Fault::Misused { misuse } => Built::Misbuilt { misuse },
            Fault::Sound => {
                if self.depth != 0 || self.nodes.is_empty() {
                    Built::Misbuilt {
                        misuse: Misuse::Unfinished,
                    }
                } else {
                    Built::Tree {
                        tree: Tree {
                            nodes: self.nodes,
                            texts: self.texts,
                            kids: self.kids,
                        },
                    }
                }
            }
        }
    }
}
