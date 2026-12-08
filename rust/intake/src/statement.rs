//! The kernel's own statements as bytes.
//!
//! A statement of the kernel's own is a tree, made and read by the kernel's own form of it
//! (`exact::instruct`): the desk's instruction, the custodian's tie of a hand-off. On the tape it
//! stands as bytes, and an instruction is called by the SHA-256 of those bytes. So a tree's bytes
//! are written one way: every tree has exactly one form, and bytes that are not one tree's form
//! whole are no statement.
//!
//! A node is its tag, then what it holds:
//!
//! | tag | node   | then                                                                     |
//! |-----|--------|--------------------------------------------------------------------------|
//! | 0   | object | the number of its members; then each member's key and value, in order     |
//! | 1   | array  | the number of its items; then each item, in order                         |
//! | 2   | text   | the bytes                                                                 |
//! | 3   | number | the bytes, as written                                                     |
//! | 4   | flag   | one byte: 0 for false, 1 for true                                         |
//! | 5   | null   | nothing                                                                   |
//!
//! A key, a text and a number's bytes are their length, then the bytes. A number of members or
//! items and a length are the tape's varint, which has one form. A text is bytes, so any tree the
//! kernel can make has its form, and the form is the tree's bytes exactly: reading a form gives
//! the tree it was written from, and writing that tree gives the form back.
//!
//! Reading and writing go node by node with a stack of their own, so the depth of a tree is no
//! depth of the program's.

use exact::schema::Digest;
use exact::text::Text;
use exact::tree::{Member, Node};
use sha2::{Digest as _, Sha256};
use tape::encoding::{put_varint, Fault, In};

const OBJECT: u8 = 0;
const ARRAY: u8 = 1;
const TEXT: u8 = 2;
const NUMBER: u8 = 3;
const FLAG: u8 = 4;
const NULL: u8 = 5;

/// What an instruction of the desk's is called by: the SHA-256 of its bytes.
pub fn identity(bytes: &[u8]) -> Digest {
    let mut digest = [0u8; 32];
    digest.copy_from_slice(&Sha256::digest(bytes));
    Digest::from_bytes(&digest).expect("a SHA-256 is thirty-two bytes")
}

/// A count of what memory holds, as the varint states it.
fn counted(count: usize) -> u64 {
    u64::try_from(count).expect("a count of what memory holds fits 64 bits")
}

/// A run of bytes: its length, then the bytes.
fn put_run(out: &mut Vec<u8>, bytes: &[u8]) {
    put_varint(out, counted(bytes.len()));
    out.extend_from_slice(bytes);
}

/// What is written next: a node, or the key of a member before its value.
enum Written<'a> {
    Node(&'a Node),
    Key(&'a Text),
}

/// The bytes of a tree: its one form.
pub fn bytes_of(tree: &Node) -> Vec<u8> {
    let mut out = Vec::new();
    let mut next = vec![Written::Node(tree)];
    while let Some(written) = next.pop() {
        match written {
            Written::Key(key) => put_run(&mut out, key.bytes()),
            Written::Node(node) => match node {
                Node::Object { members } => {
                    out.push(OBJECT);
                    put_varint(&mut out, counted(members.len()));
                    for member in members.iter().rev() {
                        next.push(Written::Node(&member.value));
                        next.push(Written::Key(&member.key));
                    }
                }
                Node::Array { items } => {
                    out.push(ARRAY);
                    put_varint(&mut out, counted(items.len()));
                    for item in items.iter().rev() {
                        next.push(Written::Node(item));
                    }
                }
                Node::Text { bytes } => {
                    out.push(TEXT);
                    put_run(&mut out, bytes.bytes());
                }
                Node::Number { bytes } => {
                    out.push(NUMBER);
                    put_run(&mut out, bytes.bytes());
                }
                Node::Flag { value } => {
                    out.push(FLAG);
                    out.push(u8::from(*value));
                }
                Node::Null => out.push(NULL),
            },
        }
    }
    out
}

/// A run of bytes, as its length and then its bytes.
fn run<'a>(input: &mut In<'a>) -> Result<&'a [u8], Fault> {
    let length = input.varint()?;
    // A length that does not fit this machine's memory is longer than what is left.
    let length = usize::try_from(length).map_err(|_| Fault::Short)?;
    input.take(length)
}

/// A container being read: how many of its members or items are still to come, and those read.
enum Open {
    Object {
        to_come: u64,
        members: Vec<Member>,
        key: Text,
    },
    Array {
        to_come: u64,
        items: Vec<Node>,
    },
}

/// What a tag begins: a node whole, or a container with this many to come.
enum Begun {
    Whole(Node),
    Object(u64),
    Array(u64),
}

fn begun(input: &mut In<'_>) -> Result<Begun, Fault> {
    match input.byte()? {
        OBJECT => Ok(Begun::Object(input.varint()?)),
        ARRAY => Ok(Begun::Array(input.varint()?)),
        TEXT => Ok(Begun::Whole(Node::Text {
            bytes: Text::from_bytes(run(input)?),
        })),
        NUMBER => Ok(Begun::Whole(Node::Number {
            bytes: Text::from_bytes(run(input)?),
        })),
        FLAG => match input.byte()? {
            0 => Ok(Begun::Whole(Node::Flag { value: false })),
            1 => Ok(Begun::Whole(Node::Flag { value: true })),
            other => Err(Fault::Tag(other)),
        },
        NULL => Ok(Begun::Whole(Node::Null)),
        other => Err(Fault::Tag(other)),
    }
}

/// The tree whose one form these bytes are, where they are one tree's form whole; or what is
/// wrong with them.
pub fn tree_of(bytes: &[u8]) -> Result<Node, Fault> {
    let mut input = In { bytes };
    let mut open: Vec<Open> = Vec::new();
    loop {
        let mut whole = match begun(&mut input)? {
            Begun::Whole(node) => node,
            Begun::Object(0) => Node::Object {
                members: Vec::new(),
            },
            Begun::Array(0) => Node::Array { items: Vec::new() },
            Begun::Object(to_come) => {
                let key = Text::from_bytes(run(&mut input)?);
                open.push(Open::Object {
                    to_come,
                    members: Vec::new(),
                    key,
                });
                continue;
            }
            Begun::Array(to_come) => {
                open.push(Open::Array {
                    to_come,
                    items: Vec::new(),
                });
                continue;
            }
        };
        // A node is whole: it is the next member or item of the container it is in, which may
        // then be whole itself, and so on up.
        loop {
            match open.pop() {
                None => {
                    input.end()?;
                    return Ok(whole);
                }
                Some(Open::Object {
                    to_come,
                    mut members,
                    key,
                }) => {
                    members.push(Member { key, value: whole });
                    let to_come = to_come - 1;
                    if to_come == 0 {
                        whole = Node::Object { members };
                    } else {
                        let key = Text::from_bytes(run(&mut input)?);
                        open.push(Open::Object {
                            to_come,
                            members,
                            key,
                        });
                        break;
                    }
                }
                Some(Open::Array { to_come, mut items }) => {
                    items.push(whole);
                    let to_come = to_come - 1;
                    if to_come == 0 {
                        whole = Node::Array { items };
                    } else {
                        open.push(Open::Array { to_come, items });
                        break;
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    //! Claims about the form: a tree is read back from its bytes, the form is the tree's one
    //! form, and an instruction is called by the SHA-256 of it.

    use super::{bytes_of, identity, tree_of};
    use exact::text::Text;
    use exact::tree::{Member, Node};
    use sha2::{Digest as _, Sha256};
    use tape::encoding::Fault;

    fn text(bytes: &[u8]) -> Node {
        Node::Text {
            bytes: Text::from_bytes(bytes),
        }
    }

    fn member(key: &[u8], value: Node) -> Member {
        Member {
            key: Text::from_bytes(key),
            value,
        }
    }

    /// A tree of every kind of node, with a key held twice, an empty object and array, and text
    /// that is not UTF-8.
    fn every_kind() -> Node {
        Node::Object {
            members: vec![
                member(b"act", text(b"fetch")),
                member(
                    b"legs",
                    Node::Array {
                        items: vec![
                            Node::Number {
                                bytes: Text::from_bytes(b"-0.0125"),
                            },
                            Node::Flag { value: true },
                            Node::Flag { value: false },
                            Node::Null,
                            Node::Object {
                                members: Vec::new(),
                            },
                            Node::Array { items: Vec::new() },
                        ],
                    },
                ),
                member(b"act", text(&[0xff, 0x00, 0x80])),
                member(b"", text(b"")),
            ],
        }
    }

    /// The bytes of a tree, compared as their forms: equal trees have equal forms.
    fn same(left: &Node, right: &Node) -> bool {
        bytes_of(left) == bytes_of(right)
    }

    #[test]
    fn a_tree_is_read_back_from_its_bytes_and_written_back_to_them() {
        let tree = every_kind();
        let bytes = bytes_of(&tree);
        let read = tree_of(&bytes).expect("a tree's form is read");
        assert!(same(&read, &tree));
        assert_eq!(bytes_of(&read), bytes);
        // The form as the table states it, for a small tree: an object of one member whose
        // value is a flag.
        let small = Node::Object {
            members: vec![member(b"k", Node::Flag { value: true })],
        };
        assert_eq!(bytes_of(&small), [0, 1, 1, b'k', 4, 1]);
    }

    #[test]
    fn bytes_that_are_not_one_tree_s_form_whole_are_no_statement() {
        let bytes = bytes_of(&every_kind());
        // Something after the tree.
        let mut longer = bytes.clone();
        longer.push(5);
        assert!(matches!(tree_of(&longer), Err(Fault::Long)));
        // The tree cut short, at every length.
        for length in 0..bytes.len() {
            assert!(tree_of(&bytes[..length]).is_err(), "{length} bytes");
        }
        // A tag that is none of the six, a flag that is neither 0 nor 1, and a count in a longer
        // form than its one.
        assert!(matches!(tree_of(&[6]), Err(Fault::Tag(6))));
        assert!(matches!(tree_of(&[4, 2]), Err(Fault::Tag(2))));
        assert!(matches!(tree_of(&[1, 0x80, 0x00]), Err(Fault::Varint)));
        // A count of more items than follow.
        assert!(matches!(tree_of(&[1, 3, 5, 5]), Err(Fault::Short)));
    }

    #[test]
    fn a_tree_deeper_than_a_thread_s_stack_is_read_and_written() {
        // Nested a hundred thousand arrays deep.
        let depth = 100_000;
        let mut bytes = Vec::new();
        for _ in 0..depth {
            bytes.extend_from_slice(&[1, 1]);
        }
        bytes.push(5);
        let tree = tree_of(&bytes).expect("the form is whole");
        assert_eq!(bytes_of(&tree), bytes);
        // A tree is dropped node by node, so this one is taken apart here, from the top.
        let mut node = tree;
        loop {
            node = match node {
                Node::Array { mut items } => match items.pop() {
                    Some(inner) => inner,
                    None => break,
                },
                Node::Object { .. }
                | Node::Text { .. }
                | Node::Number { .. }
                | Node::Flag { .. }
                | Node::Null => break,
            };
        }
    }

    #[test]
    fn an_instruction_is_called_by_the_sha_256_of_its_bytes() {
        let bytes = bytes_of(&every_kind());
        let mut expected = [0u8; 32];
        expected.copy_from_slice(&Sha256::digest(&bytes));
        assert_eq!(identity(&bytes).bytes(), &expected[..]);
        // Another tree is another statement, called by another digest.
        let other = bytes_of(&Node::Null);
        assert!(identity(&other).bytes() != identity(&bytes).bytes());
    }
}
