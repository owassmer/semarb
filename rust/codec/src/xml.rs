//! An XML 1.0 document as a tree: a declaration, then one element.
//!
//! The reader is of the part of XML the sources here write: elements with ASCII names, character
//! data with the five named entities and numeric character references, and attributes on the
//! root element. A document with anything else (a comment, a CDATA section, a processing
//! instruction after the declaration, a document type, an attribute below the root, character
//! data beside child elements) is refused as not of this grammar; nothing of a document is
//! passed over.
//!
//! XML does not say which elements repeat. The grammar that calls [`read`] does, by the names
//! of a parent and its child: each such child is one item of an array under the child's name,
//! at the place of its first occurrence. Every other element is one member, in document order,
//! so an element written twice is two members of one key, as written. An element with no child
//! element is its character data as text, entities decoded; an element with child elements is
//! an object.

use crate::tree::{member, node_text, Member, Node};
use crate::Refusal;

/// A document read: the root element's name and attributes, and the tree of its content.
pub struct Document {
    pub root: String,
    pub attributes: Vec<(String, String)>,
    pub content: Node,
}

fn fault(detail: impl Into<String>) -> Refusal {
    Refusal::BadFraming {
        part: "xml",
        detail: detail.into(),
    }
}

struct Open {
    name: String,
    children: Vec<(String, Node)>,
    data: Vec<u8>,
}

/// A start tag: the element's name, its attributes, and whether the tag closes the element
/// itself (`<a/>`).
struct StartTag {
    name: String,
    attributes: Vec<(String, String)>,
    closes: bool,
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    fn is_at(&self, literal: &[u8]) -> bool {
        self.bytes.get(self.at..self.at + literal.len()) == Some(literal)
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.at).copied()
    }

    fn skip_space(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) {
            self.at += 1;
        }
    }

    fn expect(&mut self, byte: u8, what: &str) -> Result<(), Refusal> {
        if self.peek() == Some(byte) {
            self.at += 1;
            Ok(())
        } else {
            Err(fault(format!("expected {what} at byte {}", self.at)))
        }
    }

    fn name(&mut self) -> Result<String, Refusal> {
        let start = self.at;
        while let Some(byte) = self.peek() {
            if byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'-' | b'.' | b':') {
                self.at += 1;
            } else {
                break;
            }
        }
        if self.at == start {
            return Err(fault(format!("expected a name at byte {start}")));
        }
        match std::str::from_utf8(&self.bytes[start..self.at]) {
            Ok(name) => Ok(name.to_owned()),
            Err(_) => Err(Refusal::InvalidUtf8),
        }
    }

    /// A start tag, from its `<`.
    fn start_tag(&mut self) -> Result<StartTag, Refusal> {
        self.expect(b'<', "`<`")?;
        let name = self.name()?;
        let mut attributes = Vec::new();
        loop {
            self.skip_space();
            if self.is_at(b"/>") {
                self.at += 2;
                return Ok(StartTag {
                    name,
                    attributes,
                    closes: true,
                });
            }
            if self.peek() == Some(b'>') {
                self.at += 1;
                return Ok(StartTag {
                    name,
                    attributes,
                    closes: false,
                });
            }
            let attribute = self.name()?;
            self.skip_space();
            self.expect(b'=', "`=` after an attribute's name")?;
            self.skip_space();
            let quote = match self.peek() {
                Some(quote @ (b'"' | b'\'')) => quote,
                Some(_) | None => {
                    return Err(fault(format!(
                        "expected a quoted attribute value at byte {}",
                        self.at
                    )))
                }
            };
            self.at += 1;
            let start = self.at;
            while self.peek().is_some_and(|byte| byte != quote) {
                self.at += 1;
            }
            let value = decode(&self.bytes[start..self.at])?;
            self.expect(quote, "the attribute value's closing quote")?;
            attributes.push((attribute, value));
        }
    }
}

/// Character data with its references replaced: the five named entities, and `&#N;` / `&#xH;`.
fn decode(raw: &[u8]) -> Result<String, Refusal> {
    let mut out = Vec::with_capacity(raw.len());
    let mut at = 0usize;
    while let Some(&byte) = raw.get(at) {
        if byte != b'&' {
            out.push(byte);
            at += 1;
            continue;
        }
        let start = at + 1;
        let mut end = start;
        while raw.get(end).is_some_and(|b| *b != b';') {
            end += 1;
        }
        if raw.get(end) != Some(&b';') {
            return Err(fault("a reference with no `;`"));
        }
        let reference = &raw[start..end];
        let character = match reference {
            b"amp" => '&',
            b"lt" => '<',
            b"gt" => '>',
            b"quot" => '"',
            b"apos" => '\'',
            [b'#', b'x', digits @ ..] => code_point(digits, 16)?,
            [b'#', digits @ ..] => code_point(digits, 10)?,
            _ => {
                return Err(fault(format!(
                    "a reference to an entity no declaration is read for: {:?}",
                    String::from_utf8_lossy(reference)
                )))
            }
        };
        let mut buffer = [0u8; 4];
        out.extend_from_slice(character.encode_utf8(&mut buffer).as_bytes());
        at = end + 1;
    }
    String::from_utf8(out).map_err(|_| Refusal::InvalidUtf8)
}

fn code_point(digits: &[u8], radix: u32) -> Result<char, Refusal> {
    let text = std::str::from_utf8(digits).map_err(|_| Refusal::InvalidUtf8)?;
    let number = u32::from_str_radix(text, radix)
        .map_err(|_| fault(format!("a character reference that is no number: {text:?}")))?;
    char::from_u32(number)
        .ok_or_else(|| fault(format!("a character reference to no character: {number}")))
}

/// The content of an element that has closed: text where it holds no element, an object where
/// it holds elements, with the children `lists` names gathered into arrays.
fn closed(open: Open, lists: &[(&str, &str)]) -> Result<Node, Refusal> {
    if open.children.is_empty() {
        return Ok(node_text(decode(&open.data)?.as_bytes()));
    }
    if open
        .data
        .iter()
        .any(|byte| !matches!(byte, b' ' | b'\t' | b'\r' | b'\n'))
    {
        return Err(fault(format!(
            "element `{}` holds character data beside child elements",
            open.name
        )));
    }
    let mut members: Vec<Member> = Vec::with_capacity(open.children.len());
    let mut arrays: Vec<(String, usize)> = Vec::new();
    for (name, node) in open.children {
        let repeats = lists
            .iter()
            .any(|(parent, child)| *parent == open.name && *child == name);
        if !repeats {
            members.push(member(name.as_bytes(), node));
            continue;
        }
        match arrays.iter().find(|(listed, _)| *listed == name) {
            Some((_, index)) => {
                if let Node::Array { items } = &mut members[*index].value {
                    items.push(node);
                }
            }
            None => {
                arrays.push((name.clone(), members.len()));
                members.push(member(name.as_bytes(), Node::Array { items: vec![node] }));
            }
        }
    }
    Ok(Node::Object { members })
}

/// Read one XML document. `lists` names, by parent and child, the elements that repeat.
pub fn read(bytes: &[u8], lists: &[(&str, &str)]) -> Result<Document, Refusal> {
    let mut reader = Reader { bytes, at: 0 };
    if reader.is_at(b"\xEF\xBB\xBF") {
        reader.at += 3;
    }
    reader.skip_space();
    if reader.is_at(b"<?xml") {
        while !reader.is_at(b"?>") {
            if reader.peek().is_none() {
                return Err(fault("the declaration has no `?>`"));
            }
            reader.at += 1;
        }
        reader.at += 2;
        reader.skip_space();
    }
    if reader.is_at(b"<!") || reader.is_at(b"<?") {
        return Err(fault(
            "a comment, document type or processing instruction before the root element",
        ));
    }
    let StartTag {
        name: root,
        attributes,
        closes,
    } = reader.start_tag()?;
    let mut stack: Vec<Open> = Vec::new();
    let mut content: Option<Node> = None;
    if closes {
        content = Some(node_text(b""));
    } else {
        stack.push(Open {
            name: root.clone(),
            children: Vec::new(),
            data: Vec::new(),
        });
    }
    while let Some(top) = stack.last_mut() {
        if reader.is_at(b"</") {
            reader.at += 2;
            let name = reader.name()?;
            if name != top.name {
                return Err(fault(format!(
                    "`</{name}>` closes `<{}>` at byte {}",
                    top.name, reader.at
                )));
            }
            reader.skip_space();
            reader.expect(b'>', "`>` of an end tag")?;
            let Some(open) = stack.pop() else {
                return Err(fault("an end tag with no element open"));
            };
            let node = closed(open, lists)?;
            match stack.last_mut() {
                Some(parent) => parent.children.push((name, node)),
                None => content = Some(node),
            }
        } else if reader.is_at(b"<!") || reader.is_at(b"<?") {
            return Err(fault(format!(
                "a comment, CDATA section or processing instruction at byte {}",
                reader.at
            )));
        } else if reader.peek() == Some(b'<') {
            let StartTag {
                name,
                attributes,
                closes,
            } = reader.start_tag()?;
            if !attributes.is_empty() {
                return Err(fault(format!(
                    "element `{name}` below the root carries attributes"
                )));
            }
            if closes {
                top.children.push((name, node_text(b"")));
            } else {
                stack.push(Open {
                    name,
                    children: Vec::new(),
                    data: Vec::new(),
                });
            }
        } else {
            match reader.peek() {
                Some(byte) => {
                    top.data.push(byte);
                    reader.at += 1;
                }
                None => {
                    return Err(fault(format!(
                        "the document ends inside element `{}`",
                        top.name
                    )))
                }
            }
        }
    }
    reader.skip_space();
    if reader.peek().is_some() {
        return Err(fault(format!(
            "bytes after the root element, at byte {}",
            reader.at
        )));
    }
    match content {
        Some(content) => Ok(Document {
            root,
            attributes,
            content,
        }),
        None => Err(fault("no root element")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text_of(node: &Node) -> Option<&[u8]> {
        match node {
            Node::Text { bytes } => Some(bytes.bytes()),
            Node::Object { .. }
            | Node::Array { .. }
            | Node::Number { .. }
            | Node::Flag { .. }
            | Node::Null => None,
        }
    }

    #[test]
    fn an_element_is_text_or_an_object_and_a_named_child_is_a_list() {
        let document = read(
            b"<?xml version=\"1.0\"?>\n<r a=\"1 &amp; 2\"><x>one</x><i><k>&quot;q&#34;&#x22;</k></i><y/><i><k>b</k></i></r>\n",
            &[("r", "i")],
        )
        .expect("a document");
        assert_eq!(document.root, "r");
        assert_eq!(
            document.attributes,
            vec![("a".to_owned(), "1 & 2".to_owned())]
        );
        let Node::Object { members } = &document.content else {
            panic!("the root holds elements");
        };
        let keys: Vec<&[u8]> = members.iter().map(|m| m.key.bytes()).collect();
        assert_eq!(keys, vec![&b"x"[..], &b"i"[..], &b"y"[..]]);
        assert_eq!(text_of(&members[0].value), Some(&b"one"[..]));
        assert_eq!(text_of(&members[2].value), Some(&b""[..]));
        let Node::Array { items } = &members[1].value else {
            panic!("`i` under `r` is a list");
        };
        assert_eq!(items.len(), 2);
        let Node::Object { members: first } = &items[0] else {
            panic!("an item holds elements");
        };
        assert_eq!(text_of(&first[0].value), Some(&b"\"q\"\""[..]));
    }

    #[test]
    fn what_the_reader_does_not_read_is_refused() {
        for document in [
            &b"<r><!-- c --></r>"[..],
            b"<r><![CDATA[x]]></r>",
            b"<r><x a=\"1\"/></r>",
            b"<r>text<x/></r>",
            b"<r>&nbsp;</r>",
            b"<r><x></y></r>",
            b"<r>",
            b"<r/><r/>",
            b"",
        ] {
            assert!(
                read(document, &[]).is_err(),
                "{:?} was read",
                String::from_utf8_lossy(document)
            );
        }
    }
}
