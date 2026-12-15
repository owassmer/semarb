//! Writes the decoders of the binary schemas the declarations state (`"sbe_schemas"`): message
//! schemas of FIX Simple Binary Encoding (the 2016 schema format), read from the archived schema
//! files themselves.
//!
//! For each message the schema states, a view of one frame of it: its root block, with an
//! accessor for each field at the offset the schema lays it at; each repeating group, whose
//! entries are views of their own; and each field of variable-length data. Before a view exists,
//! the whole frame has been checked as the schema lays it out: the header names this schema and
//! its version, every block is at least as long as the schema states (a later version may write
//! more, which is passed over), every group holds the entries its header counts, every piece of
//! data holds the bytes its length states and is UTF-8 where the schema says so, and nothing
//! follows the last of them.
//!
//! Nothing a value means is read here. A field reads as its encoding writes it: an optional one
//! as none where it holds the null value its type states, a constant as the constant, an
//! enumeration as the number that encodes it (with the enumeration's valid values as a Rust enum
//! beside it), a floating-point number as its IEEE 754 bits, and a composite as a view of its own.
//! What a message states is the reader's that uses the view.

use std::collections::BTreeMap;
use std::fmt::Write as _;

/// One element of a schema document: its name, its attributes, its child elements and its text.
#[derive(Debug, Default)]
struct Element {
    name: String,
    attributes: Vec<(String, String)>,
    children: Vec<Element>,
    text: String,
}

impl Element {
    fn attribute(&self, name: &str) -> Option<&str> {
        self.attributes.iter().find(|(key, _)| key == name).map(|(_, value)| value.as_str())
    }

    fn required(&self, name: &str) -> Result<&str, String> {
        self.attribute(name).ok_or(format!("<{}> states no {name}", self.name))
    }
}

/// Whether `literal` is at `at` in `bytes`.
fn is_at(bytes: &[u8], at: usize, literal: &[u8]) -> bool {
    at.checked_add(literal.len()).and_then(|end| bytes.get(at..end)) == Some(literal)
}

/// The position just after the first `literal` at or after `from`.
fn past(bytes: &[u8], from: usize, literal: &[u8]) -> Result<usize, String> {
    (from..bytes.len())
        .find(|at| is_at(bytes, *at, literal))
        .map(|at| at + literal.len())
        .ok_or(format!("no {} closes what opens at byte {from}", String::from_utf8_lossy(literal)))
}

/// An attribute's value with XML's five predefined entities read.
fn unescape(text: &str) -> String {
    text.replace("&lt;", "<")
        .replace("&gt;", ">")
        .replace("&quot;", "\"")
        .replace("&apos;", "'")
        .replace("&amp;", "&")
}

fn is_space(byte: u8) -> bool {
    matches!(byte, b' ' | b'\t' | b'\r' | b'\n')
}

/// The schema document's element. A schema is elements, attributes and text, after an XML
/// declaration, with comments anywhere; nothing else of XML is read.
fn parse(xml: &str) -> Result<Element, String> {
    let bytes = xml.as_bytes();
    let text = |from: usize, to: usize| xml.get(from..to).ok_or(format!("bytes {from}..{to} are not text"));
    let mut open = vec![Element::default()];
    let mut i = 0;
    while i < bytes.len() {
        if is_at(bytes, i, b"<?") {
            i = past(bytes, i, b"?>")?;
            continue;
        }
        if is_at(bytes, i, b"<!--") {
            i = past(bytes, i, b"-->")?;
            continue;
        }
        if is_at(bytes, i, b"</") {
            let end = past(bytes, i, b">")?;
            let name = text(i + 2, end - 1)?.trim().to_owned();
            let element = open.pop().ok_or("a tag closes what never opened")?;
            if element.name != name {
                return Err(format!("<{}> is closed by </{name}>", element.name));
            }
            open.last_mut().ok_or("a tag closes the document")?.children.push(element);
            i = end;
            continue;
        }
        if bytes[i] == b'<' {
            let mut j = i + 1;
            while j < bytes.len() && !is_space(bytes[j]) && !matches!(bytes[j], b'/' | b'>') {
                j += 1;
            }
            let mut element = Element { name: text(i + 1, j)?.to_owned(), ..Element::default() };
            loop {
                while j < bytes.len() && is_space(bytes[j]) {
                    j += 1;
                }
                match bytes.get(j) {
                    Some(b'>') => {
                        open.push(element);
                        j += 1;
                        break;
                    }
                    Some(b'/') => {
                        if bytes.get(j + 1) != Some(&b'>') {
                            return Err(format!("<{}> has a stray /", element.name));
                        }
                        open.last_mut().ok_or("an element outside the document")?.children.push(element);
                        j += 2;
                        break;
                    }
                    Some(_) => {
                        let key_from = j;
                        while j < bytes.len() && bytes[j] != b'=' {
                            j += 1;
                        }
                        let key = text(key_from, j)?.trim().to_owned();
                        j += 1;
                        while j < bytes.len() && is_space(bytes[j]) {
                            j += 1;
                        }
                        let quote = *bytes.get(j).ok_or(format!("<{}> {key} states no value", element.name))?;
                        if !matches!(quote, b'"' | b'\'') {
                            return Err(format!("<{}> {key} is not quoted", element.name));
                        }
                        let value_from = j + 1;
                        let value_to = (value_from..bytes.len())
                            .find(|at| bytes[*at] == quote)
                            .ok_or(format!("<{}> {key} is not closed", element.name))?;
                        element.attributes.push((key, unescape(text(value_from, value_to)?)));
                        j = value_to + 1;
                    }
                    None => return Err(format!("<{}> is not closed", element.name)),
                }
            }
            i = j;
            continue;
        }
        let from = i;
        while i < bytes.len() && bytes[i] != b'<' {
            i += 1;
        }
        let stated = text(from, i)?;
        open.last_mut().ok_or("text outside the document")?.text.push_str(stated);
    }
    let mut document = open.pop().ok_or("no document")?;
    if !open.is_empty() {
        return Err("an element is never closed".into());
    }
    if document.children.len() != 1 {
        return Err("a schema document is one element".into());
    }
    document.children.pop().ok_or("a schema document is one element".into())
}

/// The primitive types of SBE.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Primitive {
    Char,
    Int8,
    Int16,
    Int32,
    Int64,
    Uint8,
    Uint16,
    Uint32,
    Uint64,
    Float,
    Double,
}

impl Primitive {
    fn named(name: &str) -> Option<Self> {
        Some(match name {
            "char" => Self::Char,
            "int8" => Self::Int8,
            "int16" => Self::Int16,
            "int32" => Self::Int32,
            "int64" => Self::Int64,
            "uint8" => Self::Uint8,
            "uint16" => Self::Uint16,
            "uint32" => Self::Uint32,
            "uint64" => Self::Uint64,
            "float" => Self::Float,
            "double" => Self::Double,
            _ => return None,
        })
    }

    fn size(self) -> usize {
        match self {
            Self::Char | Self::Int8 | Self::Uint8 => 1,
            Self::Int16 | Self::Uint16 => 2,
            Self::Int32 | Self::Uint32 | Self::Float => 4,
            Self::Int64 | Self::Uint64 | Self::Double => 8,
        }
    }

    /// The Rust type a value reads as: a floating-point number as its IEEE 754 bits.
    fn rust(self) -> &'static str {
        match self {
            Self::Char | Self::Uint8 => "u8",
            Self::Int8 => "i8",
            Self::Int16 => "i16",
            Self::Uint16 => "u16",
            Self::Int32 => "i32",
            Self::Uint32 | Self::Float => "u32",
            Self::Int64 => "i64",
            Self::Uint64 | Self::Double => "u64",
        }
    }

    fn is_float(self) -> bool {
        match self {
            Self::Float | Self::Double => true,
            Self::Char
            | Self::Int8
            | Self::Int16
            | Self::Int32
            | Self::Int64
            | Self::Uint8
            | Self::Uint16
            | Self::Uint32
            | Self::Uint64 => false,
        }
    }
}

/// Whether a value is always written, may hold its null value, or is a constant written nowhere.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Presence {
    Required,
    /// Optional, with its null value as written in the schema (the type's default where the
    /// schema states none).
    Optional(String),
    Constant(String),
}

/// A value of a primitive type, `length` of them where the schema states a fixed array.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Encoded {
    primitive: Primitive,
    length: usize,
    presence: Presence,
}

impl Encoded {
    fn size(&self) -> usize {
        match self.presence {
            Presence::Constant(_) => 0,
            Presence::Required | Presence::Optional(_) => self.primitive.size() * self.length,
        }
    }
}

/// A member of a composite: a type stated inline, or a reference to a named type.
#[derive(Clone, Debug)]
enum Member {
    Encoded(String, Encoded),
    Ref(String, String),
}

/// A named type of the schema.
#[derive(Clone, Debug)]
enum Type {
    Encoded(Encoded),
    Composite(Vec<Member>),
    Enum { encoding: Primitive, values: Vec<(String, String)> },
}

/// The null value SBE gives a primitive that states none, as a Rust literal.
fn default_null(primitive: Primitive) -> &'static str {
    match primitive {
        Primitive::Char | Primitive::Uint8 => "u8::MAX",
        Primitive::Int8 => "i8::MIN",
        Primitive::Int16 => "i16::MIN",
        Primitive::Uint16 => "u16::MAX",
        Primitive::Int32 => "i32::MIN",
        Primitive::Uint32 => "u32::MAX",
        Primitive::Int64 => "i64::MIN",
        Primitive::Uint64 => "u64::MAX",
        // A floating-point null is NaN, which is many bit patterns: it reads as bits, and the
        // reader that uses it says which it takes for none.
        Primitive::Float | Primitive::Double => "",
    }
}

/// A value of `primitive` as the schema writes it, as a Rust literal of its type.
fn literal(primitive: Primitive, written: &str) -> Result<String, String> {
    let written = written.trim();
    let bad = || format!("{written:?} is no {}", primitive.rust());
    let rust = primitive.rust();
    match primitive {
        Primitive::Char => match written.as_bytes() {
            [byte] => Ok(format!("{byte}u8")),
            _ => written.parse::<u8>().map(|value| format!("{value}u8")).map_err(|_| bad()),
        },
        Primitive::Int8 | Primitive::Int16 | Primitive::Int32 | Primitive::Int64 => {
            let value = written.parse::<i64>().map_err(|_| bad())?;
            // A type's least value is no literal (its magnitude is past the type's greatest).
            let least = match primitive {
                Primitive::Int8 => i64::from(i8::MIN),
                Primitive::Int16 => i64::from(i16::MIN),
                Primitive::Int32 => i64::from(i32::MIN),
                Primitive::Int64
                | Primitive::Char
                | Primitive::Uint8
                | Primitive::Uint16
                | Primitive::Uint32
                | Primitive::Uint64
                | Primitive::Float
                | Primitive::Double => i64::MIN,
            };
            if value == least {
                return Ok(format!("{rust}::MIN"));
            }
            Ok(format!("{value}{rust}"))
        }
        Primitive::Uint8 | Primitive::Uint16 | Primitive::Uint32 | Primitive::Uint64 => {
            let value = written.parse::<u64>().map_err(|_| bad())?;
            Ok(format!("{value}{rust}"))
        }
        Primitive::Float | Primitive::Double => Err(format!("{written:?}: a floating-point value is read as its bits, never as a literal")),
    }
}

/// A `<type>` element as an encoded value; `presence` overrides the element's own where a field
/// states it.
fn encoded(element: &Element) -> Result<Encoded, String> {
    let primitive_name = element.required("primitiveType")?;
    let primitive = Primitive::named(primitive_name).ok_or(format!("no primitive type {primitive_name:?}"))?;
    let length = match element.attribute("length") {
        None => 1,
        Some(length) => length.parse::<usize>().map_err(|_| format!("length {length:?}"))?,
    };
    let presence = match element.attribute("presence") {
        None | Some("required") => Presence::Required,
        Some("optional") => Presence::Optional(element.attribute("nullValue").map(str::to_owned).into_iter().collect()),
        Some("constant") => Presence::Constant(element.text.trim().to_owned()),
        Some(other) => return Err(format!("presence {other:?}")),
    };
    Ok(Encoded { primitive, length, presence })
}

/// A field of a block: its name, its type, and whether the field itself states it optional.
#[derive(Clone, Debug)]
struct Field {
    name: String,
    type_name: String,
    optional: bool,
}

/// A block of a message or of a group's entry: its fields, then its groups, then its data.
#[derive(Clone, Debug, Default)]
struct Body {
    fields: Vec<Field>,
    groups: Vec<Group>,
    data: Vec<String>,
}

#[derive(Clone, Debug)]
struct Group {
    name: String,
    block_length: Option<usize>,
    body: Body,
}

#[derive(Clone, Debug)]
struct Message {
    name: String,
    id: u16,
    block_length: usize,
    body: Body,
}

fn body(element: &Element) -> Result<Body, String> {
    let mut body = Body::default();
    for child in &element.children {
        match child.name.as_str() {
            "field" => {
                if !body.groups.is_empty() || !body.data.is_empty() {
                    return Err(format!("field {:?} follows a group or data", child.attribute("name")));
                }
                let optional = match child.attribute("presence") {
                    None | Some("required") => false,
                    Some("optional") => true,
                    Some(other) => return Err(format!("field presence {other:?}")),
                };
                body.fields.push(Field {
                    name: child.required("name")?.to_owned(),
                    type_name: child.required("type")?.to_owned(),
                    optional,
                });
            }
            "group" => {
                if !body.data.is_empty() {
                    return Err(format!("group {:?} follows data", child.attribute("name")));
                }
                if child.attribute("dimensionType").is_some_and(|dimension| dimension != "groupSizeEncoding") {
                    return Err("a group's dimension is groupSizeEncoding".into());
                }
                let block_length = match child.attribute("blockLength") {
                    None => None,
                    Some(stated) => Some(stated.parse::<usize>().map_err(|_| format!("blockLength {stated:?}"))?),
                };
                body.groups.push(Group { name: child.required("name")?.to_owned(), block_length, body: body_of_group(child)? });
            }
            "data" => {
                if child.required("type")? != "utf8Data" {
                    return Err(format!("data {:?} is not utf8Data", child.attribute("name")));
                }
                body.data.push(child.required("name")?.to_owned());
            }
            other => return Err(format!("a block holds no <{other}>")),
        }
    }
    Ok(body)
}

fn body_of_group(element: &Element) -> Result<Body, String> {
    body(element)
}

/// A schema: its identity, its named types and its messages.
struct Schema {
    package: String,
    id: u16,
    version: u16,
    types: BTreeMap<String, Type>,
    messages: Vec<Message>,
}

fn schema(xml: &str) -> Result<Schema, String> {
    let root = parse(xml)?;
    if root.name != "sbe:messageSchema" {
        return Err(format!("the document is <{}>, no sbe:messageSchema", root.name));
    }
    if root.attribute("byteOrder").is_some_and(|order| order != "littleEndian") {
        return Err("only a little-endian schema is read".into());
    }
    let number = |name: &str| -> Result<u16, String> {
        let stated = root.required(name)?;
        stated.parse::<u16>().map_err(|_| format!("{name} {stated:?}"))
    };
    let mut types = BTreeMap::new();
    let mut messages = Vec::new();
    for child in &root.children {
        match child.name.as_str() {
            "types" => {
                for stated in &child.children {
                    let name = stated.required("name")?.to_owned();
                    let declared = match stated.name.as_str() {
                        "type" => Type::Encoded(encoded(stated)?),
                        "composite" => {
                            let mut members = Vec::new();
                            for member in &stated.children {
                                let member_name = member.required("name")?.to_owned();
                                members.push(match member.name.as_str() {
                                    "type" => Member::Encoded(member_name, encoded(member)?),
                                    "ref" => Member::Ref(member_name, member.required("type")?.to_owned()),
                                    other => return Err(format!("composite {name:?} holds a <{other}>")),
                                });
                            }
                            Type::Composite(members)
                        }
                        "enum" => {
                            let encoding_name = stated.required("encodingType")?;
                            let encoding = Primitive::named(encoding_name).ok_or(format!("enum {name:?} encoding {encoding_name:?}"))?;
                            let mut values = Vec::new();
                            for value in &stated.children {
                                if value.name != "validValue" {
                                    return Err(format!("enum {name:?} holds a <{}>", value.name));
                                }
                                values.push((value.required("name")?.to_owned(), value.text.trim().to_owned()));
                            }
                            Type::Enum { encoding, values }
                        }
                        other => return Err(format!("no named type is a <{other}>")),
                    };
                    if types.insert(name.clone(), declared).is_some() {
                        return Err(format!("type {name:?} is stated twice"));
                    }
                }
            }
            "sbe:message" => {
                let stated = child.required("id")?;
                let block = child.required("blockLength")?;
                messages.push(Message {
                    name: child.required("name")?.to_owned(),
                    id: stated.parse::<u16>().map_err(|_| format!("message id {stated:?}"))?,
                    block_length: block.parse::<usize>().map_err(|_| format!("message blockLength {block:?}"))?,
                    body: body(child)?,
                });
            }
            other => return Err(format!("a schema holds no <{other}>")),
        }
    }
    Ok(Schema {
        package: root.required("package")?.to_owned(),
        id: number("id")?,
        version: number("version")?,
        types,
        messages,
    })
}

/// A name as a Rust identifier in snake case: `priceCenticents` as `price_centicents`.
fn snake(name: &str) -> String {
    let mut out = String::new();
    for (i, c) in name.chars().enumerate() {
        if c.is_ascii_uppercase() {
            if i > 0 {
                out.push('_');
            }
            out.push(c.to_ascii_lowercase());
        } else if c.is_ascii_alphanumeric() {
            out.push(c);
        } else {
            out.push('_');
        }
    }
    match out.as_str() {
        "type" | "match" | "ref" | "box" | "move" | "self" | "super" | "crate" | "loop" | "fn" | "impl" | "trait" | "struct" | "enum" | "use" | "mod" | "where" | "in" | "as" | "for" => format!("{out}_"),
        _ => out,
    }
}

/// A name as a Rust type name: `rfqTimestamp` as `RfqTimestamp`.
fn camel(name: &str) -> String {
    let mut out = String::new();
    let mut upper = true;
    for c in name.chars() {
        if c.is_ascii_alphanumeric() {
            out.push(if upper { c.to_ascii_uppercase() } else { c });
            upper = false;
        } else {
            upper = true;
        }
    }
    out
}

impl Schema {
    fn size_of(&self, name: &str) -> Result<usize, String> {
        if let Some(primitive) = Primitive::named(name) {
            return Ok(primitive.size());
        }
        match self.types.get(name).ok_or(format!("no type {name:?}"))? {
            Type::Encoded(encoded) => Ok(encoded.size()),
            Type::Enum { encoding, .. } => Ok(encoding.size()),
            Type::Composite(members) => {
                let mut size = 0;
                for member in members {
                    size += match member {
                        Member::Encoded(_, encoded) => encoded.size(),
                        Member::Ref(_, type_name) => self.size_of(type_name)?,
                    };
                }
                Ok(size)
            }
        }
    }

    fn block_size(&self, fields: &[Field]) -> Result<usize, String> {
        let mut size = 0;
        for field in fields {
            size += self.size_of(&field.type_name)?;
        }
        Ok(size)
    }

    /// The accessor of a value at `offset` of the view's bytes `self.b`.
    fn accessor(&self, out: &mut String, name: &str, type_name: &str, optional: bool, offset: usize) -> Result<(), String> {
        let function = snake(name);
        let read = |primitive: Primitive| -> String {
            match primitive.size() {
                1 => format!("{}::from_le_bytes([self.b[{offset}]])", primitive.rust()),
                size => format!("{}::from_le_bytes(super::le::<{size}>(self.b, {offset}))", primitive.rust()),
            }
        };
        if let Some(primitive) = Primitive::named(type_name) {
            let encoded = Encoded {
                primitive,
                length: 1,
                presence: if optional { Presence::Optional(String::new()) } else { Presence::Required },
            };
            return self.encoded_accessor(out, &function, name, &encoded, offset);
        }
        match self.types.get(type_name).ok_or(format!("field {name:?} is of no type {type_name:?}"))? {
            Type::Encoded(encoded) => {
                let mut encoded = encoded.clone();
                if optional && encoded.presence == Presence::Required {
                    encoded.presence = Presence::Optional(String::new());
                }
                self.encoded_accessor(out, &function, name, &encoded, offset)
            }
            Type::Enum { encoding, .. } => {
                let _ = writeln!(out, "    /// `{name}`, the number that encodes its `{type_name}`{}.", if optional { " (optional)" } else { "" });
                let _ = writeln!(out, "    pub fn {function}(&self) -> {} {{", encoding.rust());
                let _ = writeln!(out, "        {}", read(*encoding));
                let _ = writeln!(out, "    }}");
                Ok(())
            }
            Type::Composite(_) => {
                let size = self.size_of(type_name)?;
                let _ = writeln!(out, "    /// `{name}`, a `{type_name}`.");
                let _ = writeln!(out, "    pub fn {function}(&self) -> {}<'a> {{", camel(type_name));
                let _ = writeln!(out, "        {} {{ b: &self.b[{offset}..{}] }}", camel(type_name), offset + size);
                let _ = writeln!(out, "    }}");
                Ok(())
            }
        }
    }

    fn encoded_accessor(&self, out: &mut String, function: &str, name: &str, encoded: &Encoded, offset: usize) -> Result<(), String> {
        let primitive = encoded.primitive;
        let rust = primitive.rust();
        if encoded.length > 1 {
            if primitive.size() != 1 {
                return Err(format!("{name:?}: only a byte array is read as an array"));
            }
            let length = encoded.length;
            let _ = writeln!(out, "    /// `{name}`, its {length} bytes.");
            let _ = writeln!(out, "    pub fn {function}(&self) -> [u8; {length}] {{");
            let _ = writeln!(out, "        super::le::<{length}>(self.b, {offset})");
            let _ = writeln!(out, "    }}");
            return Ok(());
        }
        if encoded.length == 0 {
            return Err(format!("{name:?}: a field of no length"));
        }
        let read = match primitive.size() {
            1 => format!("{rust}::from_le_bytes([self.b[{offset}]])"),
            size => format!("{rust}::from_le_bytes(super::le::<{size}>(self.b, {offset}))"),
        };
        match &encoded.presence {
            Presence::Constant(value) => {
                let _ = writeln!(out, "    /// `{name}`, the constant the schema states.");
                let _ = writeln!(out, "    pub fn {function}(&self) -> {rust} {{");
                let _ = writeln!(out, "        {}", literal(primitive, value)?);
                let _ = writeln!(out, "    }}");
            }
            Presence::Required => {
                let what = if primitive.is_float() { ", as its IEEE 754 bits" } else { "" };
                let _ = writeln!(out, "    /// `{name}`{what}.");
                let _ = writeln!(out, "    pub fn {function}(&self) -> {rust} {{");
                let _ = writeln!(out, "        {read}");
                let _ = writeln!(out, "    }}");
            }
            Presence::Optional(null) => {
                if primitive.is_float() {
                    // NaN is many bit patterns: the bits are the value, and the reader says which
                    // it takes for none.
                    let _ = writeln!(out, "    /// `{name}`, optional, as its IEEE 754 bits (none is NaN).");
                    let _ = writeln!(out, "    pub fn {function}(&self) -> {rust} {{");
                    let _ = writeln!(out, "        {read}");
                    let _ = writeln!(out, "    }}");
                    return Ok(());
                }
                let null = if null.is_empty() { default_null(primitive).to_owned() } else { literal(primitive, null)? };
                let _ = writeln!(out, "    /// `{name}`, none where it holds its null value.");
                let _ = writeln!(out, "    pub fn {function}(&self) -> Option<{rust}> {{");
                let _ = writeln!(out, "        let value = {read};");
                let _ = writeln!(out, "        if value == {null} {{");
                let _ = writeln!(out, "            None");
                let _ = writeln!(out, "        }} else {{");
                let _ = writeln!(out, "            Some(value)");
                let _ = writeln!(out, "        }}");
                let _ = writeln!(out, "    }}");
            }
        }
        Ok(())
    }

    /// A composite type's view.
    fn composite(&self, out: &mut String, name: &str, members: &[Member]) -> Result<(), String> {
        let rust = camel(name);
        let _ = writeln!(out, "\n/// The composite `{name}`.");
        let _ = writeln!(out, "#[derive(Clone, Copy, Debug)]");
        let _ = writeln!(out, "pub struct {rust}<'a> {{");
        let _ = writeln!(out, "    b: &'a [u8],");
        let _ = writeln!(out, "}}");
        let _ = writeln!(out, "\nimpl<'a> {rust}<'a> {{");
        let mut offset = 0;
        for member in members {
            match member {
                Member::Encoded(member_name, encoded) => {
                    self.encoded_accessor(out, &snake(member_name), member_name, encoded, offset)?;
                    offset += encoded.size();
                }
                Member::Ref(member_name, type_name) => {
                    self.accessor(out, member_name, type_name, false, offset)?;
                    offset += self.size_of(type_name)?;
                }
            }
        }
        let _ = writeln!(out, "    /// The composite's bytes.");
        let _ = writeln!(out, "    pub fn bytes(&self) -> &'a [u8] {{");
        let _ = writeln!(out, "        self.b");
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out, "}}");
        Ok(())
    }

    /// Whether a group's entries are each one block alone, so that they lie a stride apart.
    fn flat(group: &Group) -> bool {
        group.body.groups.is_empty() && group.body.data.is_empty()
    }

    /// The view of a block (a message's root, or a group's entry) named `rust`, with its fields,
    /// groups and data, and the reading of it.
    fn block(&self, out: &mut String, rust: &str, title: &str, minimum: usize, body: &Body) -> Result<(), String> {
        let computed = self.block_size(&body.fields)?;
        if computed > minimum {
            return Err(format!("{title}: its fields take {computed} bytes, more than the block's {minimum}"));
        }
        // The views of its groups' entries first, each a type of its own.
        for group in &body.groups {
            let entry = format!("{rust}{}", camel(&group.name));
            let group_minimum = match group.block_length {
                Some(stated) => stated,
                None => self.block_size(&group.body.fields)?,
            };
            self.block(out, &entry, &format!("{title} {}", group.name), group_minimum, &group.body)?;
        }
        let _ = writeln!(out, "\n/// {title}: a block of at least {minimum} bytes{}.", if body.groups.is_empty() && body.data.is_empty() { "" } else { ", then its groups and data" });
        let _ = writeln!(out, "#[derive(Clone, Copy, Debug)]");
        let _ = writeln!(out, "pub struct {rust}<'a> {{");
        let _ = writeln!(out, "    b: &'a [u8],");
        for group in &body.groups {
            let kind = if Self::flat(group) { "super::Flat<'a>" } else { "super::Deep<'a>" };
            let _ = writeln!(out, "    {}: {kind},", snake(&group.name));
        }
        for data in &body.data {
            let _ = writeln!(out, "    {}: &'a str,", snake(data));
        }
        let _ = writeln!(out, "}}");
        let _ = writeln!(out, "\nimpl<'a> {rust}<'a> {{");
        let _ = writeln!(out, "    /// The fewest bytes of the block the schema lays out.");
        let _ = writeln!(out, "    pub const BLOCK_LENGTH: usize = {minimum};");
        let _ = writeln!(out, "\n    /// Read one {title} from `r`, its block `stated` bytes long as written.");
        let binding = if body.groups.is_empty() && body.data.is_empty() { "_r" } else { "r" };
        let _ = writeln!(out, "    pub fn read({binding}: &mut super::Reader<'a>, b: &'a [u8]) -> Result<Self, super::Refusal> {{");
        for group in &body.groups {
            let entry = format!("{rust}{}", camel(&group.name));
            let group_minimum = match group.block_length {
                Some(stated) => stated,
                None => self.block_size(&group.body.fields)?,
            };
            let what = format!("{title} {}", group.name);
            if Self::flat(group) {
                let _ = writeln!(out, "        let {} = r.flat({group_minimum}, {:?})?;", snake(&group.name), what);
            } else {
                let _ = writeln!(out, "        let {} = r.deep({group_minimum}, {:?}, |r, b| {entry}::read(r, b).map(|_| ()))?;", snake(&group.name), what);
            }
        }
        for data in &body.data {
            let _ = writeln!(out, "        let {} = r.data({:?})?;", snake(data), format!("{title} {data}"));
        }
        let members: Vec<String> = std::iter::once("b".to_owned())
            .chain(body.groups.iter().map(|group| snake(&group.name)))
            .chain(body.data.iter().map(|data| snake(data)))
            .collect();
        let _ = writeln!(out, "        Ok(Self {{ {} }})", members.join(", "));
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out, "    /// The block's bytes as the frame writes them: a later version of the schema may write");
        let _ = writeln!(out, "    /// more than this one lays out.");
        let _ = writeln!(out, "    pub fn block(&self) -> &'a [u8] {{");
        let _ = writeln!(out, "        self.b");
        let _ = writeln!(out, "    }}");
        let mut offset = 0;
        for field in &body.fields {
            self.accessor(out, &field.name, &field.type_name, field.optional, offset)?;
            offset += self.size_of(&field.type_name)?;
        }
        for group in &body.groups {
            let entry = format!("{rust}{}", camel(&group.name));
            let function = snake(&group.name);
            let _ = writeln!(out, "    /// How many entries `{}` holds.", group.name);
            let _ = writeln!(out, "    pub fn {function}_count(&self) -> usize {{");
            let _ = writeln!(out, "        self.{function}.count()");
            let _ = writeln!(out, "    }}");
            if Self::flat(group) {
                let _ = writeln!(out, "    /// The entries of `{}`, in order.", group.name);
                let _ = writeln!(out, "    pub fn {function}(&self) -> impl Iterator<Item = {entry}<'a>> + use<'a> {{");
                let _ = writeln!(out, "        self.{function}.entries().map(|b| {entry} {{ b }})");
                let _ = writeln!(out, "    }}");
            } else {
                let _ = writeln!(out, "    /// The entries of `{}`, in order, each read as the whole frame was.", group.name);
                let _ = writeln!(out, "    pub fn {function}(&self) -> super::DeepEntries<'a, {entry}<'a>> {{");
                let _ = writeln!(out, "        self.{function}.entries({entry}::read)");
                let _ = writeln!(out, "    }}");
            }
        }
        for data in &body.data {
            let function = snake(data);
            let _ = writeln!(out, "    /// `{data}`, its UTF-8 text.");
            let _ = writeln!(out, "    pub fn {function}(&self) -> &'a str {{");
            let _ = writeln!(out, "        self.{function}");
            let _ = writeln!(out, "    }}");
        }
        let _ = writeln!(out, "}}");
        Ok(())
    }

    fn generate(&self, module: &str, file: &str) -> Result<String, String> {
        let mut out = String::new();
        let _ = writeln!(out, "\n/// `{}`, schema {} version {}, from `{file}`.", self.package, self.id, self.version);
        let _ = writeln!(out, "pub mod {module} {{");
        let _ = writeln!(out, "    use super::{{Reader, Refusal}};");
        let mut body = String::new();
        let _ = writeln!(body, "\n/// The schema's id, as each frame's header states it.");
        let _ = writeln!(body, "pub const SCHEMA_ID: u16 = {};", self.id);
        let _ = writeln!(body, "/// The schema's version, as each frame's header states it.");
        let _ = writeln!(body, "pub const VERSION: u16 = {};", self.version);
        for (name, declared) in &self.types {
            match declared {
                Type::Enum { encoding, values } => {
                    let rust = camel(name);
                    let _ = writeln!(body, "\n/// The enumeration `{name}`.");
                    let _ = writeln!(body, "#[derive(Clone, Copy, Debug, PartialEq, Eq)]");
                    let _ = writeln!(body, "pub enum {rust} {{");
                    for (value, _) in values {
                        let _ = writeln!(body, "    {},", camel(value));
                    }
                    let _ = writeln!(body, "}}");
                    let _ = writeln!(body, "\nimpl {rust} {{");
                    let _ = writeln!(body, "    /// The value a number encodes, where it is one of the valid values.");
                    let _ = writeln!(body, "    pub fn of(raw: {}) -> Option<Self> {{", encoding.rust());
                    let _ = writeln!(body, "        match raw {{");
                    for (value, encoded) in values {
                        let _ = writeln!(body, "            {} => Some(Self::{}),", literal(*encoding, encoded)?, camel(value));
                    }
                    let _ = writeln!(body, "            _ => None,");
                    let _ = writeln!(body, "        }}");
                    let _ = writeln!(body, "    }}");
                    let _ = writeln!(body, "}}");
                }
                // The framing composites are read by the reader itself.
                Type::Composite(_) if matches!(name.as_str(), "messageHeader" | "groupSizeEncoding" | "utf8Data") => {}
                Type::Composite(members) => self.composite(&mut body, name, members)?,
                Type::Encoded(_) => {}
            }
        }
        for message in &self.messages {
            let title = format!("`{}` (template {})", message.name, message.id);
            let rust = camel(&message.name);
            self.block(&mut body, &rust, &title, message.block_length, &message.body)?;
            let _ = writeln!(body, "\nimpl {rust}<'_> {{");
            let _ = writeln!(body, "    /// The template id a frame's header names this message by.");
            let _ = writeln!(body, "    pub const TEMPLATE: u16 = {};", message.id);
            let _ = writeln!(body, "}}");
        }
        let _ = writeln!(body, "\n/// One frame of the schema, as the message its header names.");
        let _ = writeln!(body, "#[derive(Clone, Copy, Debug)]");
        let _ = writeln!(body, "pub enum Message<'a> {{");
        for message in &self.messages {
            let _ = writeln!(body, "    {}({}<'a>),", camel(&message.name), camel(&message.name));
        }
        let _ = writeln!(body, "}}");
        let _ = writeln!(body, "\n/// Read one frame: its header, then the message the header names, checked whole as the");
        let _ = writeln!(body, "/// schema lays it out.");
        let _ = writeln!(body, "pub fn decode(payload: &[u8]) -> Result<Message<'_>, Refusal> {{");
        let _ = writeln!(body, "    let mut r = Reader::new(payload);");
        let _ = writeln!(body, "    let (block_length, template, schema, version) = r.header()?;");
        let _ = writeln!(body, "    if schema != SCHEMA_ID || version != VERSION {{");
        let _ = writeln!(body, "        return Err(Refusal::Schema {{ schema, version }});");
        let _ = writeln!(body, "    }}");
        let _ = writeln!(body, "    let message = match template {{");
        for message in &self.messages {
            let rust = camel(&message.name);
            let _ = writeln!(body, "        {} => {{", message.id);
            let _ = writeln!(body, "            let b = r.block(block_length, {rust}::BLOCK_LENGTH, {:?})?;", message.name);
            let _ = writeln!(body, "            Message::{rust}({rust}::read(&mut r, b)?)");
            let _ = writeln!(body, "        }}");
        }
        let _ = writeln!(body, "        other => return Err(Refusal::Template(other)),");
        let _ = writeln!(body, "    }};");
        let _ = writeln!(body, "    r.end()?;");
        let _ = writeln!(body, "    Ok(message)");
        let _ = writeln!(body, "}}");
        for line in body.lines() {
            if line.is_empty() {
                out.push('\n');
            } else {
                let _ = writeln!(out, "    {line}");
            }
        }
        let _ = writeln!(out, "}}");
        Ok(out)
    }
}

/// The decoders of every binary schema `sources` state, each a module named by its package, and
/// the files they were written from.
pub fn generate(sources: &[(String, serde_json::Value)], evidence: &std::path::Path) -> Result<(String, Vec<std::path::PathBuf>), String> {
    let mut out = String::from("// Written by build.rs from the SBE schemas rows/sources states. Not edited.\n");
    let mut read = Vec::new();
    let mut modules = std::collections::BTreeSet::new();
    for (file, doc) in sources {
        let Some(stated) = doc.get("sbe_schemas") else {
            continue;
        };
        let within = |why: String| format!("{file}: sbe_schemas: {why}");
        for schema_stated in stated.as_array().ok_or(within("not a list".into()))? {
            let text = |key: &str| {
                schema_stated
                    .get(key)
                    .and_then(serde_json::Value::as_str)
                    .filter(|text| !text.is_empty())
                    .ok_or(within(format!("states no {key}")))
            };
            let (package, path) = (text("package")?, text("file")?);
            let _ = (text("doc_key")?, text("sha256")?);
            let full = evidence.join(path);
            let xml = std::fs::read_to_string(&full).map_err(|e| within(format!("{}: {e}", full.display())))?;
            let schema = schema(&xml).map_err(|why| within(format!("{path}: {why}")))?;
            if schema.package != package {
                return Err(within(format!("{path} is the schema of {:?}, not {package:?}", schema.package)));
            }
            let module = snake(&package.replace('.', "_"));
            if !modules.insert(module.clone()) {
                return Err(within(format!("{package:?} is stated twice")));
            }
            out.push_str(&schema.generate(&module, path).map_err(|why| within(format!("{path}: {why}")))?);
            read.push(full);
        }
    }
    Ok((out, read))
}
