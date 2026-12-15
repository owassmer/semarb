//! A JSON text with the place of every value in its bytes.
//!
//! A reader that cites what it read needs each token's byte range in the payload as recorded,
//! which a parsed tree does not keep. [`Doc::scan`] reads a payload once, checks it against the
//! whole grammar of RFC 8259, and keeps one entry per value: its kind, its bytes, its member
//! name where it has one, and where its last descendant ends. Nothing is copied out of the
//! payload and no number is converted; a caller reads the tokens it wants from their bytes.
//!
//! An object that states one member name twice is refused: which of the two the writer meant
//! is not something a reader can know.

use std::borrow::Cow;

/// What a JSON value is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Object,
    Array,
    String,
    Number,
    Flag(bool),
    Null,
}

/// Why a payload is not one JSON text, and the byte it was found at.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refusal {
    pub at: usize,
    pub why: &'static str,
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} at byte {}", self.why, self.at)
    }
}

fn refuse<T>(at: usize, why: &'static str) -> Result<T, Refusal> {
    Err(Refusal { at, why })
}

#[derive(Clone, Copy, Debug)]
struct Node {
    kind: Kind,
    /// The value's bytes: a string's without its quotes, any other value's whole.
    start: usize,
    stop: usize,
    /// The member name's bytes without its quotes, where the value is a member of an object.
    name: Option<(usize, usize)>,
    /// One past the value's last descendant.
    next: usize,
    /// A string holding an escape, whose text is therefore not its bytes.
    escaped: bool,
    /// The same, of the member name.
    name_escaped: bool,
}

/// One scanned JSON text.
#[derive(Clone, Debug)]
pub struct Doc<'a> {
    text: &'a str,
    nodes: Vec<Node>,
    /// The scan's other buffers, kept for [`Doc::into_buffers`].
    open: Vec<usize>,
    names: Vec<(usize, usize)>,
}

/// The buffers a scan fills, so a reader that scans payload after payload allocates them once.
#[derive(Debug, Default)]
pub struct Buffers {
    nodes: Vec<Node>,
    open: Vec<usize>,
    names: Vec<(usize, usize)>,
}

/// One value of a scanned text.
#[derive(Clone, Copy, Debug)]
pub struct Value<'d> {
    doc: &'d Doc<'d>,
    at: usize,
}

/// The members of an object or the elements of an array, in the order written.
#[derive(Clone, Debug)]
pub struct Children<'d> {
    doc: &'d Doc<'d>,
    at: usize,
    end: usize,
}

impl<'d> Iterator for Children<'d> {
    type Item = Value<'d>;

    fn next(&mut self) -> Option<Value<'d>> {
        if self.at >= self.end {
            return None;
        }
        let value = Value { doc: self.doc, at: self.at };
        self.at = self.doc.nodes[self.at].next;
        Some(value)
    }
}

fn skip(bytes: &[u8], mut i: usize) -> usize {
    while let Some(b' ' | b'\t' | b'\n' | b'\r') = bytes.get(i) {
        i += 1;
    }
    i
}

fn hex4(bytes: &[u8], i: usize) -> Option<u32> {
    let mut value = 0u32;
    for k in 0..4 {
        let digit = match *bytes.get(i + k)? {
            b @ b'0'..=b'9' => b - b'0',
            b @ b'a'..=b'f' => b - b'a' + 10,
            b @ b'A'..=b'F' => b - b'A' + 10,
            _ => return None,
        };
        value = (value << 4) | u32::from(digit);
    }
    Some(value)
}

/// A string whose opening quote is at `open`: the place of its closing quote and whether it
/// holds an escape.
fn string(bytes: &[u8], open: usize) -> Result<(usize, bool), Refusal> {
    let mut i = open + 1;
    let mut escaped = false;
    loop {
        match bytes.get(i) {
            None => return refuse(i, "unterminated string"),
            Some(b'"') => return Ok((i, escaped)),
            Some(b'\\') => {
                escaped = true;
                match bytes.get(i + 1) {
                    Some(b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't') => i += 2,
                    Some(b'u') => {
                        let Some(unit) = hex4(bytes, i + 2) else {
                            return refuse(i, "invalid \\u escape");
                        };
                        match unit {
                            0xD800..=0xDBFF => {
                                let low = (bytes.get(i + 6) == Some(&b'\\')
                                    && bytes.get(i + 7) == Some(&b'u'))
                                .then(|| hex4(bytes, i + 8))
                                .flatten();
                                match low {
                                    Some(0xDC00..=0xDFFF) => i += 12,
                                    Some(_) | None => {
                                        return refuse(i, "unpaired surrogate in \\u escape")
                                    }
                                }
                            }
                            0xDC00..=0xDFFF => {
                                return refuse(i, "unpaired surrogate in \\u escape")
                            }
                            _ => i += 6,
                        }
                    }
                    Some(_) | None => return refuse(i, "invalid escape"),
                }
            }
            Some(0x00..=0x1F) => return refuse(i, "control character in string"),
            Some(_) => i += 1,
        }
    }
}

/// A number whose first byte is at `start`: one past its last byte.
fn number(bytes: &[u8], start: usize) -> Result<usize, Refusal> {
    let digits = |mut i: usize| {
        let from = i;
        while let Some(b'0'..=b'9') = bytes.get(i) {
            i += 1;
        }
        (i, i > from)
    };
    let mut i = start;
    if bytes.get(i) == Some(&b'-') {
        i += 1;
    }
    match bytes.get(i) {
        Some(b'0') => i += 1,
        Some(b'1'..=b'9') => i = digits(i).0,
        Some(_) | None => return refuse(i, "invalid number"),
    }
    if bytes.get(i) == Some(&b'.') {
        let (after, any) = digits(i + 1);
        if !any {
            return refuse(i, "invalid number");
        }
        i = after;
    }
    if let Some(b'e' | b'E') = bytes.get(i) {
        let mut j = i + 1;
        if let Some(b'+' | b'-') = bytes.get(j) {
            j += 1;
        }
        let (after, any) = digits(j);
        if !any {
            return refuse(i, "invalid number");
        }
        i = after;
    }
    Ok(i)
}

/// The text a string's bytes spell, its escapes resolved. `None` where `raw` holds an escape
/// [`string`] would have refused.
fn unescape(raw: &str) -> Option<String> {
    let bytes = raw.as_bytes();
    let mut out = String::with_capacity(raw.len());
    let mut i = 0;
    let mut plain = 0;
    while i < bytes.len() {
        if bytes[i] != b'\\' {
            i += 1;
            continue;
        }
        out.push_str(&raw[plain..i]);
        let (ch, len) = match *bytes.get(i + 1)? {
            b'b' => ('\u{8}', 2),
            b'f' => ('\u{c}', 2),
            b'n' => ('\n', 2),
            b'r' => ('\r', 2),
            b't' => ('\t', 2),
            b'u' => {
                let unit = hex4(bytes, i + 2)?;
                match unit {
                    0xD800..=0xDBFF => {
                        let low = hex4(bytes, i + 8)?;
                        let scalar = 0x10000 + ((unit - 0xD800) << 10) + (low & 0x3FF);
                        (char::from_u32(scalar)?, 12)
                    }
                    _ => (char::from_u32(unit)?, 6),
                }
            }
            b @ (b'"' | b'\\' | b'/') => (char::from(b), 2),
            _ => return None,
        };
        out.push(ch);
        i += len;
        plain = i;
    }
    out.push_str(&raw[plain..]);
    Some(out)
}

/// Scan `bytes` into `nodes`, one per value, using `open` and `names` as the scan's working
/// stacks.
fn fill(bytes: &[u8], nodes: &mut Vec<Node>, open: &mut Vec<usize>, names: &mut Vec<(usize, usize)>) -> Result<(), Refusal> {
    let mut pending: Option<(usize, usize, bool)> = None;
    let mut i = skip(bytes, 0);
    let name = |bytes: &[u8], i: &mut usize| -> Result<(usize, usize, bool), Refusal> {
        if bytes.get(*i) != Some(&b'"') {
            return refuse(*i, "expected a member name");
        }
        let (close, escaped) = string(bytes, *i)?;
        let stated = (*i + 1, close, escaped);
        *i = skip(bytes, close + 1);
        if bytes.get(*i) != Some(&b':') {
            return refuse(*i, "expected ':' after a member name");
        }
        *i = skip(bytes, *i + 1);
        Ok(stated)
    };
    'value: loop {
        let named = pending.take();
        let at = nodes.len();
        let mut push = |kind: Kind, start: usize, stop: usize, escaped: bool| {
            nodes.push(Node {
                kind,
                start,
                stop,
                name: named.map(|(a, b, _)| (a, b)),
                next: at + 1,
                escaped,
                name_escaped: named.is_some_and(|(_, _, e)| e),
            });
        };
        match bytes.get(i) {
            Some(b'{') => {
                push(Kind::Object, i, i, false);
                open.push(at);
                i = skip(bytes, i + 1);
                if bytes.get(i) != Some(&b'}') {
                    pending = Some(name(bytes, &mut i)?);
                    continue 'value;
                }
            }
            Some(b'[') => {
                push(Kind::Array, i, i, false);
                open.push(at);
                i = skip(bytes, i + 1);
                if bytes.get(i) != Some(&b']') {
                    continue 'value;
                }
            }
            Some(b'"') => {
                let (close, escaped) = string(bytes, i)?;
                push(Kind::String, i + 1, close, escaped);
                i = close + 1;
            }
            Some(b'-' | b'0'..=b'9') => {
                let stop = number(bytes, i)?;
                push(Kind::Number, i, stop, false);
                i = stop;
            }
            Some(b't') if bytes.get(i..i + 4) == Some(b"true".as_slice()) => {
                push(Kind::Flag(true), i, i + 4, false);
                i += 4;
            }
            Some(b'f') if bytes.get(i..i + 5) == Some(b"false".as_slice()) => {
                push(Kind::Flag(false), i, i + 5, false);
                i += 5;
            }
            Some(b'n') if bytes.get(i..i + 4) == Some(b"null".as_slice()) => {
                push(Kind::Null, i, i + 4, false);
                i += 4;
            }
            Some(_) | None => return refuse(i, "expected a value"),
        }
        // After a value, or at the closer of a container that holds none.
        loop {
            i = skip(bytes, i);
            let Some(&container) = open.last() else {
                if i == bytes.len() {
                    return Ok(());
                }
                return refuse(i, "bytes after the value");
            };
            let object = nodes[container].kind == Kind::Object;
            match (bytes.get(i), object) {
                (Some(b'}'), true) | (Some(b']'), false) => {
                    let end = nodes.len();
                    if object {
                        names.clear();
                        let mut child = container + 1;
                        while child < end {
                            let node = &nodes[child];
                            if let Some(name) = node.name {
                                names.push(name);
                            }
                            child = node.next;
                        }
                        names.sort_unstable_by(|a, b| bytes[a.0..a.1].cmp(&bytes[b.0..b.1]));
                        if names.iter().zip(names.iter().skip(1)).any(|(a, b)| bytes[a.0..a.1] == bytes[b.0..b.1]) {
                            return refuse(i, "a member name stated twice in one object");
                        }
                    }
                    let node = &mut nodes[container];
                    node.stop = i + 1;
                    node.next = end;
                    open.pop();
                    i += 1;
                }
                (Some(b','), _) => {
                    i = skip(bytes, i + 1);
                    if object {
                        pending = Some(name(bytes, &mut i)?);
                    }
                    continue 'value;
                }
                (Some(_) | None, _) => {
                    return refuse(i, "expected ',' or the end of the object or array")
                }
            }
        }
    }
}

impl<'a> Doc<'a> {
    /// Read one JSON text: the whole payload, with nothing but whitespace after its value.
    pub fn scan(payload: &'a [u8]) -> Result<Doc<'a>, Refusal> {
        Self::scan_in(payload, Buffers::default()).map_err(|(why, _)| why)
    }

    /// [`Doc::scan`] in `buffers`, which the scan gives back where it refuses the payload and
    /// [`Doc::into_buffers`] gives back after.
    pub fn scan_in(payload: &'a [u8], buffers: Buffers) -> Result<Doc<'a>, (Refusal, Buffers)> {
        let Buffers { mut nodes, mut open, mut names } = buffers;
        nodes.clear();
        open.clear();
        names.clear();
        let text = match std::str::from_utf8(payload) {
            Ok(text) => text,
            Err(e) => return Err((Refusal { at: e.valid_up_to(), why: "invalid UTF-8" }, Buffers { nodes, open, names })),
        };
        match fill(payload, &mut nodes, &mut open, &mut names) {
            Ok(()) => Ok(Doc { text, nodes, open, names }),
            Err(why) => Err((why, Buffers { nodes, open, names })),
        }
    }

    /// The buffers this text was scanned in, for the next scan.
    pub fn into_buffers(self) -> Buffers {
        Buffers { nodes: self.nodes, open: self.open, names: self.names }
    }


    /// The text's one value.
    pub fn root(&self) -> Value<'_> {
        Value { doc: self, at: 0 }
    }

    /// How many values the text holds, containers and their contents alike.
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// A scanned text always holds its value.
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }
}

impl<'d> Value<'d> {
    fn node(&self) -> &'d Node {
        &self.doc.nodes[self.at]
    }

    pub fn kind(&self) -> Kind {
        self.node().kind
    }

    /// The value's place in the payload, first byte and one past the last: a string's without
    /// its quotes, a number's as written, a container's from its opener through its closer.
    pub fn span(&self) -> (usize, usize) {
        let node = self.node();
        (node.start, node.stop)
    }

    /// The bytes at [`Value::span`], as written.
    pub fn written(&self) -> &'d str {
        let (start, stop) = self.span();
        &self.doc.text[start..stop]
    }

    /// The name this value is a member under, where it is a member of an object.
    pub fn name(&self) -> Option<Cow<'d, str>> {
        let node = self.node();
        let (start, stop) = node.name?;
        let raw = &self.doc.text[start..stop];
        if node.name_escaped {
            unescape(raw).map(Cow::Owned)
        } else {
            Some(Cow::Borrowed(raw))
        }
    }

    /// A string's text, its escapes resolved.
    pub fn text(&self) -> Option<Cow<'d, str>> {
        let node = self.node();
        if node.kind != Kind::String {
            return None;
        }
        if node.escaped {
            unescape(self.written()).map(Cow::Owned)
        } else {
            Some(Cow::Borrowed(self.written()))
        }
    }

    /// A number as written.
    pub fn number(&self) -> Option<&'d str> {
        (self.kind() == Kind::Number).then(|| self.written())
    }

    pub fn flag(&self) -> Option<bool> {
        match self.kind() {
            Kind::Flag(value) => Some(value),
            Kind::Object | Kind::Array | Kind::String | Kind::Number | Kind::Null => None,
        }
    }

    pub fn is_null(&self) -> bool {
        self.kind() == Kind::Null
    }

    fn children(&self) -> Children<'d> {
        Children { doc: self.doc, at: self.at + 1, end: self.node().next }
    }

    /// An object's members, in the order written. Empty for any other value.
    pub fn members(&self) -> Children<'d> {
        match self.kind() {
            Kind::Object => self.children(),
            Kind::Array | Kind::String | Kind::Number | Kind::Flag(_) | Kind::Null => {
                Children { doc: self.doc, at: 0, end: 0 }
            }
        }
    }

    /// An array's elements, in the order written. Empty for any other value.
    pub fn elements(&self) -> Children<'d> {
        match self.kind() {
            Kind::Array => self.children(),
            Kind::Object | Kind::String | Kind::Number | Kind::Flag(_) | Kind::Null => {
                Children { doc: self.doc, at: 0, end: 0 }
            }
        }
    }

    /// The member of an object under `name`, where it has one.
    pub fn member(&self, name: &str) -> Option<Value<'d>> {
        self.members().find(|member| member.name().as_deref() == Some(name))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scan(text: &str) -> Doc<'_> {
        Doc::scan(text.as_bytes()).expect("JSON")
    }

    #[test]
    fn every_token_keeps_its_place_in_the_payload() {
        let text = r#" {"ticker":"KX-1","floor_strike": 629.99, "legs":[{"side":"yes"},{"side":"no"}],"open":true,"cap":null,"n":-1.5e+3} "#;
        let doc = scan(text);
        let root = doc.root();
        assert_eq!(root.kind(), Kind::Object);
        assert_eq!(root.written(), text.trim());
        let names: Vec<String> =
            root.members().map(|m| m.name().expect("named").into_owned()).collect();
        assert_eq!(names, ["ticker", "floor_strike", "legs", "open", "cap", "n"]);
        let ticker = root.member("ticker").expect("ticker");
        assert_eq!(ticker.text().as_deref(), Some("KX-1"));
        let (a, b) = ticker.span();
        assert_eq!(&text[a..b], "KX-1");
        let strike = root.member("floor_strike").expect("strike");
        assert_eq!(strike.number(), Some("629.99"));
        let (a, b) = strike.span();
        assert_eq!(&text[a..b], "629.99");
        let legs = root.member("legs").expect("legs");
        assert_eq!(legs.kind(), Kind::Array);
        assert_eq!(legs.written(), r#"[{"side":"yes"},{"side":"no"}]"#);
        let sides: Vec<String> = legs
            .elements()
            .map(|leg| leg.member("side").expect("side").text().expect("text").into_owned())
            .collect();
        assert_eq!(sides, ["yes", "no"]);
        assert_eq!(root.member("open").expect("open").flag(), Some(true));
        assert!(root.member("cap").expect("cap").is_null());
        assert_eq!(root.member("n").expect("n").number(), Some("-1.5e+3"));
        assert!(root.member("absent").is_none());
        assert_eq!(doc.len(), 11);
    }

    #[test]
    fn a_strings_text_resolves_its_escapes_and_its_span_stays_the_bytes_written() {
        let text = r#"{"a\"b":"line\nbreak \u00e9 \ud83d\ude00 \/ \\","plain":"é😀"}"#;
        let doc = scan(text);
        let first = doc.root().members().next().expect("member");
        assert_eq!(first.name().as_deref(), Some("a\"b"));
        assert_eq!(first.text().as_deref(), Some("line\nbreak é 😀 / \\"));
        assert_eq!(first.written(), r"line\nbreak \u00e9 \ud83d\ude00 \/ \\");
        let plain = doc.root().member("plain").expect("plain");
        assert!(matches!(plain.text(), Some(Cow::Borrowed("é😀"))));
    }

    #[test]
    fn scalars_and_empty_containers_are_texts() {
        for (text, kind) in [
            ("0", Kind::Number),
            ("-0.0", Kind::Number),
            ("12E-2", Kind::Number),
            ("\"\"", Kind::String),
            ("true", Kind::Flag(true)),
            ("false", Kind::Flag(false)),
            ("null", Kind::Null),
            ("{}", Kind::Object),
            ("[ ]", Kind::Array),
            ("\t[\n[],{}\r] ", Kind::Array),
        ] {
            assert_eq!(scan(text).root().kind(), kind, "{text}");
        }
        let doc = scan("[[],{},[1]]");
        let kinds: Vec<Kind> = doc.root().elements().map(|v| v.kind()).collect();
        assert_eq!(kinds, [Kind::Array, Kind::Object, Kind::Array]);
        assert_eq!(doc.root().elements().count(), 3);
        assert_eq!(doc.root().members().count(), 0);
    }

    #[test]
    fn what_is_not_one_json_text_is_refused() {
        for text in [
            "",
            " ",
            "{",
            "[",
            "[1,]",
            "[,1]",
            "{,}",
            "{\"a\":1,}",
            "{\"a\"}",
            "{\"a\" 1}",
            "{a:1}",
            "[1 2]",
            "01",
            "1.",
            ".5",
            "1e",
            "+1",
            "-",
            "tru",
            "nul",
            "True",
            "\"unterminated",
            "\"bad \\x escape\"",
            "\"\\u12g4\"",
            "\"\\ud83d\"",
            "\"\\ude00\"",
            "\"\\ud83d\\u0041\"",
            "\"tab\there\"",
            "1 2",
            "{} {}",
            "[1]]",
            "{\"a\":1,\"a\":2}",
            "{\"k\":{\"a\":1,\"b\":2,\"a\":3}}",
        ] {
            assert!(Doc::scan(text.as_bytes()).is_err(), "{text:?}");
        }
        assert!(Doc::scan(&[b'"', 0xFF, b'"']).is_err());
        // The same name in two objects is two statements, not one twice.
        assert!(Doc::scan(br#"[{"a":1},{"a":2}]"#).is_ok());
        assert!(Doc::scan(br#"{"a":{"a":1}}"#).is_ok());
    }

    #[test]
    fn nesting_is_followed_without_the_call_stack() {
        let depth = 200_000;
        let text = "[".repeat(depth) + &"]".repeat(depth);
        let doc = scan(&text);
        assert_eq!(doc.len(), depth);
        let mut value = doc.root();
        let mut seen = 1;
        while let Some(inner) = value.elements().next() {
            value = inner;
            seen += 1;
        }
        assert_eq!(seen, depth);
    }
}
