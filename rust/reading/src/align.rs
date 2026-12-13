//! Pure byte-span tokenizer for signed decimals, grouped digits, mixed fractions, and words.
//! Every token preserves its exact UTF-8 byte interval in the original source layer.
use std::ops::Range;

#[derive(Clone)]
pub(crate) struct Token {
    pub span: Range<usize>,
    pub numeric: bool,
}

// Bytes of signed decimals, grouped digits and mixed fractions remain one
// address. A dash between decimal endpoints stays a separate token.
fn digits(raw: &[u8], mut i: usize) -> usize {
    while raw.get(i).is_some_and(u8::is_ascii_digit) {
        i += 1;
    }
    i
}

fn number(s: &str) -> usize {
    let bytes = s.as_bytes();
    let mut i = digits(bytes, usize::from(matches!(bytes[0], b'-' | b'+')));
    while bytes.get(i) == Some(&b',') && digits(bytes, i + 1) == i + 4 {
        i += 4;
    }
    if bytes.get(i) == Some(&b'.') && digits(bytes, i + 1) > i + 1 {
        return digits(bytes, i + 1);
    }
    let mut slash = i;
    if let Some(dash) = s[i..]
        .chars()
        .next()
        .filter(|c| matches!(c, '-' | '‑' | '‐'))
    {
        slash = digits(bytes, i + dash.len_utf8());
    }
    if bytes.get(slash) == Some(&b'/') && digits(bytes, slash + 1) > slash + 1 {
        return digits(bytes, slash + 1);
    }
    i
}

pub(crate) fn tokens(body: &str) -> Vec<Token> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < body.len() {
        let tail = &body[i..];
        let ch = tail.chars().next().expect("boundary");
        let mut stop = i + ch.len_utf8();
        if ch.is_whitespace() {
            i = stop;
            continue;
        }
        let signed =
            matches!(ch, '-' | '+') && (i == 0 || !body.as_bytes()[i - 1].is_ascii_alphanumeric());
        let numeric = ch.is_ascii_digit()
            || ((signed || ch == '.') && tail.as_bytes().get(1).is_some_and(u8::is_ascii_digit));
        if numeric {
            stop = i + number(tail);
        } else if ch.is_alphabetic() {
            for c in body[stop..].chars().take_while(|c| c.is_alphabetic()) {
                stop += c.len_utf8();
            }
        }
        out.push(Token {
            span: i..stop,
            numeric,
        });
        i = stop;
    }
    out
}
