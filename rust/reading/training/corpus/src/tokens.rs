//! A text cut into tokens at their kind boundaries, each with its UTF-8 byte range, and the exact
//! value of every numeral.
//!
//! A token is a run of letters, a numeral, or one other non-space character. A numeral is digits
//! with optional `,` thousands groups and one `.` fraction: `1,234.56`. Its value is exact. A `-`
//! directly before a numeral and not after a digit is a minus sign, kept as its own token; the
//! numeral's signed value accounts for it. Spaces separate tokens and are no token.

use exact::num::{Mag, PosMag, Q, Sign};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Word,
    Numeral,
    Mark,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: Kind,
    pub start: usize,
    pub end: usize,
}

fn is_letter(c: char) -> bool {
    c.is_alphabetic() || c == '\''
}

/// Cut `text` into tokens.
pub fn tokens(text: &str) -> Vec<Token> {
    let mut out = Vec::new();
    let chars: Vec<(usize, char)> = text.char_indices().collect();
    let mut i = 0;
    while i < chars.len() {
        let (at, c) = chars[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        let start = at;
        let kind = if is_letter(c) {
            while i < chars.len() && is_letter(chars[i].1) {
                i += 1;
            }
            Kind::Word
        } else if c.is_ascii_digit() {
            let mut seen_point = false;
            while i < chars.len() {
                let d = chars[i].1;
                let next_digit = chars.get(i + 1).is_some_and(|(_, n)| n.is_ascii_digit());
                if d.is_ascii_digit() || (d == ',' && next_digit && !seen_point) {
                    i += 1;
                } else if d == '.' && next_digit && !seen_point {
                    seen_point = true;
                    i += 1;
                } else {
                    break;
                }
            }
            Kind::Numeral
        } else {
            i += 1;
            Kind::Mark
        };
        let end = match chars.get(i) {
            Some((at, _)) => *at,
            None => text.len(),
        };
        out.push(Token { kind, start, end });
    }
    out
}

/// The exact value of a numeral's text, unsigned.
pub fn numeral(text: &str) -> Option<Q> {
    let mut numer: u128 = 0;
    let mut denom: u128 = 1;
    let mut after_point = false;
    let mut digits = 0;
    for c in text.chars() {
        match c {
            '0'..='9' => {
                numer = numer.checked_mul(10)?.checked_add(u128::from(c.to_digit(10)?))?;
                if after_point {
                    denom = denom.checked_mul(10)?;
                }
                digits += 1;
            }
            ',' if !after_point => {}
            '.' if !after_point => after_point = true,
            _ => return None,
        }
    }
    if digits == 0 {
        return None;
    }
    let denom = PosMag::from_mag(Mag::from_u128(denom))?;
    Some(Q::from_ratio(Sign::Pos, Mag::from_u128(numer), denom))
}

/// The value the numeral at `index` states, with the sign a directly preceding minus gives it.
pub fn signed_value(text: &str, tokens: &[Token], index: usize) -> Option<Q> {
    let token = tokens.get(index)?;
    if token.kind != Kind::Numeral {
        return None;
    }
    let value = numeral(&text[token.start..token.end])?;
    let minus = index
        .checked_sub(1)
        .and_then(|i| tokens.get(i))
        .filter(|t| t.kind == Kind::Mark && &text[t.start..t.end] == "-" && t.end == token.start);
    let after_digit = index
        .checked_sub(2)
        .and_then(|i| tokens.get(i))
        .is_some_and(|t| t.kind == Kind::Numeral && minus.is_some_and(|m| t.end == m.start));
    if minus.is_some() && !after_digit {
        return Some(Q::zero().sub(&value));
    }
    Some(value)
}

/// A natural number in decimal.
pub fn decimal(m: &Mag) -> String {
    let wide = match m {
        Mag::Small { value } => return value.to_string(),
        Mag::Wide { .. } => m,
    };
    let base = PosMag::from_u64(10_000_000_000_000_000_000).expect("ten to the nineteenth is not zero");
    let mut chunks: Vec<u64> = Vec::new();
    let mut rest = wide.clone();
    while !rest.is_zero() {
        let step = rest.div_rem(&base);
        chunks.push(match step.rem {
            Mag::Small { value } => value,
            Mag::Wide { .. } => unreachable!("a remainder below ten to the nineteenth is one word"),
        });
        rest = step.quot;
    }
    let mut out = String::new();
    for (i, chunk) in chunks.iter().rev().enumerate() {
        if i == 0 {
            out.push_str(&chunk.to_string());
        } else {
            out.push_str(&format!("{chunk:019}"));
        }
    }
    out
}

/// An exact rational as `n` or `n/d`, in lowest terms.
pub fn ratio(q: &Q) -> String {
    match q {
        Q::Zero => "0".to_owned(),
        Q::Of { sign, size } => {
            let prefix = match sign {
                Sign::Pos => "",
                Sign::Neg => "-",
            };
            let numer = decimal(size.numer().as_mag());
            if size.denom().is_one() {
                format!("{prefix}{numer}")
            } else {
                format!("{prefix}{numer}/{}", decimal(size.denom().as_mag()))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn texts(s: &str) -> Vec<&str> {
        tokens(s).iter().map(|t| &s[t.start..t.end]).collect()
    }

    #[test]
    fn numerals_words_and_marks_are_cut_at_their_boundaries() {
        assert_eq!(
            texts("between \u{24}300-304.99 at 6 AM EST on Dec 9, 2026."),
            ["between", "\u{24}", "300", "-", "304.99", "at", "6", "AM", "EST", "on", "Dec", "9", ",", "2026", "."]
        );
        assert_eq!(texts("1,234,567.5%"), ["1,234,567.5", "%"]);
    }

    #[test]
    fn a_numeral_is_exact_and_a_minus_after_a_digit_is_a_range_dash() {
        let s = "from -0.1 to 42-43";
        let t = tokens(s);
        let at = |w: &str| t.iter().position(|x| &s[x.start..x.end] == w).expect("token");
        assert_eq!(ratio(&signed_value(s, &t, at("0.1")).expect("v")), "-1/10");
        assert_eq!(ratio(&signed_value(s, &t, at("43")).expect("v")), "43");
        assert_eq!(ratio(&numeral("304.99").expect("v")), "30499/100");
        assert_eq!(ratio(&numeral("0.50").expect("v")), "1/2");
        assert_eq!(
            ratio(&numeral("123456789012345678901234567").expect("v")),
            "123456789012345678901234567"
        );
    }
}
