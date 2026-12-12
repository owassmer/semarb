//! One-token English ordinals for corroborating indexed calendar events.
//! The explicitly dated row must still agree with the ordinal. No ordinal
//! limits the size of an observation schedule.
pub(super) fn english(word: &str) -> Option<usize> {
    let lower = word.to_lowercase();
    let s = lower.as_str();
    let digits = s.bytes().take_while(u8::is_ascii_digit).count();
    if digits != 0 {
        let Ok(n) = s[..digits].parse::<usize>() else {
            return None;
        };
        let suffix = match (n % 100, n % 10) {
            (11..=13, _) => "th",
            (_, 1) => "st",
            (_, 2) => "nd",
            (_, 3) => "rd",
            _ => "th",
        };
        return (n != 0 && &s[digits..] == suffix).then_some(n);
    }
    let units = [
        "first",
        "second",
        "third",
        "fourth",
        "fifth",
        "sixth",
        "seventh",
        "eighth",
        "ninth",
        "tenth",
        "eleventh",
        "twelfth",
        "thirteenth",
        "fourteenth",
        "fifteenth",
        "sixteenth",
        "seventeenth",
        "eighteenth",
        "nineteenth",
    ];
    if let Some(i) = units.iter().position(|x| *x == s) {
        return Some(i + 1);
    }
    let tens = [
        "twenty", "thirty", "forty", "fifty", "sixty", "seventy", "eighty", "ninety",
    ];
    for (i, name) in tens.iter().enumerate() {
        let base = (i + 2) * 10;
        if format!("{}ieth", &name[..name.len() - 1]) == s {
            return Some(base);
        }
        if let Some((x, y)) = s.split_once('-') {
            if x == *name {
                return units[..9]
                    .iter()
                    .position(|k| *k == y)
                    .map(|a| base + a + 1);
            }
        }
    }
    None
}
