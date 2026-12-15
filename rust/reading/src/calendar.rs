//! Calendar syntax belongs to the cited source. Calendar arithmetic belongs to exact::instant.
//! A local clock can name several UTC instants. Keep them all until other evidence resolves it.
use exact::instant::{civil, Date, Offset, Time, TimeOfDay};
use exact::num::{Int, Mag, Q};
use std::collections::BTreeMap;

/// A civil date on its source calendar. No UTC conversion until the zone,
/// precision and any business-day calendar are supplied by that source.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Day {
    year: u64,
    month: u64,
    day: u64,
}

impl Day {
    pub fn new(year: u64, month: u64, day: u64) -> Result<Self, String> {
        // Validate Gregorian fields; do not assign an instant to a civil day.
        let ymd = Date {
            year: Mag::from_u64(year),
            month: Mag::from_u64(month),
            day: Mag::from_u64(day),
        };
        civil(&ymd, &Time::StartOfDay, &Offset::Universal).ok_or("invalid calendar day")?;
        Ok(Self { year, month, day })
    }

    pub fn fields(self) -> [u64; 3] {
        [self.year, self.month, self.day]
    }
}

#[derive(Default)]
pub struct Calendar {
    pub months: BTreeMap<String, u64>,
    pub offsets: BTreeMap<String, Vec<Offset>>,
}

impl Calendar {
    /// English Gregorian date labels. No time zone inferred from the host or venue.
    pub fn english() -> Self {
        let mut calendar = Self::default();
        for (n, name) in (1..).zip([
            "January",
            "February",
            "March",
            "April",
            "May",
            "June",
            "July",
            "August",
            "September",
            "October",
            "November",
            "December",
        ]) {
            calendar.months.insert(name.to_owned(), n);
            calendar.months.insert(name[..3].to_owned(), n);
        }
        calendar
    }

    pub fn digest(&self) -> [u8; 32] {
        use sha2::{Digest, Sha256};
        let limbs = |m: &Mag| (0..m.limb_len()).map(|i| m.limb_at(i)).collect::<Vec<_>>();
        let mut zones = BTreeMap::new();
        for (name, offsets) in &self.offsets {
            let mut values = offsets
                .iter()
                .map(|offset| match offset {
                    Offset::Universal => (0, Vec::new(), Vec::new()),
                    Offset::Ahead { hours, minutes } => (1, limbs(hours), limbs(minutes)),
                    Offset::Behind { hours, minutes } => (-1, limbs(hours), limbs(minutes)),
                })
                .collect::<Vec<_>>();
            values.sort();
            values.dedup();
            zones.insert(name, values);
        }
        Sha256::digest(
            serde_json::json!([self.months, zones])
                .to_string()
                .as_bytes(),
        )
        .into()
    }

    pub fn instants(&self, text: &str) -> Result<Vec<Int>, String> {
        let fields: Vec<_> = text.split_whitespace().collect();
        let (month, day, year, clock, meridiem, zone) = match fields.as_slice() {
            [m, d, y, "at", c, a, z] | [c, a, z, "on", m, d, y] => (*m, *d, *y, *c, *a, *z),
            [c, z, "on", m, d, y] | [m, d, y, "at", c, z] => {
                let at = c.len().checked_sub(2).ok_or("invalid clock")?;
                (
                    *m,
                    *d,
                    *y,
                    c.get(..at).ok_or("invalid clock")?,
                    c.get(at..).ok_or("invalid meridiem")?,
                    *z,
                )
            }
            _ => return Err(format!("unparsed civil instant: {text}")),
        };
        let number = |s: &str| {
            if s.is_empty() || !s.bytes().all(|c| c.is_ascii_digit()) {
                return Err("invalid digits");
            }
            s.parse::<u64>().map_err(|_| "calendar field overflow")
        };
        let date = Date {
            year: Mag::from_u64(number(year)?),
            month: Mag::from_u64(*self.months.get(month).ok_or("month not in calendar")?),
            day: Mag::from_u64(number(
                day.split_once(',')
                    .filter(|(_, rest)| rest.is_empty())
                    .ok_or("expected day separator")?
                    .0,
            )?),
        };
        // 3 PM is hour notation for 3:00 PM; an explicit colon requires two digits.
        let (hours, minutes) = match clock.split_once(':') {
            Some(pair) => pair,
            None => (clock, "00"),
        };
        let hours = number(hours)?;
        if !(1..=12).contains(&hours) || minutes.len() != 2 {
            return Err("invalid local time".to_owned());
        }
        let hour = hours % 12
            + match meridiem {
                "AM" => 0,
                "PM" => 12,
                _ => return Err("ambiguous local clock".to_owned()),
            };
        let time = Time::At {
            time: TimeOfDay {
                hour: Mag::from_u64(hour),
                minute: Mag::from_u64(number(minutes)?),
                second: Q::zero(),
            },
        };
        let mut out = Vec::new();
        for offset in self
            .offsets
            .get(zone)
            .ok_or_else(|| format!("zone not in calendar: {zone}"))?
        {
            let value = civil(&date, &time, offset).ok_or("invalid civil instant")?;
            if !out.contains(&value) {
                out.push(value);
            }
        }
        if out.is_empty() {
            return Err("clock has no UTC realization".to_owned());
        }
        Ok(out)
    }
}

/// A day on the catalog socket: its three numbers, read back through [`Day::new`], so a day that
/// is no Gregorian day is refused by name.
impl view::encoding::Encoded for Day {
    fn encode(&self, out: &mut Vec<u8>) {
        self.year.encode(out);
        self.month.encode(out);
        self.day.encode(out);
    }
    fn decode(input: &mut view::encoding::Input<'_>) -> Result<Self, view::encoding::Malformed> {
        let year = u64::decode(input)?;
        let month = u64::decode(input)?;
        let day = u64::decode(input)?;
        match Day::new(year, month, day) {
            Ok(day) => Ok(day),
            Err(_) => view::encoding::malformed("Day"),
        }
    }
    fn form(form: &mut view::encoding::Form) {
        form.record(
            std::any::type_name::<Self>(),
            vec![("year", u64::form), ("month", u64::form), ("day", u64::form)],
        );
    }
}
