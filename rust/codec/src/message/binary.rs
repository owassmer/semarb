//! A complementary pair, identified by named sides and a common parent.
//! The order of the sides and positional outcome arrays carry no authority.
use super::{
    decimal, stated_text, AttachedValue, DecodeError, Kind, Param, ParamValue, Quantity, Scoped,
    StatedValue, Statement, Value, Q,
};

pub(super) struct Layout {
    pub id: &'static str,
    pub sides: &'static str,
    pub side_id: &'static str,
    pub parent: &'static str,
    pub identifier: &'static str,
    pub direction: &'static str,
    pub description: &'static str,
    pub price: &'static str,
    pub status: &'static str,
    pub closed: &'static str,
    pub closed_status: &'static str,
    pub resolved: &'static str,
    pub terms: &'static str,
    pub settlement: &'static str,
    pub legs: &'static str,
    pub long_text: &'static str,
    pub short_text: &'static str,
    pub side_registry: &'static str,
    pub product_registry: &'static str,
    pub schedule_registry: &'static str,
    pub unit: &'static str,
    pub value: &'static str,
    pub currency: &'static str,
}

fn id(token: Value<'_>) -> Option<String> {
    if let Some(text) = stated_text(token) {
        return (!text.trim().is_empty()).then(|| text.into_owned());
    }
    let digits = token.number()?;
    digits
        .bytes()
        .all(|b| b.is_ascii_digit())
        .then(|| digits.to_owned())
}

fn named(registry: &str, code: &str) -> ParamValue {
    ParamValue::Quantity {
        quantity: Quantity::of(Scoped::of(registry.as_bytes(), code.as_bytes())),
    }
}

impl Statement<'_> {
    pub(super) fn grouping(
        &mut self,
        token: Option<Value<'_>>,
        registry: &str,
        membership: &str,
    ) -> Result<(), DecodeError> {
        let Some(token) = token.filter(|v| !v.is_null()) else {
            return Ok(());
        };
        let code = id(token).ok_or_else(|| self.refused("invalid group identifier".into()))?;
        self.params.push(Param {
            quantity: Quantity::of(Scoped::of(membership.as_bytes(), code.as_bytes())),
            value: named(registry, &code),
        });
        self.spans.push(vec![token.span()]);
        self.push("grouping", named("declared parameter", &code), token);
        Ok(())
    }

    pub(super) fn binary(&mut self, row: Value<'_>, layout: &Layout) -> Result<(), DecodeError> {
        let terms = row
            .member(layout.terms)
            .filter(|v| v.kind() == Kind::Object);
        let legs = row.member(layout.legs);
        let combo = legs.is_some_and(|v| v.elements().next().is_some());
        let product = if combo { "combo" } else { "straight" };
        let schedule = if terms.is_some() {
            "asset_window"
        } else {
            "expiration"
        };
        self.push("product_kind", named(layout.product_registry, product), row);
        self.push(
            "schedule_basis",
            named(layout.schedule_registry, schedule),
            row,
        );

        let status = row.member(layout.status).and_then(stated_text);
        let closed = row
            .member(layout.closed)
            .is_some_and(|v| v.flag() == Some(true));
        let resolved = status.as_deref() == Some(layout.resolved);
        if closed || resolved || status.as_deref() == Some(layout.closed_status) {
            self.attach(
                "lifecycle",
                "kind",
                AttachedValue::Named("closed"),
                Some(row.span()),
            );
            let detail = match status {
                Some(token) => token.into_owned(),
                None => layout.closed.to_owned(),
            };
            self.attach(
                "lifecycle",
                "detail",
                AttachedValue::Name(detail),
                Some(row.span()),
            );
        }
        let Some(sides) = row.member(layout.sides) else {
            return Ok(());
        };
        let mut pair = [None, None];
        for side in sides.elements() {
            let Some(long) = side.member(layout.direction).and_then(|v| v.flag()) else {
                return Ok(());
            };
            if pair[usize::from(!long)].replace(side).is_some() {
                return Ok(());
            }
        }
        let [Some(long), Some(short)] = pair else {
            return Ok(());
        };
        let (Some(left_text), Some(right_text)) = (
            long.member(layout.description),
            short.member(layout.description),
        ) else {
            return Ok(());
        };
        let (Some(yes), Some(no)) = (stated_text(left_text), stated_text(right_text)) else {
            return Ok(());
        };
        for (token, field, text) in [
            (left_text, layout.long_text, &yes),
            (right_text, layout.short_text, &no),
        ] {
            let registry = format!("{} {field}", layout.side_registry);
            self.inline(field, &registry, text, token);
        }
        self.push(
            "outcome",
            named("declared parameter", layout.long_text),
            long,
        );
        if !closed || !resolved {
            return Ok(());
        }
        let Some(parent) = row.member(layout.id).and_then(id) else {
            return Ok(());
        };
        let Some(first) = long.member(layout.side_id).and_then(id) else {
            return Ok(());
        };
        let Some(second) = short.member(layout.side_id).and_then(id) else {
            return Ok(());
        };
        if first == second {
            return Ok(());
        }
        for side in [long, short] {
            if side.member(layout.parent).and_then(id).as_ref() != Some(&parent) {
                return Ok(());
            }
            if let Some(key) = side.member(layout.identifier).filter(|v| !v.is_null()) {
                if key.text().as_deref() != self.subject.as_ref().map(|(_, code)| code.as_str()) {
                    return Ok(());
                }
            }
        }
        let (Some(left), Some(right)) = (long.member(layout.price), short.member(layout.price))
        else {
            return Ok(());
        };
        if left.is_null() || right.is_null() {
            return Ok(());
        }
        let read = |v| decimal(v).ok_or_else(|| self.refused("invalid binary payout".into()));
        let (a, b) = (read(left)?, read(right)?);
        if a.is_negative() || b.is_negative() || a.add(&b) != Q::one() {
            return Ok(());
        }
        let winner = if a == Q::one() {
            Some(yes.as_ref())
        } else if b == Q::one() {
            Some(no.as_ref())
        } else {
            None
        };
        let label = match winner {
            Some(text) => text.to_owned(),
            None => format!("{yes} / {no}"),
        };
        self.attach(
            "determination",
            "value",
            AttachedValue::Decimal(a),
            Some(left.span()),
        );
        self.attach(
            "determination",
            "label",
            AttachedValue::Name(label),
            Some(sides.span()),
        );
        self.event_constant("determination", "preliminary", "false");
        self.event_constant("determination", "unit", layout.unit);
        if let Some(terms) = terms {
            if let Some(price) = terms.member(layout.settlement) {
                let raw = match price.kind() {
                    Kind::Object => {
                        let Some(value) = price.member(layout.value) else {
                            return Ok(());
                        };
                        value
                    }
                    Kind::Number | Kind::String => price,
                    Kind::Null | Kind::Array | Kind::Flag(_) => return Ok(()),
                };
                if let Some(text) = raw
                    .text()
                    .map(|t| t.into_owned())
                    .or_else(|| raw.number().map(str::to_owned))
                    .filter(|s| !s.trim().is_empty())
                {
                    let text = match price.member(layout.currency).and_then(stated_text) {
                        Some(currency) => format!("{text} {currency}"),
                        None => text,
                    };
                    let underlying = StatedValue {
                        text,
                        value: decimal(raw),
                    };
                    self.attach(
                        "determination",
                        "stated_underlying",
                        AttachedValue::Stated(underlying),
                        Some(price.span()),
                    );
                }
            }
        } else if let Some(text) = winner {
            let underlying = StatedValue {
                text: text.to_owned(),
                value: None,
            };
            self.attach(
                "determination",
                "stated_underlying",
                AttachedValue::Stated(underlying),
                Some(sides.span()),
            );
        }
        Ok(())
    }
}
