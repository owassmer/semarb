//! A construction's version space in a System One root's bytes (`crate::semantic::root`): the
//! histories tried and seen, what each paid, and the programs that explain them.

use super::*;
use view::encoding::{Encoded, Form, Input, Malformed};
use view::encoded_record;

encoded_record!(VersionSpace { source, keys, working, seen, paid, defining, total_trials, dirty, graphs, unexplained });
encoded_record!(Trial { history, awards });
encoded_record!(Source { fields, evidence, identity });
/// A literal's unit is one of the three the source reading writes (`Source::read_outside`).
impl Encoded for Field {
    fn encode(&self, out: &mut Vec<u8>) {
        self.value.encode(out);
        self.unit.to_owned().encode(out);
        self.sites.encode(out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let value = Encoded::decode(input)?;
        let unit = match String::decode(input)?.as_str() {
            "%" => "%",
            "$" => "$",
            "" => "",
            _ => return view::encoding::malformed("a literal's unit"),
        };
        Ok(Field { value, unit, sites: Encoded::decode(input)? })
    }
    fn form(form: &mut Form) {
        form.record(
            std::any::type_name::<Self>(),
            vec![("value", <Q as Encoded>::form), ("unit", <String as Encoded>::form), ("sites", <Vec<PassageText> as Encoded>::form)],
        );
    }
}
