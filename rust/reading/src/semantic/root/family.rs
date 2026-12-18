//! Text families in a root's bytes (`super::super::root`): every family, its members as held and
//! the pairings its fields make, stated beside the types, generic in what they file.

use super::*;
use view::encoding::{field, Encoded, Form, Input, Malformed};
use view::encoded_record;

/// A record generic in what it holds: its fields in order, as `encoded_record!` states one.
macro_rules! generic_record {
    ($ty:ident < $($g:ident),+ > { $($field:ident),* $(,)? }) => {
        impl<$($g: Encoded + Ord),+> Encoded for $ty<$($g),+> {
            fn encode(&self, out: &mut Vec<u8>) {
                let $ty { $($field),* } = self;
                $(Encoded::encode($field, out);)*
            }
            fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
                Ok($ty { $($field: Encoded::decode(input)?),* })
            }
            fn form(form: &mut Form) {
                form.record(std::any::type_name::<Self>(), vec![$((stringify!($field), field(|value: Self| value.$field))),*]);
            }
        }
    };
}

encoded_record!(Alignment { head, tail, middle });
generic_record!(Pairing<V> { by_fill, by_value });
generic_record!(Held<F, V> { text, digest, length, fields, shared, aligned, fills });
generic_record!(Family<M, F, V> { members, order, differences, slots, pairings, conflicts, nonnumeric });
generic_record!(Families<K, M, F, V> { cells, families });

impl<K: Encoded + Ord, M: Encoded + Ord, F: Encoded + Ord, V: Encoded + Ord> Families<K, M, F, V> {
    pub(in crate::semantic) fn encode_stream(
        &self,
        out: &mut crate::semantic::root::RootSink<'_>,
    ) -> std::io::Result<()> {
        out.put(&self.cells)?;
        out.put_btree_map(&self.families)
    }
}
