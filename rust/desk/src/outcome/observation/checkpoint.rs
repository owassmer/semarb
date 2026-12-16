//! Streaming observation checkpoint. The owner pairs this product with
//! the source cursor, chain, code identity and digest of the entire byte
//! stream. Derived pricing indexes rebuild on the first attached cut.
use super::{Agreement, Closure, Head, Path, Point, Program, Series, Stratum};
use sha2_checkpoint::{
    digest::common::hazmat::{SerializableState, SerializedState},
    Sha256,
};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufReader, BufWriter, Read, Write};
use std::sync::Arc;
use view::encoding::{decode_all, Encoded};

pub(crate) trait Store: Sized {
    fn save(&self, out: &mut impl Write) -> io::Result<()>;
    fn load(input: &mut impl Read) -> io::Result<Self>;
}

pub(crate) fn malformed() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "invalid observation checkpoint")
}

// Fixed width floating values preserve the original scoring arithmetic.
macro_rules! scalar {
    ($($ty:ty),+) => {$(
        impl Store for $ty {
            fn save(&self, out: &mut impl Write) -> io::Result<()> {
                out.write_all(&self.to_le_bytes())
            }
            fn load(input: &mut impl Read) -> io::Result<Self> {
                let mut bytes = [0; std::mem::size_of::<Self>()];
                input.read_exact(&mut bytes)?;
                Ok(Self::from_le_bytes(bytes))
            }
        }
    )+};
}
scalar!(u8, u32, u64, u128, i128, i64, f64);

impl Store for usize {
    fn save(&self, out: &mut impl Write) -> io::Result<()> {
        u64::try_from(*self).map_err(|_| malformed())?.save(out)
    }
    fn load(input: &mut impl Read) -> io::Result<Self> {
        Self::try_from(u64::load(input)?).map_err(|_| malformed())
    }
}

impl Store for bool {
    fn save(&self, out: &mut impl Write) -> io::Result<()> {
        u8::from(*self).save(out)
    }
    fn load(input: &mut impl Read) -> io::Result<Self> {
        match u8::load(input)? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(malformed()),
        }
    }
}

impl<T: Store> Store for Option<T> {
    fn save(&self, out: &mut impl Write) -> io::Result<()> {
        self.is_some().save(out)?;
        if let Some(value) = self {
            value.save(out)?;
        }
        Ok(())
    }
    fn load(input: &mut impl Read) -> io::Result<Self> {
        bool::load(input)?.then(|| T::load(input)).transpose()
    }
}

macro_rules! pointer {
    ($ty:ident) => {
        impl<T: Store> Store for $ty<T> {
            fn save(&self, out: &mut impl Write) -> io::Result<()> {
                self.as_ref().save(out)
            }
            fn load(input: &mut impl Read) -> io::Result<Self> {
                T::load(input).map(Self::new)
            }
        }
    };
}
pointer!(Arc);
pointer!(Box);

impl<T: Store> Store for Vec<T> {
    fn save(&self, out: &mut impl Write) -> io::Result<()> {
        self.len().save(out)?;
        for item in self {
            item.save(out)?;
        }
        Ok(())
    }
    fn load(input: &mut impl Read) -> io::Result<Self> {
        let mut items = Vec::new();
        for _ in 0..usize::load(input)? {
            items.push(T::load(input)?);
        }
        Ok(items)
    }
}

impl<K: Store + Ord, V: Store> Store for BTreeMap<K, V> {
    fn save(&self, out: &mut impl Write) -> io::Result<()> {
        self.len().save(out)?;
        for (key, value) in self {
            key.save(out)?;
            value.save(out)?;
        }
        Ok(())
    }
    fn load(input: &mut impl Read) -> io::Result<Self> {
        let mut map = Self::new();
        for _ in 0..usize::load(input)? {
            let key = K::load(input)?;
            if map.last_key_value().is_some_and(|(prior, _)| prior >= &key) {
                return Err(malformed());
            }
            map.insert(key, V::load(input)?);
        }
        Ok(map)
    }
}

impl<K: Store + Ord> Store for BTreeSet<K> {
    fn save(&self, out: &mut impl Write) -> io::Result<()> {
        self.len().save(out)?;
        for key in self {
            key.save(out)?;
        }
        Ok(())
    }
    fn load(input: &mut impl Read) -> io::Result<Self> {
        let mut set = Self::new();
        for _ in 0..usize::load(input)? {
            let key = K::load(input)?;
            if set.last().is_some_and(|prior| prior >= &key) {
                return Err(malformed());
            }
            set.insert(key);
        }
        Ok(set)
    }
}

macro_rules! tuple {
    ($($ty:ident:$index:tt),+) => {
        impl<$($ty: Store),+> Store for ($($ty),+) {
            fn save(&self, out: &mut impl Write) -> io::Result<()> {
                $(self.$index.save(out)?;)+
                Ok(())
            }
            fn load(input: &mut impl Read) -> io::Result<Self> {
                Ok(($($ty::load(input)?),+))
            }
        }
    };
}
tuple!(A:0,B:1);
tuple!(A:0,B:1,C:2);
tuple!(A:0,B:1,C:2,D:3);
tuple!(A:0,B:1,C:2,D:3,E:4);

macro_rules! encoded {
    ($($ty:ty),+) => {$(
        impl Store for $ty {
            fn save(&self, out: &mut impl Write) -> io::Result<()> {
                let mut bytes = Vec::new();
                self.encode(&mut bytes);
                bytes.save(out)
            }
            fn load(input: &mut impl Read) -> io::Result<Self> {
                decode_all(&Vec::load(input)?).map_err(|_| malformed())
            }
        }
    )+};
}
encoded!(
    String,
    exact::num::Q,
    exact::unit::UnitSpec,
    exact::num::PosQ,
    exact::instant::UtcInstant,
    exact::name::Agreement,
    exact::schema::BookLevel,
    exact::schema::BookExtent,
    exact::schema::Side,
    exact::schema::Param,
    view::DecisionRef,
    view::terms::RestingRewardSpec
);

impl Store for [u8; 32] {
    fn save(&self, out: &mut impl Write) -> io::Result<()> {
        out.write_all(self)
    }
    fn load(input: &mut impl Read) -> io::Result<Self> {
        let mut bytes = [0; 32];
        input.read_exact(&mut bytes)?;
        Ok(bytes)
    }
}

impl<T: Store> Store for std::collections::VecDeque<T> {
    fn save(&self, out: &mut impl Write) -> io::Result<()> {
        self.len().save(out)?;
        for item in self {
            item.save(out)?;
        }
        Ok(())
    }
    fn load(input: &mut impl Read) -> io::Result<Self> {
        Vec::<T>::load(input).map(Self::from)
    }
}

impl<T: Store> Store for Arc<[T]> {
    fn save(&self, out: &mut impl Write) -> io::Result<()> {
        self.len().save(out)?;
        for item in self.iter() {
            item.save(out)?;
        }
        Ok(())
    }
    fn load(input: &mut impl Read) -> io::Result<Self> {
        Vec::<T>::load(input).map(Self::from)
    }
}

impl Store for Sha256 {
    fn save(&self, out: &mut impl Write) -> io::Result<()> {
        out.write_all(&self.serialize())
    }
    fn load(input: &mut impl Read) -> io::Result<Self> {
        let mut bytes = SerializedState::<Self>::default();
        input.read_exact(&mut bytes)?;
        Self::deserialize(&bytes).map_err(|_| malformed())
    }
}

impl Store for [u64; 2] {
    fn save(&self, out: &mut impl Write) -> io::Result<()> {
        self[0].save(out)?;
        self[1].save(out)
    }
    fn load(input: &mut impl Read) -> io::Result<Self> {
        Ok([u64::load(input)?, u64::load(input)?])
    }
}

macro_rules! record {
    ($ty:ty { $($field:ident),+ $(; derive $($cache:ident),+)? }) => {
        impl $crate::outcome::observation::checkpoint::Store for $ty {
            fn save(&self, out: &mut impl std::io::Write) -> std::io::Result<()> {
                let Self { $($field,)+ $($($cache: _,)+)? } = self;
                $($crate::outcome::observation::checkpoint::Store::save($field,out)?;)+
                Ok(())
            }
            fn load(input: &mut impl std::io::Read) -> std::io::Result<Self> {
                Ok(Self {
                    $($field: $crate::outcome::observation::checkpoint::Store::load(input)?,)+
                    $($($cache: Default::default(),)+)?
                })
            }
        }
    };
}
pub(crate) use record;
record!(view::Stamp {
    wall_ns,
    monotonic_ns
});
record!(Series { publisher, id });
record!(Program {
    end_ms,
    seconds,
    closure,
    rounding,
    trim,
    running
});
record!(Point {
    value,
    f,
    sum_f,
    val_count,
    sum_sq_ret,
    ret_count
});
record!(Path {values,intermediate,conflicts,disputed; derive graph,extrema});
record!(Agreement {
    first,
    compared,
    disagreed,
    trials,
    misses,
    last_sample_ms,
    unstated
});
record!(Stratum {
    phase_ms,
    first,
    lead_ms,
    next_ms,
    trials,
    unresolved,
    upper_hits,
    lower_hits
});
record!(Head {public,anchors,paths,pending,agreement,strata,units,incompatible,risk; derive pricing_only,commitment,outputs,plans,signals,evidence,encoding});

impl Store for exact::amount::NearestRule {
    fn save(&self, out: &mut impl Write) -> io::Result<()> {
        let tag: u8 = match self {
            Self::TieOpen => 0,
            Self::HalfUp => 1,
            // classified(wire_fact): checkpoint enum discriminant tag.
            Self::HalfEven => 2,
        };
        tag.save(out)
    }
    fn load(input: &mut impl Read) -> io::Result<Self> {
        match u8::load(input)? {
            0 => Ok(Self::TieOpen),
            1 => Ok(Self::HalfUp),
            // classified(wire_fact): checkpoint enum discriminant tag.
            2 => Ok(Self::HalfEven),
            _ => Err(malformed()),
        }
    }
}

record!(view::terms::FixingRounding { places, mode });

impl Store for Closure {
    fn save(&self, out: &mut impl Write) -> io::Result<()> {
        match self {
            Self::StartClosedEndOpen => false.save(out),
            Self::StartOpenEndClosed => true.save(out),
        }
    }
    fn load(input: &mut impl Read) -> io::Result<Self> {
        Ok(if bool::load(input)? {
            Self::StartOpenEndClosed
        } else {
            Self::StartClosedEndOpen
        })
    }
}

// The serialized hash state is specific to the pinned digest implementation.
impl Head {
    pub const CHECKPOINT_SCHEMA: &'static str = "semarb/observation/2/sha2-0.11.3";

    pub fn write_checkpoint(&self, writer: impl Write) -> Result<(), String> {
        if self.pricing_only {
            return Err("a pricing snapshot cannot resume training".into());
        }
        let mut out = BufWriter::new(writer);
        self.write_state(&mut out).map_err(|e| e.to_string())
    }

    fn write_state(&self, out: &mut impl Write) -> io::Result<()> {
        out.write_all(Self::CHECKPOINT_SCHEMA.as_bytes())?;
        out.write_all(&self.evidence.serialize())?;
        self.save(out)?;
        out.write_all(&self.digest())?;
        out.flush()
    }

    pub fn read_checkpoint(reader: impl Read) -> Result<Self, String> {
        Self::read_state(&mut BufReader::new(reader)).map_err(|e| e.to_string())
    }

    fn read_state(input: &mut impl Read) -> io::Result<Self> {
        let mut schema = [0; Self::CHECKPOINT_SCHEMA.len()];
        input.read_exact(&mut schema)?;
        if schema != Self::CHECKPOINT_SCHEMA.as_bytes() {
            return Err(malformed());
        }
        let mut evidence = SerializedState::<Sha256>::default();
        input.read_exact(&mut evidence)?;
        let hash = Sha256::deserialize(&evidence).map_err(|_| malformed())?;
        let mut head = Self::load(input)?;
        head.evidence = hash;
        head.public.restore()?;
        for (series, path) in &head.paths {
            head.commitment.path(series, path);
        }
        for (key, agreement) in &head.agreement {
            head.commitment.agreement(key, agreement);
        }
        let mut digest = [0; 32];
        input.read_exact(&mut digest)?;
        if digest != head.digest() || input.read(&mut [0])? != 0 {
            return Err(malformed());
        }
        Ok(head)
    }
}
