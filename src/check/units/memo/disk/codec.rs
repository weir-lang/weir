//! Values in a function certificate. One field list determines both directions and the digest.

use super::{Reader, Writer};
use crate::check::vecset::VecSet;
use crate::syntax::{FileId, ItemId, Span};
use std::collections::{BTreeMap, BTreeSet};

pub(super) trait Wire: Sized {
    fn put(&self, w: &mut Writer);
    fn get(r: &mut Reader<'_>) -> Option<Self>;
}

macro_rules! record {
    ($ty:ident { $($field:ident),+ $(,)? }) => {
        impl Wire for $ty {
            fn put(&self, w: &mut Writer) {
                let Self { $($field),+ } = self;
                $($field.put(w);)+
            }
            fn get(r: &mut Reader<'_>) -> Option<Self> {
                Some(Self { $($field: Wire::get(r)?),+ })
            }
        }
    };
}

// Tag, tuple fields and named fields have one declaration across both directions.
macro_rules! variants {
    ($ty:ident $($depth:ident)? { $(
        $tag:literal => $v:ident $(($($x:ident),+))? $({$($field:ident),+})?
    ),+ $(,)? }) => {
        impl Wire for $ty {
            fn put(&self, w: &mut Writer) {
                match self {
                    $(Self::$v $(($($x),+))? $({$($field),+})? => {
                        w.0.push($tag);
                        $($($x.put(w);)+)?
                        $($($field.put(w);)+)?
                    })+
                }
            }
            fn get(r: &mut Reader<'_>) -> Option<Self> {
                let read = |r: &mut Reader<'_>| Some(match u8::get(r)? {
                    $($tag => Self::$v
                        $(($(variants!(@field $x r)),+))?
                        $({$($field: Wire::get(r)?),+})?,)+
                    _ => return None,
                });
                variants!(@read r read $($depth)?)
            }
        }
    };
    (@field $x:ident $r:ident) => { Wire::get($r)? };
    (@read $r:ident $read:ident) => { $read($r) };
    (@read $r:ident $read:ident nested) => { $r.nested($read) };
}

macro_rules! integer {
    ($($ty:ty),+) => {$(
        impl Wire for $ty {
            fn put(&self, w: &mut Writer) {
                w.0.extend_from_slice(&self.to_le_bytes());
            }
            fn get(r: &mut Reader<'_>) -> Option<Self> {
                let (n, tail) = r.0.split_first_chunk()?;
                r.0 = tail;
                Some(Self::from_le_bytes(*n))
            }
        }
    )+};
}

integer!(u8, u16, u32, u64, usize, i128);

impl Wire for std::sync::Arc<str> {
    fn put(&self, w: &mut Writer) {
        w.str(self);
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        Some(Self::from(std::str::from_utf8(r.bytes()?).ok()?))
    }
}

impl<T: Wire> Wire for Box<T> {
    fn put(&self, w: &mut Writer) {
        (**self).put(w);
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        Some(Self::new(T::get(r)?))
    }
}

impl Wire for bool {
    fn put(&self, w: &mut Writer) {
        u8::from(*self).put(w);
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        match u8::get(r)? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }
}

impl Wire for String {
    fn put(&self, w: &mut Writer) {
        w.str(self);
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        r.str()
    }
}

impl<T: Wire> Wire for Option<T> {
    fn put(&self, w: &mut Writer) {
        self.is_some().put(w);
        if let Some(v) = self {
            v.put(w);
        }
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        Some(if bool::get(r)? {
            Some(T::get(r)?)
        } else {
            None
        })
    }
}

impl<A: Wire, B: Wire> Wire for (A, B) {
    fn put(&self, w: &mut Writer) {
        self.0.put(w);
        self.1.put(w);
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        Some((A::get(r)?, B::get(r)?))
    }
}

impl<A: Wire, B: Wire, C: Wire> Wire for (A, B, C) {
    fn put(&self, w: &mut Writer) {
        self.0.put(w);
        self.1.put(w);
        self.2.put(w);
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        Some((A::get(r)?, B::get(r)?, C::get(r)?))
    }
}

impl<T: Wire> Wire for Vec<T> {
    fn put(&self, w: &mut Writer) {
        w.u32(self.len() as u32);
        for v in self {
            v.put(w);
        }
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        r.list(T::get)
    }
}

impl<T: Wire + Ord> Wire for VecSet<T> {
    fn put(&self, w: &mut Writer) {
        w.u32(self.iter().len() as u32);
        for v in self {
            v.put(w);
        }
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        let mut set = Self::new();
        for _ in 0..r.u32()? {
            let v = T::get(r)?;
            if set.iter().next_back().is_some_and(|last| *last >= v) {
                return None;
            }
            set.insert(v);
        }
        Some(set)
    }
}

impl<T: Wire + Ord> Wire for BTreeSet<T> {
    fn put(&self, w: &mut Writer) {
        w.u32(self.len() as u32);
        for v in self {
            v.put(w);
        }
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        let mut set = Self::new();
        for _ in 0..r.u32()? {
            let v = T::get(r)?;
            if set.last().is_some_and(|last| *last >= v) {
                return None;
            }
            set.insert(v);
        }
        Some(set)
    }
}

impl<K: Wire + Ord, V: Wire> Wire for BTreeMap<K, V> {
    fn put(&self, w: &mut Writer) {
        w.u32(self.len() as u32);
        for (k, v) in self {
            k.put(w);
            v.put(w);
        }
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        let mut map = Self::new();
        for _ in 0..r.u32()? {
            let k = K::get(r)?;
            if map.last_key_value().is_some_and(|(last, _)| *last >= k) {
                return None;
            }
            map.insert(k, V::get(r)?);
        }
        Some(map)
    }
}

record!(Span { file, item, lo, hi });

impl Wire for ItemId {
    fn put(&self, w: &mut Writer) {
        self.0.put(w);
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        Some(Self(u32::get(r)?))
    }
}

impl Wire for FileId {
    fn put(&self, w: &mut Writer) {
        match self {
            Self::Prelude => false.put(w),
            Self::User(n) => {
                true.put(w);
                n.put(w);
            }
        }
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        Some(if bool::get(r)? {
            Self::User(u32::get(r)?)
        } else {
            Self::Prelude
        })
    }
}
