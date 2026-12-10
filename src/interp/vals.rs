//! The small vectors a call builds on every step: its operand values (`Vals`) and its
//! capability arguments (`Ids`), each held inline up to the count most calls have, so such a
//! call allocates nothing for them, and in a heap vector past it.

use super::{Id, Value};

/// Operand values, in order: at most two inline, any more in a vector, as `with_capacity` was
/// told when the operands were counted.
#[derive(Clone)]
pub(super) enum Vals<'p> {
    Few(u8, [Value<'p>; 2]),
    Many(Vec<Value<'p>>),
}

impl<'p> Vals<'p> {
    /// Room for `n` values.
    pub(super) fn with_capacity(n: usize) -> Self {
        match n {
            0..=2 => Vals::Few(0, [Value::Unit, Value::Unit]),
            _ => Vals::Many(Vec::with_capacity(n)),
        }
    }

    /// Just `v`.
    pub(super) fn one(v: Value<'p>) -> Self {
        Vals::Few(1, [v, Value::Unit])
    }

    /// Appends `v`; a `Few` holds at most two.
    pub(super) fn push(&mut self, v: Value<'p>) {
        match self {
            Vals::Few(n, a) => {
                a[usize::from(*n)] = v;
                *n += 1;
            }
            Vals::Many(vs) => vs.push(v),
        }
    }

    /// Removes the last value.
    pub(super) fn pop(&mut self) -> Option<Value<'p>> {
        match self {
            Vals::Few(n, a) => {
                *n = n.checked_sub(1)?;
                Some(std::mem::replace(&mut a[usize::from(*n)], Value::Unit))
            }
            Vals::Many(vs) => vs.pop(),
        }
    }

    /// The values as a vector, for the operations that keep or grow them.
    pub(super) fn into_vec(self) -> Vec<Value<'p>> {
        match self {
            Vals::Few(n, a) => a.into_iter().take(usize::from(n)).collect(),
            Vals::Many(vs) => vs,
        }
    }
}

impl<'p> std::ops::Deref for Vals<'p> {
    type Target = [Value<'p>];
    fn deref(&self) -> &[Value<'p>] {
        match self {
            Vals::Few(n, a) => &a[..usize::from(*n)],
            Vals::Many(vs) => vs,
        }
    }
}

impl<'p> std::ops::DerefMut for Vals<'p> {
    fn deref_mut(&mut self) -> &mut [Value<'p>] {
        match self {
            Vals::Few(n, a) => &mut a[..usize::from(*n)],
            Vals::Many(vs) => vs,
        }
    }
}

impl<'p> From<Vec<Value<'p>>> for Vals<'p> {
    fn from(vs: Vec<Value<'p>>) -> Self {
        Vals::Many(vs)
    }
}

impl<'p> IntoIterator for Vals<'p> {
    type Item = Value<'p>;
    type IntoIter = IntoVals<'p>;
    fn into_iter(self) -> IntoVals<'p> {
        match self {
            Vals::Few(n, a) => IntoVals::Few(a.into_iter().take(usize::from(n))),
            Vals::Many(vs) => IntoVals::Many(vs.into_iter()),
        }
    }
}

/// `Vals`' values, by value, in order.
pub(super) enum IntoVals<'p> {
    Few(std::iter::Take<std::array::IntoIter<Value<'p>, 2>>),
    Many(std::vec::IntoIter<Value<'p>>),
}

impl<'p> Iterator for IntoVals<'p> {
    type Item = Value<'p>;
    fn next(&mut self) -> Option<Value<'p>> {
        match self {
            IntoVals::Few(it) => it.next(),
            IntoVals::Many(it) => it.next(),
        }
    }
}

/// Capability arguments, in order: at most two inline, any more in a vector.
#[derive(Clone)]
pub(super) enum Ids {
    Few(u8, [Id; 2]),
    Many(Vec<Id>),
}

impl Ids {
    /// None.
    pub(super) const NONE: Ids = Ids::Few(0, [0; 2]);

    /// Just `i`.
    pub(super) fn one(i: Id) -> Ids {
        Ids::Few(1, [i, 0])
    }

    /// Room for `n` ids.
    pub(super) fn with_capacity(n: usize) -> Self {
        match n {
            0..=2 => Ids::NONE,
            _ => Ids::Many(Vec::with_capacity(n)),
        }
    }

    /// Appends `i`; a `Few` holds at most two.
    pub(super) fn push(&mut self, i: Id) {
        match self {
            Ids::Few(n, a) => {
                a[usize::from(*n)] = i;
                *n += 1;
            }
            Ids::Many(is) => is.push(i),
        }
    }
}

impl std::ops::Deref for Ids {
    type Target = [Id];
    fn deref(&self) -> &[Id] {
        match self {
            Ids::Few(n, a) => &a[..usize::from(*n)],
            Ids::Many(is) => is,
        }
    }
}

impl From<Vec<Id>> for Ids {
    fn from(is: Vec<Id>) -> Self {
        Ids::Many(is)
    }
}
