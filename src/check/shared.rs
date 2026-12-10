//! `Shared`: a value its copies share until one of them writes it (copy on write).

use std::ops::{Deref, DerefMut};
use std::rc::Rc;

/// A value copies share until one of them writes: a copy costs a count, not the value, and two
/// copies still sharing are the same value (`same`), which a join may take without looking at
/// it. A write through `DerefMut` gives the writer its own value first when others share it.
#[derive(Debug, Default)]
pub(super) struct Shared<T>(Rc<T>);

impl<T> Clone for Shared<T> {
    fn clone(&self) -> Self {
        Shared(Rc::clone(&self.0))
    }
}

impl<T: Clone> Shared<T> {
    /// Whether `a` and `b` are copies of one value no copy has written since.
    pub(super) fn same(a: &Shared<T>, b: &Shared<T>) -> bool {
        Rc::ptr_eq(&a.0, &b.0)
    }
    /// The value, copied only when others still share it.
    pub(super) fn into_inner(self) -> T {
        Rc::unwrap_or_clone(self.0)
    }
}

impl<T> Deref for Shared<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T: Clone> DerefMut for Shared<T> {
    fn deref_mut(&mut self) -> &mut T {
        Rc::make_mut(&mut self.0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Copies share until one writes; the writer's value is its own, the others' unchanged.
    #[test]
    fn copies_share_until_one_writes() {
        let mut a = Shared(Rc::new(vec![1, 2]));
        let b = a.clone();
        assert!(Shared::same(&a, &b));
        a.push(3);
        assert!(!Shared::same(&a, &b));
        assert_eq!((&a[..], &b[..]), (&[1, 2, 3][..], &[1, 2][..]));
        let c = b.clone();
        drop(b);
        assert_eq!(c.into_inner(), vec![1, 2]);
    }
}
