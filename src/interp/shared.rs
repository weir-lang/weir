//! `Shared`: a payload values share, with no reference count or address to read.

use std::ops::Deref;
use std::sync::Arc;

/// A value's payload shared by every copy of the value, a checkpoint's and every run restored
/// from it included (`run.rs` `Checkpoint`): what holds it is the run's state, not this, since a
/// checkpoint's clone changes the count and keeps the address. The field is private to this
/// module, so no other code reads either.
#[derive(Clone)]
pub(super) struct Shared<T>(Arc<T>);

impl<T> Shared<T> {
    pub(super) fn new(x: T) -> Self {
        Shared(Arc::new(x))
    }
}

impl<T> Deref for Shared<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.0
    }
}
