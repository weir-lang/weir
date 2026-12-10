//! `NameMap`/`NameSet`: hash tables keyed by declared names, under the Fx hash (rustc's), where
//! short identifiers hash in a few instructions and SipHash's flooding resistance buys nothing.

use crate::fxhash::{FxMap, FxSet};

pub(super) type NameMap<'p, V> = FxMap<&'p str, V>;
pub(super) type NameSet<'p> = FxSet<&'p str>;
/// A set of items under the Fx hash: a `const`'s reach (`ConstGraph::reach`).
pub type ItemSet = FxSet<crate::syntax::ItemId>;
