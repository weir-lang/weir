// corpus.md §5.W.19 R-oncecell-state-borrow ❌ R-UnsafeScope: `&c.state` lends the cell's state word outside `unsafe`, and an `Atomic` is written through `&`: storing 2 says the slot is set when it was never written (decision 2282)
// R-UnsafeScope clause 6 kept assignment and `&mut` of a raw-holding struct's fields inside `unsafe`, but a shared borrow of a synchronised field (an `Atomic`, a `Mutex`) lends a write as well. Unchecked, `once_get` sees 2, lends the slot and the read finds it uninitialised: the `raw` monitor reports it.
//~ ERROR R-UnsafeScope @8
//~ UNCHECKED violation raw
use std::cell::{OnceCell::new as once_new, OnceCell::get as once_get};
fn main[a: Alloc, f: Free]() -> Int {
    let c = once_new<Int>[a]();
    atomic_store(&c.state, 2u8, Release);
    let v = match once_get<Int>(&c) { Some(x) => *x, None => 0 };
    destroy[f] c;
    v
}
