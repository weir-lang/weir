// corpus.md §5.W.19 R-oncecell-stores-lock ❌ R-UnsafeScope: `&c.stores` lends the cell's `Mutex` field outside `unsafe`, and a `Mutex` is written through `&` (decision 2282)
// R-oncecell-state-borrow's neighbour through the other synchronised field kind: locking `stores` would let safe code replace the slot address the cell's `unsafe` code keeps there. Nothing in the run reads `stores`, so no monitor fires.
//~ ERROR R-UnsafeScope @8
use std::cell::{OnceCell::new as once_new, OnceCell::try_set as once_try_set};
fn main[a: Alloc, f: Free]() -> Int {
    let c = once_new<Int>[a]();
    let s = match once_try_set<Int>(&c, 4) { Ok(_) => 1, Err(v) => v };
    let l = &c.stores;
    destroy[f] c;
    s
}
