// corpus.md §5.W.19 A-oncecell-fields-read ✅ R-UnsafeScope: R-oncecell-state-borrow's neighbours: reading a raw-holding struct's plain field (`c.data`, a `Ptr`, copied), borrowing the cell whole, and borrowing its state word inside `unsafe` are safe or the `unsafe` code's (decision 2282)
// Only a shared borrow of a synchronised field outside `unsafe` lends a write: the load inside `unsafe` reads the state (2 once set), and `once_get` through the whole-cell borrow reads the value.
//~ OUTCOME value 27
use std::cell::{OnceCell::new as once_new, OnceCell::try_set as once_try_set, OnceCell::get as once_get};
fn main[a: Alloc, f: Free]() -> Int {
    let c = once_new<Int>[a]();
    let p = c.data;
    let whole = &c;
    let s = match once_try_set<Int>(whole, 5) { Ok(_) => 0, Err(v) => v };
    let st = atomic_load(unsafe { &c.state }, Acquire);
    let v = match once_get<Int>(&c) { Some(x) => *x, None => 100 };
    destroy[f] c;
    from<u8, Int>(st) *% 10 +% s +% v +% if ptr_is_null(p) { 100 } else { 2 }
}
