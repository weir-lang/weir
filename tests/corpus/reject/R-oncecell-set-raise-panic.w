// corpus.md §5.W.19 R-oncecell-set-raise-panic ❌ R-Bound: `once_set[p]` panics with the rejected value live, so its bound asks `p.panic: terminal`; a `raise` handler would unwind past the value without destroying it (W-ExplicitDrop through the bound)
// Unchecked, `Catch`'s `raise` clause abandons the second box: the explicit-drop monitor reports it.
//~ ERROR R-Bound @11
//~ UNCHECKED violation explicit-drop
use std::cell::{OnceCell::new as once_new, OnceCell::set as once_set};
struct P: destruct { v: Int } drop { event("glue") }
handler Catch for Panic { raise panic(m: Str) { 0 } }
fn main[al: Alloc, f: Free, p: Panic]() -> Int {
    let c = once_new<Box[heap] P>[al]();
    once_set<Box[heap] P>[p](&c, new[al] P { v: 1 });
    let n = with q = Catch { once_set<Box[heap] P>[q](&c, new[al] P { v: 2 }); 1 };
    destroy[f] c;
    n
}
