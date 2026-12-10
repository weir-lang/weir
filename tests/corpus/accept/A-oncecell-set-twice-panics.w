// corpus.md §5.W.19 A-oncecell-set-twice-panics ✅ R-PanicSite: `once_set[p]` on a set cell performs `p.panic` with the rejected value still live, so its bound asks `p.panic: terminal` (W-ExplicitDrop; a `raise` handler's code calls `once_try_set`)
// The root `Panic` halts with the message; the second box is never destroyed (the process ends), the first's glue does not run either.
//~ OUTCOME halt "a `OnceCell` is set twice"
//~ TRACE fatal:a `OnceCell` is set twice
use std::cell::{OnceCell::new as once_new, OnceCell::set as once_set};
struct P: destruct { v: Int } drop { if self.v == 2 { event("second") } else { event("first") } }
fn main[al: Alloc, f: Free, p: Panic]() -> Int {
    let c = once_new<Box[heap] P>[al]();
    once_set<Box[heap] P>[p](&c, new[al] P { v: 1 });
    once_set<Box[heap] P>[p](&c, new[al] P { v: 2 });
    destroy[f] c;
    0
}
