// corpus.md §5.W.19 R-oncecell-set-without-panic ❌ W-Arity: `once_set` takes the `Panic` it performs when the cell is set already, so code with no `Panic` to hand it sets a cell twice only through `once_try_set`
// Static only: the unchecked run reaches the call with no capability (`ill-formed`).
//~ ERROR W-Arity @9
//~ ERROR W-Arity @10
//~ UNCHECKED ill-formed
use std::cell::{OnceCell::new as once_new, OnceCell::set as once_set};
fn main[al: Alloc, f: Free]() -> Int {
    let c = once_new<Int>[al]();
    once_set<Int>(&c, 1);
    once_set<Int>(&c, 2);
    destroy[f] c;
    0
}
