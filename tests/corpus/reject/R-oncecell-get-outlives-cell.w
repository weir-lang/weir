// corpus.md §5.W.19 R-oncecell-get-outlives-cell ❌ R-Escape: the borrow `once_get` lends depends on the cell (`-> Option<&{c} T>`), so a read after `destroy c` is a use of a destroyed value
// Unchecked, the read goes through the slot the glue freed: the `raw` monitor reports it.
//~ ERROR R-Escape @10
//~ UNCHECKED violation raw
use std::cell::{OnceCell::new as once_new, OnceCell::try_set as once_try_set, OnceCell::get as once_get};
fn main[al: Alloc, f: Free]() -> Int {
    let c = once_new<Int>[al]();
    let r = match once_try_set<Int>(&c, 1) { Ok(_) => once_get<Int>(&c), Err(v) => None<&Int> };
    destroy[f] c;
    match r { Some(x) => *x, None => 0 }
}
