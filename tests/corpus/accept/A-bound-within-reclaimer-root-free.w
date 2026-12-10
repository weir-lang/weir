// corpus.md §5.J A-bound-within-reclaimer-root-free ✅ R-BoundSupply: a `within` block within `names only {Free} ground {heap, block, halt}` reclaims a `Reclaimer` through the root `Free`, whose clause row `{halt}` it admits (decision 6840)
// R-bound-within-reclaimer-caprow's root form: the reclaim frees the retired box through the root `Free` inside the block, which holds that capability's row (R-BoundSupply clause 7); without `halt` in the limit the block is rejected. Value 1.
//~ OUTCOME value 1
use std::retire::{Reclaimer, Reclaimer::new as rc_new, Reclaimer::retire as rc_retire, Reclaimer::reclaim as rc_reclaim};
struct N: forget { k: Int }
limit soft = names only {Free} ground {heap, block, halt};
fn main[al: Alloc, fr: Free]() -> Int {
    let rc = rc_new<Box[heap] N>[al](2usize);
    match rc_retire<Box[heap] N>(&mut rc, new[al] N { k: 1 }) { Some(v) => { destroy[fr] v }, None => {} };
    within soft { rc_reclaim<Box[heap] N>[fr](&mut rc) };
    destroy[fr] rc;
    1
}
