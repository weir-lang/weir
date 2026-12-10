// corpus.md §5.J A-bound-within-reclaimer-row ✅ R-BoundSupply: R-bound-within-reclaimer-caprow's neighbour: the `Free` handler only forwards to the root `Free`, so the block reclaiming through it holds the root `Free`'s clause row `{halt}`, which its limit admits (decision 6840)
// The capability the reclaim runs inside the block is held by its closed clause row (R-BoundSupply clause 7), the root `Free`'s with `Free`, within `soft`. Value 1.
//~ OUTCOME value 1
use std::retire::{Reclaimer, Reclaimer::new as rc_new, Reclaimer::retire as rc_retire, Reclaimer::reclaim as rc_reclaim};
handler Lf[up: Free] for Free region up { tail free(m: Mem[_]) { up.free(m) } }
struct N: forget { k: Int }
limit soft = names only {Free} ground {heap, block, halt};
fn main[al: Alloc, fr: Free]() -> Int {
    with f = Lf[fr] {
        let rc = rc_new<Box[heap] N>[al](2usize);
        match rc_retire<Box[heap] N>(&mut rc, new[al] N { k: 1 }) { Some(v) => { destroy[f] v }, None => {} };
        within soft { rc_reclaim<Box[heap] N>[f](&mut rc) };
        destroy[f] rc;
        1
    }
}
