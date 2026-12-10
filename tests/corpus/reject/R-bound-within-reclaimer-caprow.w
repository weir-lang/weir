// corpus.md §5.J R-bound-within-reclaimer-caprow ❌ R-BoundSupply: a `within` block within `names only {Free} ground {heap, block, halt}` reclaims an in-view `Reclaimer` through a `Free` handler whose clause calls a row-less extern (decision 6840)
// The reclaim runs the retired box's glue inside the block, freeing through `f`: the capability the block uses from outside it is handed to it, held by its closed clause row `{foreign}` (R-BoundSupply clauses 1, 7), as a limited callee handed `f` holds it. Unchecked, `effect-row` fires inside the block at the clause's extern call.
//~ ERROR R-BoundSupply @14
//~ UNCHECKED violation effect-row
use std::retire::{Reclaimer, Reclaimer::new as rc_new, Reclaimer::retire as rc_retire, Reclaimer::reclaim as rc_reclaim};
extern "C" fn poke(a: Int) -> Int { a }
handler Lf[up: Free] for Free region up { tail free(m: Mem[_]) { poke(1); up.free(m) } }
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
