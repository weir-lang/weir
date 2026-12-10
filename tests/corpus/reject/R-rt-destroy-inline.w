// corpus.md §5.E R-rt-destroy-inline ❌ R-BoundSupply
// A `realtime` function destroys inline the value its `Reclaimer` has no slot for, so it takes a `Free`, and `main` supplies the root `Free`, whose clause row `{heap, block, halt}` is outside `realtime` (R-BoundSupply clause 1); retiring alone has an empty row.

// --- shared setup ---
use std::retire::{Reclaimer, Reclaimer::new as rc_new, Reclaimer::retire as rc_retire};
struct Patch: forget { id: Int }
// --- case ---
//~ ERROR R-BoundSupply @15
fn cb[fr: Free[heap]](rc: &mut Reclaimer<Box[heap] Patch>[heap], old: Box[heap] Patch) -> Unit within realtime {
    match rc_retire<Box[heap] Patch>(rc, old) { Some(v) => { destroy[fr] v }, None => {} }
}
fn main[alloc: Alloc, fr: Free]() -> Unit {
    let rc = rc_new<Box[heap] Patch>[alloc](4usize);
    let p = new[alloc] Patch { id: 1 };
    cb[fr](&mut rc, p);
    destroy[fr] rc
}
//| fn cb(rc: &mut Reclaimer<Patch>, old: Box<Patch>) within realtime with Free { if let Some(v) = rc.retire(old) { destroy v } }
