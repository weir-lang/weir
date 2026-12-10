// corpus.md §5.K.58 R-rt-param-owner-alloc ❌ R-BoundSupply: `realtime` code allocates through a pool it is lent and an arena it is handed, whose backings are not in view
// R-Owner clause 7: an owner whose backing is not in view charges `Alloc` at each allocation through it. `gen_new(*p, 1)` and `new[s.alloc]` each run a backing the caller chose (here `al`, whose clause row is `{heap, block, halt}`); the checker built that charge into the owner capability's row but never into the effect (`call_eff` skipped every atom of an owner's capability), so both were accepted. The arena `rt_a` is handed is released where `rt_a` ends, through that backing too: `Free` (R-Owner clause 10, decision 5421; one charge for every use of an owner out of view, `owner_charge`). Unchecked, `effect-row` fires where the pool's backing allocates through the root `Alloc` inside `rt_p`. (kills `replace Checker<'p>::owner_charge -> Option<Atom> with None`) Under `realtime`'s open names that charge is admitted in the body; the summary's entry of the backing makes each call in `main` hand the function the root `Alloc` backing, whose clause row `{heap, block, halt}` `realtime` excludes (R-BoundSupply clause 2, decision 5600), one call per line.
//~ ERROR R-BoundSupply @16
//~ ERROR R-BoundSupply @18
//~ UNCHECKED violation effect-row
struct V: forget { x: Int }
fn rt_p(p: &mut Pool[Int]) -> Int within realtime {
    let g = gen_new(*p, 1);
    1
}
fn rt_a(s: Arena) -> Int within realtime {
    with s { let v = new[s.alloc] V { x: 2 }; let r = v.x; forget v; r }
}
fn main[al: Alloc]() -> Int {
    let p = pool[al]();
    let n = rt_p(&mut p);
    destroy p;
    n +% rt_a(arena[al]())
}
