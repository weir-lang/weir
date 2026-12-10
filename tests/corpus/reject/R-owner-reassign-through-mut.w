// corpus.md §5.O.3 R-owner-reassign-through-mut ❌ W-Type

// An owner cannot be overwritten through any place: `check_assign` rejects an assignment whose place has an owner type, not only an owner `Var`. `*m = arena()` through `m = &mut a` would replace the owner while `r: Ref[a] P` keeps its identity (§8.1). Region-liveness monitor.
//~ ERROR W-Type @11
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, P { x: 1 });
    let m = &mut a;
    *m = arena[al]();
    r.x
}
//| struct P: forget { x: Int }
//| fn main() -> Int {
//|     let a = arena();
//|     let r = alloc_ref(a, P { x: 1 });
//|     let m = &mut a;
//|     *m = arena();
//|     r.x
//| }
