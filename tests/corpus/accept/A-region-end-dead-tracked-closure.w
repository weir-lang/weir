// corpus.md §5.K.15 A-region-end-dead-tracked-closure ✅ As R-region-end-dead-tracked-closure without `destroy a`: the closure halts before region `a` is released
// A captured `t` counts only where the owner of a region its type names ended on the path (decision 314).
//~ OUTCOME halt "abort"
struct P: forget { x: Int }
struct W: destruct { b: Box[home] P } drop { event("w") }
fn main[pr: Process, al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let f = || -> Unit {
        {
            let a = arena[al]();
            let w = with a { W { b: new[a.alloc] P { x: 1 } } };
            alloc_ref(t, w); pr.abort()
        };
    };
    f();
    pr.abort()
}
