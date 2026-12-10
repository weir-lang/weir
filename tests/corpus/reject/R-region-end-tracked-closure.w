// corpus.md §5.K.15 R-region-end-tracked-closure ❌ R-Escape
// A closure stores `W[a]` into the captured `t`, and its region `a` ends with the closure's body (`}`) while `main` still holds `t` (decision 314).
//~ ERROR R-Escape @14
//~ ERROR R-Escape @16
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
struct W: destruct { b: Box[home] P } drop { event("w") }
fn main[pr: Process, al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let f = || -> Unit {
        let a = arena[al]();
        let w = with a { W { b: new[a.alloc] P { x: 1 } } };
        alloc_ref(t, w);
    };
    f();
    pr.abort()
}
