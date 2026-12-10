// corpus.md §5.K.15 R-region-end-dead-tracked-closure ❌ R-Escape
// As R-region-end-dead-tracked-destroyed inside a closure: `t` is a capture, which the closure does not owe but `main` still holds, so it is live where region `a` is released (decision 314).
//~ ERROR R-Escape @13
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
struct W: destruct { b: Box[home] P } drop { event("w") }
fn main[pr: Process, al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let f = || -> Unit {
        {
            let a = arena[al]();
            let w = with a { W { b: new[a.alloc] P { x: 1 } } };
            alloc_ref(t, w); destroy a; pr.abort()
        };
    };
    f();
    pr.abort()
}
