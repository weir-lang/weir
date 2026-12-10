// corpus.md §5.U R-continue-sibling-identity ❌ R-Escape
//~ ERROR R-Escape @20
//~ ERROR R-Escape @22
//~ ERROR R-Escape @25
//~ UNCHECKED violation region-liveness

// An inner block binds `let a = arena()`, stores `W[a]` into `t` and `continue`s out of the block; `t: Tracked[W[a]]` outlives `a` at the exit (R-Escape), and a sibling `let a = arena()` after the `continue` gets a distinct region identity, so `destroy t` uses a value naming the first `a`, which has ended: R-Escape at the use (decision 257; R-DropRow before, for the missing `free⟨a⟩`).
struct P: forget { x: Int }
struct W: destruct { b: Box[home] P } drop { event("w") }
fn main[al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let i = 0;
    loop {
        if i == 0 {
            i = 1;
            let a = arena[al]();
            let w = with a { W { b: new[a.alloc] P { x: 1 } } };
            alloc_ref(t, w);
            continue
        } else {
            let a = arena[al]();
            destroy t;
            break 1
        }
    }
}
