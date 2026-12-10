// corpus.md §5.K.15 R-region-end-dead-tracked-destroyed ❌ R-Escape
// As A-region-end-dead-tracked with `destroy a` before the halt: `t: Tracked[W[a]]` holds `w`'s box when region `a` is released (hole H18)
//~ ERROR R-Escape @13
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
struct W: destruct { b: Box[home] P } drop { event("w") }
fn main[pr: Process, al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    {
        let a = arena[al]();
        let w = with a { W { b: new[a.alloc] P { x: 1 } } };
        alloc_ref(t, w);
        destroy a; pr.abort()
    };
    1
}
