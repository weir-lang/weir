// corpus.md §5.K.15 A-region-end-dead-tracked ✅ The block that stores `W[a]` into `t` ends dead (`pr.abort()`), so `t: Tracked[W[a]]` never outlives region `a`

// `outlives_region` skips a dead flow. (kills `src/check/block.rs:298:22: replace || with &&`)
//~ OUTCOME halt "abort"
struct P: forget { x: Int }
struct W: destruct { b: Box[home] P } drop { event("w") }
fn main[pr: Process, al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    {
        let a = arena[al]();
        let w = with a { W { b: new[a.alloc] P { x: 1 } } };
        alloc_ref(t, w);
        pr.abort()
    };
    1
}
//| { let a = arena(); let w = with a { W { b: new[a.alloc] P { x: 1 } } }; alloc_ref(t, w); pr.abort() };
