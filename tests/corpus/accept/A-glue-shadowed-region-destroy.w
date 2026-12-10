// corpus.md §5.K.17 A-glue-shadowed-region-destroy ✅ Two `destroy[s.free]` of a tracked arena in two branches, the second `s` shadowing the first

// the region identity is per check, so the glue instance is found again on recheck. Before this decision's fix each recheck made a new `s#uid` identity and instance, without end. Outcome value 1. (decision 126 mutation pass; kills checker non-termination (bug fix))
//~ OUTCOME value 1
struct GF: destruct { x: Int } drop[f: Free] { with io = WorkStealing { io.readable() } }
fn main[al: Alloc]() -> Int {
    if coin() {
        { let s = arena[al](); let t = tracked_arena[al](); let g = alloc_ref(t, GF { x: 1 }); destroy[s.free] t };
    } else {
        { let s = arena[al](); let t = tracked_arena[al](); let g = alloc_ref(t, GF { x: 1 }); destroy[s.free] t };
    };
    1
}
