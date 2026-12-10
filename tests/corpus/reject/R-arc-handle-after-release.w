// corpus.md §5.D.2 R-arc-handle-after-release ❌ R-Escape: `destroy[] b` after `destroy t` uses an `Arc` handle into the released tracked arena (decision 777)
// As R-rc-handle-after-release: unchecked, the release ran the cell's glue and the handle finds it destroyed (object-liveness).
//~ ERROR R-Escape @10
//~ UNCHECKED violation object-liveness
struct B: destruct { x: Int } drop { event("b") }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let b = with t { arc[t.alloc](B { x: 1 }) };
    destroy t;
    destroy[] b
}
