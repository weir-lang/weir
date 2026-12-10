// corpus.md §5.K.33 R-rc-handle-after-release ❌ R-Escape: `destroy[] b` after `destroy t` uses a handle into the released region; unchecked, the release ran the cell's glue and the handle finds it destroyed (object-liveness)
// (kills `src/interp/region.rs:89:9: replace Region::releasing -> bool with true`) Only a drop during the release itself skips to a decrement for a cell whose glue ran (A-rc-release-glue-ran-handle); after it, the region is released, not releasing, and the drop is a use of a destroyed cell.
//~ ERROR R-Escape @10
//~ UNCHECKED violation object-liveness
struct B: destruct { x: Int } drop { event("b") }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let b = with t { rc[t.alloc](B { x: 1 }) };
    destroy t;
    destroy[] b
}
