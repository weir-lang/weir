// corpus.md §5.K.33 A-pool-freed-node-outlives-release ✅ a node `gen_free` moved out of a pool is its caller's: `destroy p` neither destroys nor judges it, and the caller destroys it after the release
// (kills `src/interp/region.rs:137:26: replace == with != in M<'a, 'p, 't>::place_in`) `gen_free` takes the node out of `p`'s destructor list (`tracked_at`), so the release runs no glue and the later `destroy d` runs `D`'s; with the slot index unrecorded the release would run it too and `destroy d` would find it destroyed. Before this case the release judged the moved-out node as still in `p` (explicit-drop on a checker-accepted program). Value `()`, trace `released, d`.
//~ OUTCOME value ()
//~ TRACE released, d
struct D: destruct { v: Int } drop { event("d") }
fn main[al: Alloc, pn: Panic]() -> Unit {
    let p = pool[al]();
    let g: Gen[p] D = gen_new(p, D { v: 1 });
    let d = gen_free[pn](p, g);
    destroy p;
    event("released");
    destroy d
}
