// corpus.md §5.O.5 A-migrate-tracked-owner-portable ✅ As R-migrate-tracked-owner-held with `t` storing only a portable `X`

// An owner whose release list names only portable types moves with the task: its release runs `X`'s glue on the other thread.
//~ OUTCOME value ()
//~ TRACE x
struct X: destruct { x: Int } drop { event("x") }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    alloc_ref(t, X { x: 1 });
    with io = WorkStealing { io.readable() };
    destroy t
}
//| struct X { x: Int } drop { event("x") }
//| fn main() with Alloc {
//|     let t = tracked_arena();
//|     alloc_ref(t, X { x: 1 });
//|     with io = WorkStealing { io.readable() };
//|     destroy t
//| }
