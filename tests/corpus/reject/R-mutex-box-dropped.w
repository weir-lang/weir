// corpus.md §5.K.43 R-mutex-box-dropped ❌ W-ExplicitDrop: a `Mutex` owning a box must be destroyed
// (kills `src/check/index.rs: delete match arm Ty::Mutex(t) in Index<'p>::owns_box_in`) `Mutex[T]` has `T`'s `owns_box` (systems.md §5.3): `m: Mutex[Box[heap] P]` holds no drop glue, but destroying it frees the box, so it must reach a `destroy`.
//~ ERROR W-ExplicitDrop @5
struct P: forget { x: Int }
fn main[al: Alloc[heap]]() -> Int { let m = mutex(new[al] P { x: 3 }); 0 }
