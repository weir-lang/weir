// corpus.md §5.K.207 A-tracked-peer-borrow-glue-blind-bound ✅ trace one, root: A-tracked-peer-borrow-glue-blind with the value bound by a `let` before it is placed
// A value is refused for a borrow of a peer only where its glue can read one, however it is placed (R-RegionRef clause 3, decision 16630).
//~ TRACE one, root
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity};
struct Root: destruct { d: u8 } drop { event("root") }
struct Kid: destruct { parent: &Root, kids: Buf<u32>[heap] }
fn main[al: Alloc, fr: Free]() -> Unit {
    let kb = buf_with_capacity<u32>[al](1usize);
    let t = tracked_arena[al]();
    let r = alloc_ref(t, Root { d: 1u8 });
    let kid = Kid { parent: &*r, kids: kb };
    let k = alloc_ref(t, kid);
    if k.parent.d == 1u8 { event("one") } else { event("other") };
    destroy t
}
