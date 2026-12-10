// corpus.md §5.D A-tracked-peer-borrow-glue-blind ✅ trace one, root: a tracked value made holding a borrow of a peer beside a `Buf`, whose release runs only the `Buf`'s glue, which cannot see the borrow (decision 12630)
// R-RegionRef clause 3 asks whether glue the release runs can see the borrow (R-Loan clause 1's drop check), not whether the value needs destruction.
//~ TRACE one, root
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity};
struct Root: destruct { d: u8 } drop { event("root") }
struct Kid: destruct { parent: &Root, kids: Buf<u32>[heap] }
fn main[al: Alloc, fr: Free]() -> Unit {
    let kb = buf_with_capacity<u32>[al](1usize);
    let t = tracked_arena[al]();
    let r = alloc_ref(t, Root { d: 1u8 });
    let k = alloc_ref(t, Kid { parent: &*r, kids: kb });
    if k.parent.d == 1u8 { event("one") } else { event("other") };
    destroy t
}
