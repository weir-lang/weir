// corpus.md §5.D.2 A-arc-clone-outlives-original ✅ `arc_clone` of an `Arc` whose original is destroyed first: the clone keeps the cell alive and the glue runs at its drop (decision 775)
// As A-rc-clone-outlives-original for `Arc`: the clone depends on the referent's origins, not the borrow's. Value 1, trace `glue`.
//~ OUTCOME value 1
//~ TRACE glue
struct S: destruct { v: Int } drop { event("glue") }
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arc[al](S { v: 1 });
    let b = arc_clone(&a);
    destroy a;
    let v = (*b).v;
    destroy b;
    v
}
//| struct S { v: Int } drop { event("glue") }
//| fn main() -> Int with Alloc {
//|     let b = { let a = arc(S { v: 1 }); arc_clone(&a) };
//|     b.v
//| }
