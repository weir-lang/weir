// corpus.md §5.V R-binder-owner-spelled-heap ❌ W-Name An arena owner bound as `heap`: a written type reads `heap` as the root's region before any binder, so the owner's own region is unwritable; W-Name blames the binder (decision 3790)
// Accepted before decision 3790 (nothing here writes the region), and outside a type that names it the program runs clean: no monitor protects it. A type naming it was rejected only at that use, as in R-binder-region-param-spelled-heap.
//~ ERROR W-Name @6
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let heap = arena[al]();
    let q = alloc_ref(heap, P { x: 1 });
    q.x
}
