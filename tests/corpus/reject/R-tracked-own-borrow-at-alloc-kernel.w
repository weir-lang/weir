// corpus.md §5.D R-tracked-own-borrow-at-alloc-kernel ❌ R-RegionRef: R-tracked-peer-borrow-at-alloc inside Kernel W: `alloc_ref(t, S { a: 1, b: &q.n })` with `q` in `t`, `S`'s glue reading `*self.b` (decisions 12630, 12631)
// The interpreter's release runs the younger value's glue first and the run is quiet; Kernel W's machine takes every registered value out of its cell first and reports object-liveness. The clause depends on neither order.
//~ ERROR R-RegionRef @9
struct S: destruct { a: Int, b: &Int } drop { event("glue"); let _k = *self.b; () }
struct Q: forget { n: Int }
fn main[al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let q = alloc_ref(t, Q { n: 4 });
    let y = alloc_ref(t, S { a: 1, b: &q.n });
    destroy t;
    1
}
