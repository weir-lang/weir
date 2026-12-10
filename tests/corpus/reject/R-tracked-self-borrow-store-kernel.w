// corpus.md §5.D R-tracked-self-borrow-store-kernel ❌ R-RegionRef: `x.b = &x.a` stores into a tracked value a borrow of its own storage, which `S`'s glue reads at the release, inside Kernel W (decisions 12630, 12631)
// R-RegionRef clause 3 depends on no release order: the interpreter runs the glue on the value in place and the run is quiet; Kernel W's machine takes every registered value out of its cell first and reports object-liveness.
//~ ERROR R-RegionRef @9
struct S: destruct { a: Int, b: &Int } drop { event("glue"); let _k = *self.b; () }
fn main[al: Alloc]() -> Int {
    let z = 0;
    let t = tracked_arena[al]();
    let x = alloc_ref(t, S { a: 1, b: &z });
    x.b = &x.a;
    destroy t;
    1
}
