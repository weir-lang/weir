// corpus.md §5.D.1 R-pool-foreign-handle ❌ R-GenCheck, W-Type
// A `Gen[p] T` handle belongs to pool owner `p`; passing a handle of pool `q` to `gen_free(p, g)` or `gen_live(p, g)` is W-Type (`UNCHECKED violation generation` when `gen_free` runs without `[pa]` on the foreign handle).
//~ ERROR W-Type @12
//~ ERROR W-Type @20
//~ ERROR R-GenCheck @22
//~ ERROR W-Type @22
//~ UNCHECKED violation generation
struct Item: forget copy { v: Int }
struct A: destruct { x: Int } drop { event("a") }
struct B: destruct { x: Int } drop { event("b") }
fn join_different_pools(c: Bool, a: Gen[_] Pool[A], b: &Pool, gb: Gen[b] Pool[B]) -> Unit {
    let _x = if c { a } else { gb };
    ()
}
fn main[al: Alloc]() -> Int {
    let p = pool[al]();
    let q = pool[al]();
    let _gp = gen_new(p, Item { v: 1 });
    let g = gen_new(q, Item { v: 3 });
    let live = gen_live(p, g);
    if live { destroy q; destroy p; return 99 } else { () };
    let x = gen_free(p, g).v;
    destroy q;
    destroy p;
    x
}
