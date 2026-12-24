// corpus.md §5.K.34 R-leak-ref-pool ❌ R-RegionRef (R-GenCheck clause 2): `leak_ref` on a `Pool` owner is R-RegionRef, as `alloc_ref` is: a pool's blocks are its nodes
//~ ERROR R-RegionRef @5
fn main[al: Alloc]() -> Int {
    let p = pool[al]();
    let r = leak_ref(p, 7);
    let n = *r;
    destroy p;
    n
}
