// corpus.md §5.D.1 R-pool-free-no-panic ❌ R-GenCheck
// `gen_free` on a `Gen` handle may find a stale generation on a double free, so calling `gen_free` without a `[pa: Panic]` capability is rejected by R-GenCheck (`UNCHECKED violation generation` on the second free).
//~ ERROR R-GenCheck @10
//~ UNCHECKED violation generation
struct Item: forget copy { v: Int }
fn double_free[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, Item { v: 7 });
    let _ = gen_free[pn](p, g);
    let second = gen_free(p, g);
    destroy p;
    second.v
}
fn main[al: Alloc, pn: Panic]() -> Int {
    double_free[al, pn]()
}
