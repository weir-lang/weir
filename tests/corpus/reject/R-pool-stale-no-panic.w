// corpus.md §5.D.1 R-pool-stale-no-panic ❌ R-GenCheck
// `gen_get` on a `Gen` handle may find a stale generation after `gen_free`, so calling `gen_get` without a `[pa: Panic]` capability is rejected by R-GenCheck (`UNCHECKED violation generation` when the freed handle is dereferenced).
//~ ERROR R-GenCheck @10
//~ UNCHECKED violation generation
struct Item: forget copy { v: Int }
fn read_stale[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, Item { v: 7 });
    let _ = gen_free[pn](p, g);
    let x = gen_get(g).v;
    destroy p;
    x
}
fn main[al: Alloc, pn: Panic]() -> Int {
    read_stale[al, pn]()
}
