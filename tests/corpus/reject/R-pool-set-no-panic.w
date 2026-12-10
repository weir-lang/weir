// corpus.md §5.D.1 R-pool-set-no-panic ❌ R-GenCheck
// `gen_set` on a `Gen` handle may find a stale generation after `gen_free`, so calling `gen_set` without a `[pa: Panic]` capability is rejected by R-GenCheck (`UNCHECKED violation generation` when the freed handle is written).
//~ ERROR R-GenCheck @10
//~ UNCHECKED violation generation
struct Item: forget copy { v: Int }
fn write_stale[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, Item { v: 7 });
    let _ = gen_free[pn](p, g);
    let old = gen_set(g, Item { v: 9 });
    destroy p;
    old.v
}
fn main[al: Alloc, pn: Panic]() -> Int {
    write_stale[al, pn]()
}
