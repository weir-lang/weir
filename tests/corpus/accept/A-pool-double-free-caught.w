// corpus.md §5.D.1 A-pool-double-free-caught ✅ R-GenCheck
// Freeing a `Gen` handle with `gen_free[pa]` bumps its slot's generation (and a subsequent `gen_new` reuses the slot at the new generation), so a second `gen_free[pa]`, `gen_get[pa]` or `gen_set[pa]` on the old handle performs `pa.panic("stale pool handle")`, caught by a `raise` `Panic` handler.
//~ OUTCOME value 25
//~ TRACE freed_10, stale pool handle, stale pool handle, stale pool handle
struct Item: forget copy { v: Int }
handler CatchStale for Panic {
    raise panic(m: Str) { event(m); Item { v: 0 } }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let q = pool[al]();
    let gq = gen_new(q, Item { v: 1 });
    let g1 = gen_new(p, Item { v: 10 });
    let first = gen_free[pn](p, g1);
    if first.v == 10 {
        if gen_live(p, g1) { () } else if gen_live(q, gq) { event("freed_10") } else { () }
    } else {
        ()
    };
    // Reuse the freed slot for g2 at generation 2; g1 (generation 1) stays stale.
    let g2 = gen_new(p, Item { v: 25 });
    let second_free = with pa = CatchStale { gen_free[pa](p, g1) };
    let stale_get = with pa = CatchStale { gen_get[pa](g1) };
    let stale_set = with pa = CatchStale { gen_set[pa](g1, Item { v: 99 }) };
    let live_val = gen_get[pn](g2).v;
    destroy q;
    destroy p;
    second_free.v +% stale_get.v +% stale_set.v +% live_val
}
