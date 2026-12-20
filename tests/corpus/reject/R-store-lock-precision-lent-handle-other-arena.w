// corpus.md §5.L.4 R-store-lock-precision-lent-handle-other-arena ❌ R-Escape: a target in an arena declared inside the block holds a `Mutex` and a `Ref` into an arena declared before it; the callback locked through `mx = &(*o).a` stores a borrow of a block local, which `q`'s mutex is taken to hold too
// A precision cost (decision 15318): the store lands in every holder `mx` reaches (R-Store clause 14), and `o`'s target carries the holder of `q`'s mutex among its origins, which say no field; that mutex is not the one locked, and no monitor fires (value 0 unchecked).
//~ ERROR R-Escape @14
struct H: forget { m: Mutex[Option<&Int>] }
struct Two<A, B>: forget { a: A, b: B }
fn main[al: Alloc, lk: Lock]() -> Int {
    let t2 = arena[al]();
    let q = alloc_ref(t2, H { m: mutex<Option<&Int>>(None<&Int>()) });
    {
        let x = 5;
        let t = arena[al]();
        let o = alloc_ref(t, Two<Mutex[Option<&Int>], Ref[t2] H> { a: mutex<Option<&Int>>(None<&Int>()), b: q });
        let mx = &(*o).a;
        lk.with_lock(mx, |p: &mut Option<&Int>| -> Unit { *p = Some<&Int>(&x); });
    };
    lk.with_lock(&(*q).m, |p: &mut Option<&Int>| -> Int {
        match *p {
            Some(r) => *r,
            None => 0,
        }
    })
}
