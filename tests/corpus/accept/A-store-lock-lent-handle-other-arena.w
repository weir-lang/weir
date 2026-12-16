// corpus.md §5.L.4 A-store-lock-lent-handle-other-arena ✅ value 0: a target in an arena declared inside the block holds a `Mutex` and a `Ref` into an arena declared before it; the callback locked through `mx = &(*o).a` stores a borrow of a block local
// `mx`'s loan names the handle `o`, so the payload lies in `o`'s target, in the inner arena, which the borrowed local outlives; a `Mutex` past the other handle in that target is not the one locked (R-Store clause 3; decision 12634).
//~ OUTCOME value 0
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
