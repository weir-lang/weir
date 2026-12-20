// corpus.md §5.L.4 R-store-lock-rc-lent-handle-other-arena ❌ R-Store, R-Escape: an `Rc` cell holds a `Mutex` and a `Ref` into an arena declared before the block; the callback locked through `mx = &(*o).a` stores a borrow of a block local
// `mx`'s loan names the handle `o`, so the payload lies in `o`'s cell, where no borrow is confined (R-Store clause 2); a `Mutex` past the other handle in that cell is not the one locked, so no store lands in the outer arena (decision 12634).
//~ ERROR R-Escape @14
//~ ERROR R-Store @14
struct H: forget { m: Mutex[Option<&Int>] }
struct Two<A, B>: forget { a: A, b: B }
fn main[al: Alloc, lk: Lock]() -> Int {
    let t2 = arena[al]();
    let q = alloc_ref(t2, H { m: mutex<Option<&Int>>(None<&Int>()) });
    {
        let x = 5;
        let o: Rc[_] Two<Mutex[Option<&Int>], Ref[t2] H> = rc[al](Two<Mutex[Option<&Int>], Ref[t2] H> { a: mutex<Option<&Int>>(None<&Int>()), b: q });
        let mx = &(*o).a;
        lk.with_lock(mx, |p: &mut Option<&Int>| -> Unit { *p = Some<&Int>(&x); });
        destroy o;
    };
    lk.with_lock(&(*q).m, |p: &mut Option<&Int>| -> Int {
        match *p {
            Some(r) => *r,
            None => 0,
        }
    })
}
