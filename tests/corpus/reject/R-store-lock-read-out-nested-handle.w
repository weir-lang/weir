// corpus.md §5.L.4 R-store-lock-read-out-nested-handle ❌ R-Escape: a `&Mutex` into an arena declared before the block, reached through a `Ref` an inner arena's target holds, is read out through a helper and locked; the callback stores a borrow of a block local
// The handle `o` is a holder the read-out rule added, not lent, so the payload lies wherever a `Mutex` its target holds in place, through handles, may be the mutex: in the outer arena too, which outlives the borrow (`lock_payload`, R-Store clause 3; decision 14880). Unchecked, the read after the block fires.
//~ ERROR R-Escape @17
//~ UNCHECKED violation borrow-liveness
struct H: forget { m: Mutex[Option<&Int>] }
struct Two<A, B>: forget { a: A, b: B }
fn get2f(s: &&Mutex[Option<&Int>]) -> &Mutex[Option<&Int>] { *s }
fn main[al: Alloc, lk: Lock]() -> Int {
    let t2 = arena[al]();
    let q = alloc_ref(t2, H { m: mutex<Option<&Int>>(None<&Int>()) });
    {
        let x = 5;
        let t = arena[al]();
        let o = alloc_ref(t, Two<Mutex[Option<&Int>], Ref[t2] H> { a: mutex<Option<&Int>>(None<&Int>()), b: q });
        let h: &Mutex[Option<&Int>] = &(*(*o).b).m;
        let mx = get2f(&h);
        lk.with_lock(mx, |p: &mut Option<&Int>| -> Unit { *p = Some<&Int>(&x); });
    };
    lk.with_lock(&(*q).m, |p: &mut Option<&Int>| -> Int {
        match *p {
            Some(r) => *r,
            None => 0,
        }
    })
}
