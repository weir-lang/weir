// corpus.md §5.L.4 R-store-lock-two-arenas-p ❌ R-Escape: a holder holds `Ref`s into two arenas, the one locked through `mx = &*h.p` declared before the block and the other inside it; the callback stores a borrow of a block local
// Every handle the holder holds in place with a `Mutex` the `&Mutex` may point into is a place the payload may lie, and each is stored into, whatever the fields' order (R-Store clause 3; decision 14889; R-store-lock-two-arenas-q swaps them). Unchecked, the read through `c1` after the block fires.
//~ ERROR R-Escape @20
//~ UNCHECKED violation borrow-liveness
struct S<A, B>: destruct {
    p: A,
    q: B,
}

fn main[Alloc: Alloc, Lock: Lock]() -> Int {
    let a1 = arena[Alloc]();
    let n1: Option<&Int> = None<&Int>();
    let c1 = alloc_ref(a1, mutex<Option<&Int>>(n1));
    {
        let x = 5;
        let a2 = arena[Alloc]();
        let c2 = alloc_ref(a2, mutex<Option<&Int>>(n1));
        let h = S<Ref[a1] Mutex[Option<&Int>], Ref[a2] Mutex[Option<&Int>]> { p: c1, q: c2 };
        let mx = &*h.p;
        Lock.with_lock(mx, |o: &mut Option<&Int>| -> Unit {
            *o = Some<&Int>(&x);
        });
    };
    let _y = 9;
    Lock.with_lock(&*c1, |o: &mut Option<&Int>| -> Int {
        match *o {
            Some(r) => *r,
            None => 0,
        }
    })
}
