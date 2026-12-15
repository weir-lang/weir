// corpus.md §5.L.4 R-store-lock-two-arenas-q ❌ R-Escape: R-store-lock-two-arenas-p with the holder's fields swapped, the handle locked through `mx = &*h.q` now the second field
// The verdict does not depend on which field holds the handle that outlives the block (decision 14889). Unchecked, the read through `c1` after the block fires.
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
        let h = S<Ref[a2] Mutex[Option<&Int>], Ref[a1] Mutex[Option<&Int>]> { p: c2, q: c1 };
        let mx = &*h.q;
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
