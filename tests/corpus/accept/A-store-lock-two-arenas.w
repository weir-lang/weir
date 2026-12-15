// corpus.md §5.L.4 A-store-lock-two-arenas ✅ value 5: R-store-lock-two-arenas-p with the stored local declared before both arenas: every arena the payload may lie in outlives the borrow
// Each landing judged is a store into a region whose owner outlives what is stored (R-Store clause 3; decision 14889).
//~ OUTCOME value 5
struct S<A, B>: destruct {
    p: A,
    q: B,
}

fn main[Alloc: Alloc, Lock: Lock]() -> Int {
    let x = 5;
    let a1 = arena[Alloc]();
    let n1: Option<&Int> = None<&Int>();
    let c1 = alloc_ref(a1, mutex<Option<&Int>>(n1));
    let a2 = arena[Alloc]();
    let c2 = alloc_ref(a2, mutex<Option<&Int>>(n1));
    {
        let h = S<Ref[a1] Mutex[Option<&Int>], Ref[a2] Mutex[Option<&Int>]> { p: c1, q: c2 };
        let mx = &*h.p;
        Lock.with_lock(mx, |o: &mut Option<&Int>| -> Unit {
            *o = Some<&Int>(&x);
        });
    };
    Lock.with_lock(&*c1, |o: &mut Option<&Int>| -> Int {
        match *o {
            Some(r) => *r,
            None => 0,
        }
    })
}
