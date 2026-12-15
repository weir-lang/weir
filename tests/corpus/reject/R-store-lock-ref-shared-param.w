// corpus.md §5.L.4 R-store-lock-ref-shared-param ❌ R-Store, R-Escape: a callee locks the `Mutex` behind its `&Ref[r]` parameter and stores a borrow there; its caller hands a copied handle and a borrow of a block local
// Behind an `&` a handle's payload is storage every copy reaches, so a `Mutex` holding a borrow there is writable (`interior_mut_borrow_in`; decision 14882); the callee's lock stores into region `r`, which no owner binds there (R-Store clause 3), and the call stores into `a`. Unchecked, the read through `c` fires.
//~ ERROR R-Store @7
//~ ERROR R-Escape @17
//~ UNCHECKED violation borrow-liveness
fn put_r<r: region>[Lock: Lock](h: &Ref[r] Mutex[Option<&Int>], v: &Int) -> Unit {
    Lock.with_lock(&**h, |o: &mut Option<&Int>| -> Unit {
        *o = Some<&Int>(v);
    });
}
fn main[Lock: Lock, Alloc: Alloc]() -> Int {
    let a = arena[Alloc]();
    let c: Ref[a] Mutex[Option<&Int>] = alloc_ref(a, mutex<Option<&Int>>(None<&Int>()));
    {
        let x = 5;
        let h = c;
        put_r[Lock](&h, &x);
    };
    let _y = 9;
    Lock.with_lock(&*c, |o: &mut Option<&Int>| -> Int {
        match *o {
            Some(r) => *r,
            None => 0,
        }
    })
}
