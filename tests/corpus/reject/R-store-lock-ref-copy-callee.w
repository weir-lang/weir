// corpus.md §5.L.4 R-store-lock-ref-copy-callee ❌ R-Escape: a callee storing through its `&Mutex` parameter is handed `&*h` of a copied `Ref` handle and a borrow of a block local; the arena and the other copy outlive the block
// The store lands in the region's storage, its binder `a` gaining the borrow (R-Store clause 3; decision 14881). Unchecked, the read through `c` after the block fires.
//~ ERROR R-Escape @17
//~ UNCHECKED violation borrow-liveness
fn put[Lock: Lock](m: &Mutex[Option<&Int>], v: &Int) -> Unit {
    Lock.with_lock(m, |o: &mut Option<&Int>| -> Unit {
        *o = Some<&Int>(v);
    });
}

fn main[Lock: Lock, Alloc: Alloc]() -> Int {
    let a = arena[Alloc]();
    let c: Ref[a] Mutex[Option<&Int>] = alloc_ref(a, mutex<Option<&Int>>(None<&Int>()));
    {
        let x = 5;
        let h = c;
        put[Lock](&*h, &x);
    };
    let _y = 9;
    Lock.with_lock(&*c, |o: &mut Option<&Int>| -> Int {
        match *o {
            Some(r) => *r,
            None => 0,
        }
    })
}
