// corpus.md §5.L.4 R-store-lock-rc-clone-callee ❌ R-Store, R-Escape: a callee storing through its `&Mutex` parameter is handed `&*h` of an `Rc` clone and a borrow of a block local; the original handle outlives the block
// At the call the payload lies past the handle `h` holds in place, in the `Rc` cell every copy reaches (`write_back_owned`'s `cells`, R-Store clause 2; decision 14881). Unchecked, the read after the block fires.
//~ ERROR R-Escape @17
//~ ERROR R-Store @17
//~ UNCHECKED violation borrow-liveness
fn put[Lock: Lock](m: &Mutex[Option<&Int>], v: &Int) -> Unit {
    Lock.with_lock(m, |o: &mut Option<&Int>| -> Unit {
        *o = Some<&Int>(v);
    });
}

fn main[Alloc: Alloc, Lock: Lock]() -> Int {
    let c: Rc[_] Mutex[Option<&Int>] = rc[Alloc](mutex<Option<&Int>>(None<&Int>()));
    {
        let x = 5;
        let h = rc_clone(&c);
        put[Lock](&*h, &x);
        destroy h;
    };
    let _y = 9;
    let __t1 = Lock.with_lock(&*c, |o: &mut Option<&Int>| -> Int {
        match *o {
            Some(r) => *r,
            None => 0,
        }
    });
    destroy c;
    __t1
}
