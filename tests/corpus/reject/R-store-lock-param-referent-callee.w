// corpus.md §5.L.4 R-store-lock-param-referent-callee ❌ R-Store, R-Escape: R-store-lock-rc-clone-callee one call down: `via` hands `put` its parameter `v` and `&**c`, the mutex in the `Rc` cell behind its `&Rc` parameter `c`
// The cell lies past the handle in `c`'s referent, which every copy of the handle reaches (`write_back_owned`'s `cells`, R-Store clause 2): `via`'s call of `put` is refused as its caller's call of `via` is. Unchecked, the read after the block fires.
//~ ERROR R-Store @14
//~ ERROR R-Store @21
//~ ERROR R-Escape @21
//~ UNCHECKED violation borrow-liveness
fn put[Lock: Lock](m: &Mutex[Option<&Int>], v: &Int) -> Unit {
    Lock.with_lock(m, |o: &mut Option<&Int>| -> Unit {
        *o = Some<&Int>(v);
    });
}

fn via[Lock: Lock](c: &Rc[_] Mutex[Option<&Int>], v: &Int) -> Unit {
    put[Lock](&**c, v);
}

fn main[Alloc: Alloc, Lock: Lock]() -> Int {
    let c: Rc[_] Mutex[Option<&Int>] = rc[Alloc](mutex<Option<&Int>>(None<&Int>()));
    {
        let x = 5;
        via[Lock](&c, &x);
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
