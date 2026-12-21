// corpus.md §5.L.4 A-store-lock-read-out-reader ✅ value 0: a callee handed only `&h`, where `h` is the `&Mutex` of an `Rc` clone, locks it to read: what it is handed is what `h` already points at, so no store lands in the cell
// What only that argument hands and its own storage already points at is no new store (decision 724), past a handle as into the argument's storage (`write_back_owned`'s `cells`, decision 14884).
//~ OUTCOME value 0
fn peek[Lock: Lock](s: &&Mutex[Option<&Int>]) -> Int {
    Lock.with_lock(*s, |o: &mut Option<&Int>| -> Int {
        match *o {
            Some(r) => *r,
            None => 0,
        }
    })
}

fn main[Alloc: Alloc, Lock: Lock]() -> Int {
    let c: Rc[_] Mutex[Option<&Int>] = rc[Alloc](mutex<Option<&Int>>(None<&Int>()));
    let c2 = rc_clone(&c);
    let h: &Mutex[Option<&Int>] = &*c2;
    let n = peek[Lock](&h);
    destroy c2;
    destroy c;
    n
}
