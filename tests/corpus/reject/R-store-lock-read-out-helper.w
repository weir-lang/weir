// corpus.md §5.L.4 R-store-lock-read-out-helper ❌ R-Escape: a `&Mutex` read out of a local through a helper (`get2f(&h)` returning `*s`) is locked and its payload handed a borrow of a block local; the mutex outlives the block
// The payload lies where the `&Mutex` may point, past the place `h` its loan names: `h`'s type cannot hold the mutex, so what `h` reaches holds the payload (decision 14880). Unchecked, the read after the block fires.
//~ ERROR R-Escape @14
//~ UNCHECKED violation borrow-liveness
fn get2f(s: &&Mutex[Option<&Int>]) -> &Mutex[Option<&Int>] { *s }


fn g[Lock: Lock]() -> Int {
    let m: Mutex[Option<&Int>] = mutex<Option<&Int>>(None<&Int>());
    {
        let x = 5;
        let h: &Mutex[Option<&Int>] = &m;
        let mx = get2f(&h);
        Lock.with_lock(mx, |o: &mut Option<&Int>| -> Unit {
            *o = Some<&Int>(&x);
        });
    };
    let _y = 9;
    Lock.with_lock(&m, |o: &mut Option<&Int>| -> Int {
        match *o {
            Some(r) => *r,
            None => 0,
        }
    })
}

fn main[Lock: Lock]() -> Int { g[Lock]() }
