// corpus.md §5.L.4 R-store-lock-read-out-mixed-holder ❌ R-Escape: a helper reads the `&Mutex` field out of a holder that also holds a `Mutex` in place, and the program's own `with_lock` on it stores a borrow of a block local into the mutex it reaches, which outlives the block
// The holder's type may hold a borrow of the mutex, so it is a place the borrow may have been read out of: what its value reaches that may be the mutex holds the payload too (`lock_payload`, R-Store clause 2; decision 14886). Unchecked, the read after the block fires.
//~ ERROR R-Escape @19
//~ UNCHECKED violation borrow-liveness
struct P: destruct {
    own: Mutex[Option<&Int>],
    r: &Mutex[Option<&Int>],
}

fn get(s: &P) -> &Mutex[Option<&Int>] { s.r }

fn main[Lock: Lock]() -> Int {
    let _y0 = 1;
    let m: Mutex[Option<&Int>] = mutex<Option<&Int>>(None<&Int>());
    {
        let x = 5;
        let h = P { own: mutex<Option<&Int>>(None<&Int>()), r: &m };
        let mx = get(&h);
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
