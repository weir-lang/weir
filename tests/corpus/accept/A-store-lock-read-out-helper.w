// corpus.md §5.L.4 A-store-lock-read-out-helper ✅ value 5: R-store-lock-read-out-helper's safe neighbour, the borrowed local declared before the mutex
// The store lands in `m` as there, and `x` outlives `m` (decision 14880).
//~ OUTCOME value 5
fn get2f(s: &&Mutex[Option<&Int>]) -> &Mutex[Option<&Int>] { *s }

fn g[Lock: Lock]() -> Int {
    let x = 5;
    let m: Mutex[Option<&Int>] = mutex<Option<&Int>>(None<&Int>());
    {
        let h: &Mutex[Option<&Int>] = &m;
        let mx = get2f(&h);
        Lock.with_lock(mx, |o: &mut Option<&Int>| -> Unit {
            *o = Some<&Int>(&x);
        });
    };
    Lock.with_lock(&m, |o: &mut Option<&Int>| -> Int {
        match *o {
            Some(r) => *r,
            None => 0,
        }
    })
}

fn main[Lock: Lock]() -> Int { g[Lock]() }
