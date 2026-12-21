// corpus.md §5.L.4 R-store-lock-generic-arg-reaches-holder ❌ R-Loan, R-Escape: a generic callee locks `m` through an op of its `Lk<T>` capability and stores a borrow of `x`, a block local whose `P` value itself borrows `m`; `main` reads the payload after the block
// What an argument hands that leads to the holder is stored there unless only that argument hands it on its way (`write_back_owned`'s lock stage, R-Store clause 14; decision 15321): `&x` is handed beside `&m`, so the payload gains it. Borrow-liveness monitor.
//~ ERROR R-Escape @20
//~ ERROR R-Escape @23
//~ ERROR R-Loan @20
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
struct P: destruct { r: &Mutex[Option<&P>], k: Int }
effect Lk<S> { tail op lm(s: &S) -> &Mutex[Option<&P>] row {}; }
handler Lm for Lk<Mutex[Option<&P>]> shared { tail lm(s: &Mutex[Option<&P>]) { s } }
fn put[Lock: Lock](m: &Mutex[Option<&P>], v: &P) -> Unit {
    Lock.with_lock(m, |o: &mut Option<&P>| -> Unit { *o = Some<&P>(v); })
}
fn gp<T>[Lock: Lock, k: Lk<T>](t: &T, v: &P) -> Unit { put[Lock](k.lm(t), v) }
fn main[Lock: Lock]() -> Int {
    with h = Lm {
        let m = mutex<Option<&P>>(None<&P>());
        {
            let x = P { r: &m, k: 5 };
            gp<Mutex[Option<&P>]>[Lock, h](&m, &x);
        };
        let _y = 9;
        Lock.with_lock(&m, |o: &mut Option<&P>| -> Int {
            match *o {
                Some(p) => p.k,
                None => 0,
            }
        })
    }
}
