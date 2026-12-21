// corpus.md §5.L.4 A-store-lock-trait-op-names-no-param ✅ value 4: generic code hands its `&T` beside a borrow of a local to a callee of the trait `Lk<T>`, whose op without declared origins hands out a `Mutex` from an `&Mutex` parameter naming no `T`
// A trait op lends a type parameter's value only through a borrow-carrying parameter whose type names that parameter (`elided_locks`, R-HandOut clause 7): `lm` cannot reach a mutex inside a `T`, so no store lands in the caller's storage and `x` may end at `gp`'s exit.
//~ OUTCOME value 4
// --- shared setup ---
struct P: destruct { k: Int }
effect Lk<S> { tail op lm(m: &Mutex[Option<&P>]) -> &Mutex[Option<&P>] row {}; }
handler Lm for Lk<Int> shared { tail lm(m: &Mutex[Option<&P>]) { m } }
fn q<T>[Lock: Lock, k: Lk<T>](t: &T, v: &P) -> Int {
    let m = mutex<Option<&P>>(None<&P>());
    Lock.with_lock(k.lm(&m), |o: &mut Option<&P>| -> Int {
        match *o {
            Some(p) => p.k,
            None => 4,
        }
    })
}
fn gp<T>[Lock: Lock, k: Lk<T>](t: &T) -> Int {
    let x = P { k: 5 };
    q<T>[Lock, k](t, &x)
}
fn main[Lock: Lock]() -> Int {
    with h = Lm {
        let i = 3;
        gp<Int>[Lock, h](&i)
    }
}
