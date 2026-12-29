// corpus.md §5.K.208 R-store-in-a-mutex-a-trait-op-hands-out ❌ R-Store: three generic functions pass on a mutex by a trait's op, and the last stores a borrow of a local of the first in it
// Found by breaking the self-hosted check: with a mutant of `walked` (holds.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Store @28
//~ UNCHECKED violation borrow-liveness
struct P: destruct {
    k: Int,
}
effect Lk<Self_> {
    tail op lm(__self: &Self_) -> &Mutex[Option<&P>] row {};
}
handler Lk__Mutex for Lk<Mutex[Option<&P>]> shared {
    tail lm(__self: &Mutex[Option<&P>]) { __self }
}
canon Lk<Mutex[Option<&P>]> = Lk__Mutex;
fn put[Lock: Lock](m: &Mutex[Option<&P>], v: &P) -> Unit {
    Lock.with_lock(m, |o: &mut Option<&P>| -> Unit {
        *o = Some<&P>(v);
    })
}
fn gq<U>[Lock: Lock, Lk: Lk<U> row {diverge}](u: &U, v: &P) -> Unit {
    put[Lock](Lk.lm(u), v);
}
fn gr<V>[Lock: Lock, Lk: Lk<V> row {diverge}](v: &V, w: &P) -> Unit {
    gq<V>[Lock, Lk](v, w);
}
fn gp<T>[Lock: Lock, Lk: Lk<T> row {diverge}](t: &T) -> Unit {
    let y = P { k: 5 };
    gr<T>[Lock, Lk](t, &y);
}
fn main[Lock: Lock]() -> Int {
    let m: Mutex[Option<&P>] = mutex<Option<&P>>(None<&P>());
    with __h1 = canon Lk<Mutex[Option<&P>]> { gp<Mutex[Option<&P>]>[Lock, __h1](&m) };
    let _y = 9;
    Lock.with_lock(&m, |o: &mut Option<&P>| -> Int {
        match *o {
            Some(p) => p.k,
            None => 0,
        }
    })
}
