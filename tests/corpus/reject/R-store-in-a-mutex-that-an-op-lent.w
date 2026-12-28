// corpus.md §5.K R-store-in-a-mutex-that-an-op-lent ❌ R-Store: `f` stores `&x` in the mutex that `e.get` lends, which is there after `x` has ended
//~ ERROR R-Store @9
//~ UNCHECKED violation borrow-liveness
effect E { tail op get() -> &Mutex[Option<&Int>]; }
handler H(k: &Mutex[Option<&Int>]) for E { tail get() { self.k } }
fn f[l: Lock, e: E]() -> Unit {
    let x = 5;
    let v = &x;
    l.with_lock(e.get(), |o: &mut Option<&Int>| -> Unit { *o = Some<&Int>(v) })
}
fn main[l: Lock]() -> Int {
    let m = mutex(None<&Int>());
    with h = H(&m) { f[l, h]() };
    l.with_lock(&m, |o: &mut Option<&Int>| -> Int { match *o { Some(r) => *r, None => 0 } })
}
