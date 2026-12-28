// corpus.md §5.K R-closure-borrow-store-in-a-mutex-its-capability-lends ❌ W-ClosureBorrow: the closure handed to `app` stores its parameter in a mutex that an op of its own capability lends
//~ ERROR W-ClosureBorrow @9
//~ UNCHECKED violation borrow-liveness
effect E { tail op get() -> &Mutex[Option<&Int>]; }
handler H(k: &Mutex[Option<&Int>]) for E { tail get() { self.k } }
fn app[e: E](f: fn[d: E](&Int) -> Unit) -> Unit { { let x = 5; f[e](&x) }; () }
fn main[l: Lock]() -> Int {
    let m: Mutex[Option<&Int>] = mutex(None<&Int>());
    with h = H(&m) { app[h](fn[d: E] |v: &Int| -> Unit { let mx = d.get(); l.with_lock(mx, |o: &mut Option<&Int>| -> Unit { *o = Some<&Int>(v) }) }) };
    let y = 9;
    l.with_lock(&m, |o: &mut Option<&Int>| -> Int { match *o { Some(r) => *r, None => 0 } })
}
