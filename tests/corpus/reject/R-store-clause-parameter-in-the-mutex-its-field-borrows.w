// corpus.md §5.K R-store-clause-parameter-in-the-mutex-its-field-borrows ❌ R-Store: the clause stores its parameter, a borrow of the perform site, in the mutex that a field of its state borrows
//~ ERROR R-Store @6
//~ UNCHECKED violation borrow-liveness
effect E { tail op put(v: keep &Int) -> Unit; }
handler H[l: Lock](m: &Mutex[Option<&Int>]) for E {
    tail put(v: &Int) { l.with_lock(self.m, |p: &mut Option<&Int>| -> Unit { *p = Some<&Int>(v) }) }
}
fn main[l: Lock]() -> Int {
    let m = mutex(None<&Int>);
    {
        let x = 5;
        with h = H[l](&m) { h.put(&x); 0 };
        0
    };
    let y = 9;
    let v = l.with_lock(&m, |p: &mut Option<&Int>| -> Int { match *p { Some(r) => *r, None => 0 } });
    destroy m;
    v
}
