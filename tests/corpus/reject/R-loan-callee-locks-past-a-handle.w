// corpus.md §5.K.17 R-loan-callee-locks-past-a-handle ❌ R-Loan: a function stores a borrow in a mutex that it is lent past a handle: what leads to the region holds it (decision 16991)
//~ ERROR R-Loan @17
//~ UNCHECKED violation frozen-referent
fn put[Lock: Lock](m: &Mutex[Option<&Int>], v: &Int) -> Unit {
    Lock.with_lock(m, |o: &mut Option<&Int>| -> Unit {
        *o = Some<&Int>(v);
    });
}
fn main[Lock: Lock, Alloc: Alloc]() -> Int {
    let x = 5;
    let a = arena[Alloc]();
    let z_w = & x;
    let c: Ref[a] Mutex[Option<&Int>] = alloc_ref(a, mutex<Option<&Int>>(None<&Int>()));
    let h = c;
    put[Lock](&*h, & *z_w);
    x = 9;
    Lock.with_lock(&*c, |o: &mut Option<&Int>| -> Int { match *o { Some(r) => *r, None => 0, } })
}
