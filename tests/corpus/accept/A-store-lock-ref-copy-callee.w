// corpus.md §5.L.4 A-store-lock-ref-copy-callee ✅ value 5: R-store-lock-ref-copy-callee's safe neighbour, the borrowed local declared before the arena
// The region's binder holds the borrow and `x` outlives it (decision 14881).
//~ OUTCOME value 5
fn put[Lock: Lock](m: &Mutex[Option<&Int>], v: &Int) -> Unit {
    Lock.with_lock(m, |o: &mut Option<&Int>| -> Unit {
        *o = Some<&Int>(v);
    });
}

fn main[Lock: Lock, Alloc: Alloc]() -> Int {
    let x = 5;
    let a = arena[Alloc]();
    let c: Ref[a] Mutex[Option<&Int>] = alloc_ref(a, mutex<Option<&Int>>(None<&Int>()));
    let h = c;
    put[Lock](&*h, &x);
    Lock.with_lock(&*c, |o: &mut Option<&Int>| -> Int {
        match *o {
            Some(r) => *r,
            None => 0,
        }
    })
}
