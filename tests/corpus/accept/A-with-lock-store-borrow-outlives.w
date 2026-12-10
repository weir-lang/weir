// corpus.md §5.W.13 A-with-lock-store-borrow-outlives ✅ R-Escape: a `with_lock` callback stores into the payload a borrow that outlives the mutex
// As R-with-lock-store-borrow-callee and R-with-lock-store-borrow-local with the stored borrows outliving `m`: the payload gains them, and a capture read in the callback counts as what it holds, not as itself (decision 658).
//~ OUTCOME value 5
fn put[l: Lock](m: &Mutex[&Int], x: &Int) -> Unit { l.with_lock(m, |c: &mut &Int| -> Unit { *c = x }) }
fn main[l: Lock]() -> Int {
    let a = 1; let b = 2; let d = 3; let m = mutex(&a);
    put[l](&m, &b);
    let u = l.with_lock(&m, |c: &mut &Int| -> Int { **c });
    { let q = &d; l.with_lock(&m, |c: &mut &Int| -> Unit { *c = q }) };
    let v = l.with_lock(&m, |c: &mut &Int| -> Int { **c });
    destroy m;
    u +% v
}
