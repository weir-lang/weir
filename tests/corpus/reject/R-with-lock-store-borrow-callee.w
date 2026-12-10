// corpus.md §5.W.13 R-with-lock-store-borrow-callee ❌ R-Escape: a `with_lock` callback stores a borrow parameter into the payload behind a `&Mutex` parameter, and the caller's block-local borrow outlives its block there
// `put`'s callback stores `x` into `*c`, the payload of the mutex `m` points to: interior-mutable storage behind `&`, written as through an `&mut` parameter, so the caller's `m` holds the borrow of `y` (decision 658).
//~ ERROR R-Escape @8
//~ UNCHECKED violation borrow-liveness
fn put[l: Lock](m: &Mutex[&Int], x: &Int) -> Unit { l.with_lock(m, |c: &mut &Int| -> Unit { *c = x }) }
fn main[l: Lock]() -> Int {
    let a = 1; let m = mutex(&a);
    { let y = 2; put[l](&m, &y) };
    let v = l.with_lock(&m, |c: &mut &Int| -> Int { **c });
    destroy m;
    v
}
