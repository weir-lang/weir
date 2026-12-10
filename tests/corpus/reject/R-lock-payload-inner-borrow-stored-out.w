// corpus.md §5.V R-lock-payload-inner-borrow-stored-out ❌ R-Escape: a `with_lock` callback copies the borrow a `Mutex[&Int]` payload holds out through a captured `&mut`, and the borrowed local's scope ends before that copy's use
//~ ERROR R-Escape @9
//~ ERROR R-Escape @10
// Decision 3725 (hole, found by review during the joint simplification attempt, decision 3720; HuntLock's IN_ref2). Accepted at 32be903a.
//~ UNCHECKED violation borrow-liveness
fn main[l: Lock]() -> Int {
    let z = 0;
    let w = &z;
    { let x = 5; let mu = mutex(&x); l.with_lock(&mu, |c: &mut &Int| -> Unit { let ow = &mut w; *ow = *c }); destroy mu };
    *w
}