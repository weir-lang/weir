// corpus.md §5.V R-lock-payload-borrow-stored-out ❌ R-Escape: a `with_lock` callback stores a borrow of the payload through a captured `&mut`, and the mutex is destroyed before that borrow's use
//~ ERROR R-Escape @11
// Decision 3725 (hole, found by review during the joint simplification attempt, decision 3720; HuntLock's ES_inner). `with_lock` runs a closure literal's body on the payload as a call by name runs it on its arguments (R-LockEnvelope): the parameter's stand-in nodes (`*c`, and `**c` for what the payload borrows) are the mutex's storage once the body has run, so `o`, which took `c`, depends on `m`, and on what `m`'s payload borrows. Accepted at 32be903a.
//~ UNCHECKED violation borrow-liveness
fn main[l: Lock]() -> Int {
    let z = 0;
    let o = &mut z;
    let m = mutex(1);
    l.with_lock(&m, |c: &mut Int| -> Unit { let po = &mut o; *po = c });
    destroy m;
    *o
}