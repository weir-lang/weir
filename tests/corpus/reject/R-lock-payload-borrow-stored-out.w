// corpus.md §5.V R-lock-payload-borrow-stored-out ❌ R-Escape: a `with_lock` callback stores a borrow of the payload through a captured `&mut`, and the mutex is destroyed before that borrow's use
//~ ERROR R-Escape @9
// Decision 3725 (hole, found by review during the joint simplification attempt, decision 3720; HuntLock's ES_inner) had `o` depend on `m` once the body had run and reported the use after `destroy m`. The payload ends with the lock (W-ClosureBorrow clause 9; decision 16240), so the store is reported. Accepted at 32be903a.
//~ UNCHECKED violation borrow-liveness
fn main[l: Lock]() -> Int {
    let z = 0;
    let o = &mut z;
    let m = mutex(1);
    l.with_lock(&m, |c: &mut Int| -> Unit { let po = &mut o; *po = c });
    destroy m;
    *o
}