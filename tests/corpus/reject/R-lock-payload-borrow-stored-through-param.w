// corpus.md §5.V R-lock-payload-borrow-stored-through-param ❌ R-Store: a `with_lock` callback stores a borrow of a local mutex's payload through the caller's `&mut` parameter (decision 3850)
//~ ERROR R-Store @7
// Once the body has run, `*o`'s borrow of the payload is a borrow of the mutex's storage (decision 3725), and so is the record of where it was stored, so R-Store names the store itself, not the declaration. Unchecked, `main` reads `*o` after the mutex's scope ended. (kills `src/check/flow.rs:769:49: delete ! in Flow::rename_into`)
//~ UNCHECKED violation borrow-liveness
fn put[l: Lock](o: &mut &mut Int) -> Unit {
    let m = mutex(1);
    l.with_lock(&m, |c: &mut Int| -> Unit { let po = &mut *o; *po = c });
    destroy m
}
fn main[l: Lock]() -> Int {
    let z = 0;
    let o = &mut z;
    put[l](&mut o);
    *o
}
