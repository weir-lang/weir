// corpus.md §5.L.4 A-store-lock-arg-other-type ✅ value 0: a callee that may lock `m`, a `Mutex[Option<&Int>]`, is handed a borrow of a block-local `Bool` beside it; `main` reads the payload after the block
// A store into a payload a holder's own type shows keeps only what that type can hold a borrow of (`write_back_owned`'s lock stage, `may_hold`; R-Store clause 14): no `&Bool` fits `Option<&Int>`, so `m` gains nothing from `&s` and outlives it.
//~ OUTCOME value 0
// --- shared setup ---
fn put[Lock: Lock](m: &Mutex[Option<&Int>], s: &Bool) -> Unit {
    Lock.with_lock(m, |o: &mut Option<&Int>| -> Unit { *o = None<&Int>(); })
}
fn main[Lock: Lock]() -> Int {
    let a = 1;
    let m = mutex<Option<&Int>>(Some<&Int>(&a));
    {
        let s = true;
        put[Lock](&m, &s);
    };
    Lock.with_lock(&m, |o: &mut Option<&Int>| -> Int {
        match *o {
            Some(p) => *p,
            None => 0,
        }
    })
}
