// corpus.md §5.K.62 R-closure-replace-stored-referent ❌ R-Escape: as A-closure-replace-own-referent, with the replaced-in borrow `&b` of a local that dies before `*r` is read
// The store into `r` that only another argument hands (`&b`) stays in the closure's summary: the call `f()` gives `r` a borrow of `b`, which ends with the block before `*r` (decision 724 removes only what `r`'s own storage hands). Borrow-liveness monitor.
//~ ERROR R-Escape @10
//~ UNCHECKED violation borrow-liveness
fn main() -> Int {
    let s = 0;
    let r = &s;
    {
        let b = 1;
        let f = || -> Unit { let o = replace(&mut r, &b); forget o; };
        f();
        forget b;
    };
    let v = *r;
    v
}
