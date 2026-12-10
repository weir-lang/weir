// corpus.md §5.K.63 R-closure-store-own-value-repointed ❌ R-Escape: as A-closure-store-own-value-back, the closure replacing `r` with `&w`: the store names `w`, which dies before `*r` is read
// The body names `w`, so its borrow is the summary's own store, not a stand-in for `r`'s entry value. Borrow-liveness monitor.
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
fn main() -> Int {
    let b = 1;
    let s = 0;
    let r = &s;
    {
        let w = 7;
        let f = || -> Unit { let t = r; let o = replace(&mut r, &w); forget o; forget t; };
        f();
        forget w;
    };
    let v = *r;
    forget b;
    v
}
