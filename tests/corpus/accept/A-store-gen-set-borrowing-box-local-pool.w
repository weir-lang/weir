// corpus.md §5.J A-store-gen-set-borrowing-box-local-pool ✅ R-Store: a `dyn` box marked `&`, borrowing a local, stored by `gen_set` into a pool this code binds (decisions 11381, 11385; value 2)
// The pool gains what the stored value borrows (`gen_set`'s binder arm), as a later `gen_get` or `gen_set` hands it back out; that arm read whether the value's release reads it, and a box's release reads no capture since decision 11381, so a borrowing box fell to R-Store until it also read whether the value borrows.
//~ OUTCOME value 2
fn main[al: Alloc, fr: Free, pn: Panic]() -> Int {
    let p = pool[al]();
    let x = 5;
    let r = &x;
    let h = gen_new(p, dyn[al] & |y: Int| -> Int { y +% 1 });
    let old = gen_set[pn](h, dyn[al] & |y: Int| -> Int { y +% *r });
    let v = old(1);
    destroy old;
    let back = gen_free[pn](p, h);
    destroy back;
    destroy p;
    v
}
