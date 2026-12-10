// corpus.md §5.J A-store-gen-set-borrow-read-in-scope ✅ R-Store: R-store-gen-set-borrow-read-out with the value read back used while the borrowed local lives (decisions 11385, 11386; value 6)
// A pool this code binds may hold a borrow `gen_set` stores, the pool depending on it (R-Store clause 3; R-Store at 0604ababd), and what a read out of one of its nodes carries is judged where it is used.
//~ OUTCOME value 6
fn main[al: Alloc, pn: Panic]() -> Int {
    let k = 1;
    let x = 5;
    let p = pool[al]();
    let h = gen_new(p, &k);
    let old = gen_set[pn](h, &x);
    let b = gen_get[pn](h);
    destroy p;
    *b +% *old
}
