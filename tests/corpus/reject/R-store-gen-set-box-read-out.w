// corpus.md §5.J R-store-gen-set-box-read-out ❌ R-Escape: a `dyn` box marked `&`, borrowing a block's local, stored by `gen_set` into the block's pool and taken out by `gen_free`, the box leaving the block (decision 11386)
// What `gen_free` hands back carries what the pool gained from `gen_set` (R-Escape clause 1, R-Store clause 3). Accepted at 0604ababd, where it carried the handle's origins alone.
//~ ERROR R-Escape @15
//~ UNCHECKED violation borrow-liveness
fn main[al: Alloc, fr: Free, pn: Panic]() -> Int {
    let b = {
        let x = 5;
        let r = &x;
        let p = pool[al]();
        let h = gen_new(p, dyn[al] & |y: Int| -> Int { y +% 1 });
        let old = gen_set[pn](h, dyn[al] & |y: Int| -> Int { y +% *r });
        destroy old;
        let b = gen_free[pn](p, h);
        destroy p;
        b
    };
    let z = 7;
    let v = b(1);
    destroy b;
    v
}
