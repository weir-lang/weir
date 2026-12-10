// corpus.md §5.J R-store-gen-set-borrow-read-out ❌ R-Escape: a borrow of a block's local stored by `gen_set` into the block's pool and read back by `gen_get`, the value leaving the block (decision 11386)
// The pool gains what `gen_set` stores (R-Store clause 3) and a read out of one of its nodes carries what it gained (R-Escape clause 1), so `b` holds `x` where the block ends. R-Store at 0604ababd; accepted while the read carried the handle's origins alone.
//~ ERROR R-Escape @14
//~ UNCHECKED violation borrow-liveness
fn main[al: Alloc, pn: Panic]() -> Int {
    let k = 1;
    let b = {
        let x = 5;
        let p = pool[al]();
        let h = gen_new(p, &k);
        let old = gen_set[pn](h, &x);
        let b = gen_get[pn](h);
        destroy p;
        b
    };
    let z = 7;
    *b
}
