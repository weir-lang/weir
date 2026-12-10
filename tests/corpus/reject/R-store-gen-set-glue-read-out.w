// corpus.md §5.J R-store-gen-set-glue-read-out ❌ R-Escape: a struct with drop glue holding a borrow of a block's local, stored by `gen_set` into the block's pool and taken out by `gen_free`, leaving the block (decision 11386)
// As R-store-gen-set-box-read-out with a value whose glue reads what it borrows: what `gen_free` hands back carries what the pool gained. Accepted at 0604ababd.
//~ ERROR R-Escape @16
//~ UNCHECKED violation borrow-liveness
struct S: destruct { r: &Int } drop { let v = *self.r; event("sdrop") }
fn main[al: Alloc, pn: Panic]() -> Int {
    let k = 1;
    let b = {
        let x = 5;
        let p = pool[al]();
        let h = gen_new(p, S { r: &k });
        let old = gen_set[pn](h, S { r: &x });
        destroy old;
        let s = gen_free[pn](p, h);
        destroy p;
        s
    };
    let z = 7;
    let v = *b.r;
    destroy b;
    v
}
