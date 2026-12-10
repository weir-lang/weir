// corpus.md §5.J R-store-gen-node-assign-borrow-escapes ❌ R-Escape: A-store-gen-node-assign-borrow with the borrowed local ending before a copy of the handle reads the node (decision 11850)
// The pool gains `x` at the store (R-Store clause 3) and outlives the block `x` ends with (R-Escape clause 10, reported at the store).
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
struct S: forget copy { r: &Int }
fn main[al: Alloc, pn: Panic]() -> Int {
    let k = 1;
    let p = pool[al]();
    let h = gen_new(p, S { r: &k });
    let h2 = h;
    { let x = 5; (*[pn] h).r = &x; 0 };
    let b = (*[pn] h2).r;
    let z = 9;
    destroy p;
    *b
}
