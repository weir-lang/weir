// corpus.md §5.J A-store-gen-node-assign-borrow ✅ R-Store: a borrow stored by assignment into a field of a pool node, read back while the borrowed local lives (decision 11850; value 5)
// An assignment into a node is a store into region storage, judged as `gen_set`'s: the pool, which this code binds, gains what the value borrows (R-Store clause 3), and a read out of the node carries it. R-Store at 8c66da760, which refused a borrow assigned into a node that `gen_set` stores.
//~ OUTCOME value 5
struct S: forget copy { r: &Int }
fn main[al: Alloc, pn: Panic]() -> Int {
    let k = 1;
    let x = 5;
    let p = pool[al]();
    let h = gen_new(p, S { r: &k });
    (*[pn] h).r = &x;
    let b = (*[pn] h).r;
    destroy p;
    *b
}
