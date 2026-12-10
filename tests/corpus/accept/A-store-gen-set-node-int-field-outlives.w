// corpus.md §5.J A-store-gen-set-node-int-field-outlives ✅ R-Escape: an `Int` field read in place out of a pool node whose pool gained a block's local from `gen_set`, the `Int` leaving the block (decision 11386; value 7)
// A read out of a node carries what its pool gained only where its type can hold a borrow (`stored_in`, R-Store clause 3): the `Int` holds none, so the block's value depends on nothing that ends there. R-Store at 0604ababd, before decision 11385.
//~ OUTCOME value 7
struct S: destruct { r: &Int, n: Int }
fn main[al: Alloc, pn: Panic]() -> Int {
    let k = 1;
    let n = {
        let x = 5;
        let p = pool[al]();
        let h = gen_new(p, S { r: &k, n: 1 });
        let old = gen_set[pn](h, S { r: &x, n: 7 });
        destroy old;
        let n = (*[pn] h).n;
        let back = gen_free[pn](p, h);
        destroy back;
        destroy p;
        n
    };
    n
}
