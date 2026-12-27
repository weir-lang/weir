// corpus.md §5.S.2 R-loan-gen-set-then-read-by-the-handle ❌ R-Loan: `gen_set` stores a borrow of `x` in a node, and what the handle reads there holds it
// R-handle-mut-gen-get-copy-out has the borrow in the node from the start.
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
fn main[al: Alloc, pn: Panic]() -> Int {
    let x = 1;
    let k = 2;
    let p = pool[al]();
    let h = gen_new(p, &k);
    gen_set[pn](h, &x);
    let b = *[pn] h;
    x = 9;
    let v = *b;
    destroy p;
    v
}
