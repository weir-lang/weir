// corpus.md §5.J R-escape-nested-pool-read-out ❌ R-Escape: a value read out of a pool node through a handle read out of another pool's node carries what that other pool gained, so the borrow it holds does not leave its block (hole, decision 11851)
// `gen_set` gave pool `q` the handle `hx`, which carries `x`; the read through `*[pn] g` passes both pools' nodes, so it carries what each gained (R-Store clause 3). Accepted at 8c66da760, whose read carried only the innermost node's pool.
//~ ERROR R-Escape @17
//~ UNCHECKED violation borrow-liveness
fn main[al: Alloc, pn: Panic]() -> Int {
    let k = 1;
    let p = pool[al]();
    let hk = gen_new(p, &k);
    let b = {
        let x = 5;
        let q = pool[al]();
        let hx = gen_new(p, &x);
        let g = gen_new(q, hk);
        let old = gen_set[pn](g, hx);
        let b = *[pn] (*[pn] g);
        destroy q;
        b
    };
    let z = 9;
    destroy p;
    *b
}
