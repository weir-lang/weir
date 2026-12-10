// corpus.md §5.O.2 R-store-param-referent-block-dies ❌ R-Store: a borrow of a block's copy local is stored through a copy of an `&mut` parameter, read after the block, and the path then halts
// Decision 3664 (hole, found by review during the R-Escape simplification attempt, decision 3660). The store lands in `*p`, the parameter's referent, which no local in scope holds (`q` ends with the block, `p`'s own origins never gain `x`); a copy local is never dead at a use, the block end judged only in-scope locals, and the exit check (`stored_through`) never sees a path that halts. Every scope end inside the body now judges the `&mut` parameters' referents. Borrow-liveness monitor.
//~ ERROR R-Store @10
//~ UNCHECKED violation borrow-liveness
fn f[pr: Process](p: &mut &Int, c: Bool) -> Int {
    if c {
        {
            let x = 5;
            let q = &mut *p;
            *q = &x;
        };
        let v = **p;
        pr.abort()
    } else {
        0
    }
}
fn main[pr: Process]() -> Int {
    let z = 1;
    let r = &z;
    f[pr](&mut r, coin())
}
