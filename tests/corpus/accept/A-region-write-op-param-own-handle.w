// corpus.md §5.D.1 A-region-write-op-param-own-handle ✅ R-Spawn
// Neighbour of R-region-write-op-param: `f` performs `bump(a)`, which writes region `_`, and is handed `a` alone, whose parameter type names `_`; the write counts in `main`, whose later read sees it (R-Spawn clauses 22 and 15, decision 666).
//~ OUTCOME value 100
struct P: destruct { n: usize }
effect Bumper { tail op bump(c: &Rc[_] P) -> Unit; }
handler B for Bumper { tail bump(c: &Rc[_] P) { c.n = 100usize } }
fn f[b: Bumper](a: &Rc[_] P) -> Unit { b.bump(a) }
fn main[al: Alloc]() -> usize {
    let r1 = rc[al](P { n: 2usize });
    let r2 = rc_clone(&r1);
    with h = B { f[h](&r2) };
    let t = r1.n;
    destroy r2;
    destroy r1;
    t
}
