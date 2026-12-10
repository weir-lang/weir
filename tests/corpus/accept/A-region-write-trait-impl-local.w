// corpus.md §5.D.1 A-region-write-trait-impl-local ✅ R-Spawn
// Neighbour of R-region-write-trait-impl: `m` borrows a local `P`, which no handle reaches, so `f`'s write of `_` through the trait method aliases nothing it is handed (decision 666). Natively `m` keeps `noalias`, and both opt levels return what the interpreter does.
//~ OUTCOME value 1
effect Bump<Self_> { tail op bump(__self: &Self_) -> Unit; }
struct P: destruct { n: usize }
handler Bump__Rc for Bump<Rc[_] P> { tail bump(__self: &Rc[_] P) { __self.n = 100usize } }
canon Bump<Rc[_] P> = Bump__Rc;
fn f(a: &Rc[_] P, m: &mut usize) -> usize {
    *m = 1usize;
    with h = canon Bump<Rc[_] P> { h.bump(a) };
    *m
}
fn main[al: Alloc]() -> usize {
    let r1 = rc[al](P { n: 2usize });
    let r2 = rc_clone(&r1);
    let loc = P { n: 2usize };
    let t = f(&r2, &mut loc.n);
    destroy loc;
    destroy r2;
    destroy r1;
    t
}
