// corpus.md §5.D.1 R-region-write-trait-impl ❌ R-Spawn, W-Type
// `f` calls a trait method on `a: &Rc[_] P`, and the canonical impl writes the cell; `main` hands `f` the clone `&r2` beside `&mut r1.n` into the same cell. A perform writes what its op's parameter types name (`&Rc[_] P`: region `_`), whatever clause runs, so `f` writes `_` and sees `m` as distinct from it (R-Spawn clauses 22 and 15, decision 666). Before, the installation saw only the trait bound's clause, which writes nothing, and native code gave `m` `noalias`: at -O `f` returned 1 where the interpreter printed 100. Unchecked, that write during `f`'s activation is the `noalias` monitor's (decision 7971; before it no monitor fired).
//~ ERROR R-Spawn @18
//~ ERROR W-Type @18
//~ UNCHECKED violation noalias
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
    let t = f(&r2, &mut r1.n);
    destroy r2;
    destroy r1;
    t
}
//| trait Bump { fn bump(&self); }
//| struct P { n: usize }
//| impl Bump for Rc<P> { fn bump(&self) { self.n = 100usize } }
//| fn f(a: &Rc<P>, m: &mut usize) -> usize { *m = 1usize; a.bump(); *m }
