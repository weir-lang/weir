// corpus.md §5.D.1 R-region-write-trait-generic-outer ❌ R-Spawn, W-Type
// As R-region-write-trait-generic one generic call further out: `f`'s write behind its `T` is `outer`'s behind its `U`, exported in `outer`'s summary and instantiated at `main`'s call (R-Spawn clauses 22 and 15, decision 666). Unchecked, the impl's write of `r1.n` during `f`'s activation is the `noalias` monitor's (decision 7971; before it no monitor fired).
//~ ERROR R-Spawn @19
//~ ERROR W-Type @19
//~ UNCHECKED violation noalias
effect Bump<Self_> { tail op bump(__self: &Self_) -> Unit; }
struct P: destruct { n: usize }
handler Bump__Rc for Bump<Rc[_] P> { tail bump(__self: &Rc[_] P) { __self.n = 100usize } }
canon Bump<Rc[_] P> = Bump__Rc;
fn f<T>[b: Bump<T>](a: &T, m: &mut usize) -> usize {
    *m = 1usize;
    b.bump(a);
    *m
}
fn outer<U>[b: Bump<U>](a: &U, m: &mut usize) -> usize { f<U>[b](a, m) }
fn main[al: Alloc]() -> usize {
    let r1 = rc[al](P { n: 2usize });
    let r2 = rc_clone(&r1);
    let t = with h = canon Bump<Rc[_] P> { outer<Rc[_] P>[h](&r2, &mut r1.n) };
    destroy r2;
    destroy r1;
    t
}
//| fn outer<U: Bump>(a: &U, m: &mut usize) -> usize { f(a, m) }
