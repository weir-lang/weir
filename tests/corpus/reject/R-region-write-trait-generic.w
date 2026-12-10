// corpus.md §5.D.1 R-region-write-trait-generic ❌ R-Spawn, W-Type
// As R-region-write-trait-impl through a generic `f<T>` performing on its trait capability: the perform writes the storage behind `T` (`&T` names it), which `main` instantiates at `Rc[_] P`, the region `&mut r1.n` reaches (R-Spawn clauses 22 and 15, decision 666). Unchecked, the impl's write of `r1.n` during `f`'s activation is the `noalias` monitor's (decision 7971; before it no monitor fired).
//~ ERROR R-Spawn @18
//~ ERROR W-Type @18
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
fn main[al: Alloc]() -> usize {
    let r1 = rc[al](P { n: 2usize });
    let r2 = rc_clone(&r1);
    let t = with h = canon Bump<Rc[_] P> { f<Rc[_] P>[h](&r2, &mut r1.n) };
    destroy r2;
    destroy r1;
    t
}
//| fn f<T: Bump>(a: &T, m: &mut usize) -> usize { *m = 1usize; a.bump(); *m }
