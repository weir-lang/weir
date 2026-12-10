// corpus.md §5.D.1 R-region-write-trait-field-handle ❌ R-Spawn, W-Type
// The trait's `Self` is a struct holding an `Rc[heap] P`, and the impl writes the cell through it: the perform writes what `&S` names, region `heap`, which `&mut r1.n` reaches at `main`'s call (R-Spawn clauses 22 and 15, decision 666). Unchecked, the impl's write of `r1.n` during `f`'s activation is the `noalias` monitor's (decision 7971; before it no monitor fired).
//~ ERROR R-Spawn @19
//~ ERROR W-Type @19
//~ UNCHECKED violation noalias
effect Bump<Self_> { tail op bump(__self: &Self_) -> Unit; }
struct P: destruct { n: usize }
struct S: destruct { r: Rc[heap] P }
handler Bump__S for Bump<S> { tail bump(__self: &S) { __self.r.n = 100usize } }
canon Bump<S> = Bump__S;
fn f(a: &S, m: &mut usize) -> usize {
    *m = 1usize;
    with h = canon Bump<S> { h.bump(a) };
    *m
}
fn main[al: Alloc]() -> usize {
    let r1 = rc[al](P { n: 2usize });
    let s = S { r: rc_clone(&r1) };
    let t = f(&s, &mut r1.n);
    destroy s;
    destroy r1;
    t
}
//| struct S { r: Rc<P> in heap }
//| impl Bump for S { fn bump(&self) { self.r.n = 100usize } }
