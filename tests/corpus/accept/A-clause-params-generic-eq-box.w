// corpus.md §5.L.4 A-clause-params-generic-eq-box ✅ R-Spawn: `EqBox`'s clause hands `&**x` and `&**o`, borrows of a non-`copy` `T`, to one op: its two parameters are distinct storage, though both depend on the perform site's frame (value true)
// (bug, decision 497: every borrow parameter's referent depends on the clause's `Frame` node, and R-Spawn's handing check met the two arguments there; each `&T` counts as a writer, since `T` may be an `&mut`. A `fn` with the same body was accepted. The derived-`Eq`-for-`Box` shape of systems.md §12.11)
//~ OUTCOME value true
struct P: forget { x: Int }
effect Eq<S> { tail op eq(x: &S, o: &S) -> Bool; }
handler EqP for Eq<P> { tail eq(x: &P, o: &P) { x.x == o.x } }
handler EqBox<T>[e: Eq<T>] for Eq<Box[heap] T> {
    tail eq(x: &Box[heap] T, o: &Box[heap] T) { e.eq(&**x, &**o) }
}
fn main[al: Alloc, fr: Free]() -> Bool {
    let t = new[al] P { x: 1 };
    let u = new[al] P { x: 1 };
    let same = with ep = EqP { with h = EqBox<P>[ep] { h.eq(&t, &u) } };
    destroy t;
    destroy u;
    same
}
//| struct P: forget { x: Int }
//| effect Eq<S> { tail op eq(x: &S, o: &S) -> Bool; }
//| handler EqP for Eq<P> { tail eq(x: &P, o: &P) { x.x == o.x } }
//| handler EqBox<T>[e: Eq<T>] for Eq<Box[heap] T> {
//|     tail eq(x: &Box[heap] T, o: &Box[heap] T) { e.eq(&**x, &**o) }
//| }
//| fn main[al: Alloc, fr: Free]() -> Bool {
//|     let t = new[al] P { x: 1 };
//|     let u = new[al] P { x: 1 };
//|     let same = with ep = EqP { with h = EqBox<P>[ep] { h.eq(&t, &u) } };
//|     destroy t;
//|     destroy u;
//|     same
//| }
