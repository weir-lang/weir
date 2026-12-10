// corpus.md §5.L.4 A-clause-params-generic-eq-same ✅ formerly R-Loan: as A-clause-params-generic-eq-box, but the clause hands `&**x` twice; a shared borrow freezes what it reaches, so two `&T` of one storage are no writers of it (decision 652)
// (pins decision 497's boundary at the handing check: a parameter's own referent still meets itself, but an `&T` writes nothing, since nothing copies an `&mut` out of shared storage (W-Type clause 15). Value true.)
//~ OUTCOME value true
struct P: forget { x: Int }
effect Eq<S> { tail op eq(x: &S, o: &S) -> Bool; }
handler EqP for Eq<P> { tail eq(x: &P, o: &P) { x.x == o.x } }
handler EqBox<T>[e: Eq<T>] for Eq<Box[heap] T> {
    tail eq(x: &Box[heap] T, o: &Box[heap] T) { e.eq(&**x, &**x) }
}
fn main[al: Alloc, fr: Free]() -> Bool {
    let t = new[al] P { x: 1 };
    let u = new[al] P { x: 2 };
    let same = with ep = EqP { with h = EqBox<P>[ep] { h.eq(&t, &u) } };
    destroy t;
    destroy u;
    same
}
//| struct P: forget { x: Int }
//| effect Eq<S> { tail op eq(x: &S, o: &S) -> Bool; }
//| handler EqP for Eq<P> { tail eq(x: &P, o: &P) { x.x == o.x } }
//| handler EqBox<T>[e: Eq<T>] for Eq<Box[heap] T> {
//|     tail eq(x: &Box[heap] T, o: &Box[heap] T) { e.eq(&**x, &**x) }
//| }
//| fn main[al: Alloc, fr: Free]() -> Bool {
//|     let t = new[al] P { x: 1 };
//|     let u = new[al] P { x: 2 };
//|     let same = with ep = EqP { with h = EqBox<P>[ep] { h.eq(&t, &u) } };
//|     destroy t;
//|     destroy u;
//|     same
//| }
