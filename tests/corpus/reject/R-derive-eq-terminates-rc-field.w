// corpus.md §5.W.17 R-derive-eq-terminates-rc-field ❌ R-Canon: a derived `Eq` of a `terminates` trait over a struct with an `Rc` field: an `Rc` dereference is no descent, so the cycle mixes structural and descending edges (decision 3815)
// `DeriveEq` hands `canon Eq<f>` a field of its payload (descending, not structural); `EqRc<T>` hands its trait capability `&**__self`, what the `Rc` points to (structural, `T` inside `Rc[_] T`, but not descending: the cell is not the value's to own, and a cell reachable from a value may hold it again, A-rc-cycle-mutex-only). Each kind alone would end, but a cycle through both descends neither the type nor the value, so every declaration of both handlers is R-Canon (clauses 6 and 9, through clause 3; `EqRc`'s also for what its result may borrow, as without `terminates`). Static only: `Leaf` holds no `Rc`, and the run ends with value true.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool terminates; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
handler EqRc<T>[e: Eq<T>] for Eq<Rc[_] T> {
    tail eq(__self: &Rc[_] T, o: &Rc[_] T) { e.eq(&**__self, &**o) }
}
handler DeriveEq<T: reflect(Eq)> for Eq<T> {
    tail eq(__self: &T, o: &T) {
        comptime for v in variants<T>() {
            match &*__self {
                [v](a) => match &*o {
                    [v](b) => {
                        comptime for f in v.fields() {
                            let same = with h = canon Eq<f> { h.eq(&a.[f], &b.[f]) };
                            if same { () } else { return false }
                        };
                        return true
                    },
                    _ => return false,
                },
                _ => (),
            }
        };
        false
    }
}
struct Leaf: forget copy { k: Int }
struct N: destruct { k: Int, leaf: Rc[home] Leaf }
// --- case ---
//~ ERROR R-Canon @36
//~ ERROR R-Canon @37
//~ ERROR R-Canon @38
canon<T: canon(Eq)> Eq<Rc[_] T> = EqRc<T>;
canon Eq<Leaf> = DeriveEq<Leaf>;
canon Eq<N> = DeriveEq<N>;
fn main[al: Alloc, fr: Free]() -> Bool {
    let n = N { k: 1, leaf: rc[al](Leaf { k: 2 }) };
    let r = with h = canon Eq<N> { h.eq(&n, &n) };
    destroy n;
    r
}
//| impl<T: Eq> Eq for Rc<T> {
//|     fn eq(&self, o: &Rc<T>) -> Bool { (**self).eq(&**o) }
//| }
//| struct N { k: Int, leaf: Rc<Leaf> in home }
//| impl Eq for N = DeriveEq;
