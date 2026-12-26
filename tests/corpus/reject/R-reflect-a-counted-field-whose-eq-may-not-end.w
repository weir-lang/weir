// corpus.md §5.K.208 R-reflect-a-counted-field-whose-eq-may-not-end ❌ R-Reflect: `DeriveEq` calls `Eq` on every field; `Rc[_] Leaf` has one, by a generic `canon` that asks an `Eq<Leaf>` none declares
// Found by breaking the self-hosted check: with a mutant of `args_of` (same.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Reflect @19
//~ UNCHECKED outcome
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool terminates; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
handler EqRc<T>[e: Eq<T>] for Eq<Rc[_] T> {
    tail eq(__self: &Rc[_] T, o: &Rc[_] T) { e.eq(&**__self, &**o) }
}
handler DeriveEq<T: reflect(Eq)> for Eq<T> {
    tail eq(__self: &T, o: &T) {
        false
    }
}
struct Leaf: forget copy { k: Int }
struct N: destruct { k: Int, leaf: Rc[home] Leaf }
canon<T: canon(Eq)> Eq<Rc[_] T> = EqRc<T>;
canon Eq<N> = DeriveEq<N>;
fn main[al: Alloc]() -> Bool {
    let n = N { k: 1, leaf: rc[al](Leaf { k: 2 }) };
    let r = with h = canon Eq<N> { h.eq(&n, &n) };
    destroy n;
    r
}
