// corpus.md §5.W.17 A-canon-terminates-for-shadow ✅ R-Canon: a `for` variable shadowing a reborrow's name is a binder of its own, so the reborrow is still followed after the loop (decision 3853)
// `let x = &__self.k` borrows a strict part, and `for x in 0..2` binds a second `x` that only the loop body sees: R-Canon clause 9 follows names by binder, so the `x` handed to `eq` after the loop is the `let`, a field of what `__self` borrows, and `EqK`'s edge to every `Eq` handler descends. Under decision 3815 it was R-Canon (a name bound twice), and accepted once the two binders were renamed apart: a verdict that read spellings (decision 3850). A real re-binding of the `let` is R-canon-terminates-for-assigned. Value true.
//~ OUTCOME value true
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool terminates; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
struct K: forget copy { k: Int }
handler EqK for Eq<K> {
    tail eq(__self: &K, o: &K) {
        let x = &__self.k;
        let n = 0;
        for x in 0..2 { n = n +% x };
        with h = canon Eq<Int> { h.eq(x, &o.k) }
    }
}
canon Eq<K> = EqK;
fn main() -> Bool {
    let a = K { k: 1 };
    with h = canon Eq<K> { h.eq(&a, &a) }
}
