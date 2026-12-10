// corpus.md §5.W.17 R-canon-terminates-for-assigned ❌ R-Canon: A-canon-terminates-for-shadow with the loop assigning the reborrow instead of shadowing it: an assigned binder is not followed (decision 3853)
// `x = &o.k` in the loop body re-binds the `let`'s own binder, so the `x` handed to `eq` after the loop may borrow `o.k`, no part of what `__self` borrows; R-Canon clause 9 does not follow a binder the clause assigns or borrows `&mut`, and `EqK`'s edge to every `Eq` handler, itself included, is neither structural nor descending (clauses 6 and 9, through clause 3). With the loop binding its own `x` instead, the clause is accepted (A-canon-terminates-for-shadow). Static only: the run ends with value true.
//~ ERROR R-Canon @15
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool terminates; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
struct K: forget copy { k: Int }
handler EqK for Eq<K> {
    tail eq(__self: &K, o: &K) {
        let x = &__self.k;
        for i in 0..2 { x = &o.k };
        with h = canon Eq<Int> { h.eq(x, &o.k) }
    }
}
canon Eq<K> = EqK;
fn main() -> Bool {
    let a = K { k: 1 };
    with h = canon Eq<K> { h.eq(&a, &a) }
}
