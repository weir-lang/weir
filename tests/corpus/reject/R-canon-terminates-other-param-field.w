// corpus.md §5.W.17 R-canon-terminates-other-param-field ❌ R-Canon: a canonical clause hands `eq` a field of its second parameter, not of its `&Self` one (decision 3815)
// `h.eq(&o.k, &__self.k)`: the first argument, which the target clause takes as its own `&Self`, is a field of what `o` borrows; clause 9 measures only the first parameter's parts, so `EqK`'s self-cycle through `canon Eq<Int>` is neither structural nor descending (R-Canon clauses 6 and 9, through clause 3). A precision limit: `o`'s value is finite too, but the measure needs one argument position that shrinks along the whole cycle. Static only: the run ends with value true.
//~ ERROR R-Canon @11
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool terminates; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
struct K: forget copy { k: Int }
handler EqK for Eq<K> {
    tail eq(__self: &K, o: &K) { with h = canon Eq<Int> { h.eq(&o.k, &__self.k) } }
}
canon Eq<K> = EqK;
fn main() -> Bool {
    let x = K { k: 1 };
    with h = canon Eq<K> { h.eq(&x, &x) }
}
