// corpus.md §5.W.17 R-canon-terminates-other-param-deref ❌ R-Canon: R-canon-terminates-other-param-field with the field read through an explicit dereference, `&(*o).k` (decision 3815)
// As R-canon-terminates-other-param-field: `*o` is not a place under `*__self`, so neither is `(*o).k`, and the edge is not descending (R-Canon clauses 6 and 9, through clause 3). Static only: the run ends with value true.
//~ ERROR R-Canon @11
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool terminates; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
struct K: forget copy { k: Int }
handler EqK for Eq<K> {
    tail eq(__self: &K, o: &K) { with h = canon Eq<Int> { h.eq(&(*o).k, &(*__self).k) } }
}
canon Eq<K> = EqK;
fn main() -> Bool {
    let x = K { k: 1 };
    with h = canon Eq<K> { h.eq(&x, &x) }
}
