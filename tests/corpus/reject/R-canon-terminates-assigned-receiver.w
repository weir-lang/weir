// corpus.md §5.W.17 R-canon-terminates-assigned-receiver ❌ R-Canon: a canonical clause assigns its `&Self` parameter, so the parameter's fields are not followed as parts (decision 3815)
// `__self = o;` makes `&__self.k` a field of `*o`, which here also ends; but a binder the clause assigns may borrow any value of its type when the perform runs, so R-Canon clause 9 follows no binder assigned or borrowed `&mut`. `EqK`'s edge to every `Eq` handler, itself included, is then neither structural nor descending (R-Canon clauses 6 and 9, through clause 3). Unassigned, the same handler is accepted (A-canon-terminates-per-clause's `EqK`). Static only: the run ends with value true.
//~ ERROR R-Canon @14
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool terminates; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
struct K: forget copy { k: Int }
handler EqK for Eq<K> {
    tail eq(__self: &K, o: &K) {
        __self = o;
        with h = canon Eq<Int> { h.eq(&__self.k, &o.k) }
    }
}
canon Eq<K> = EqK;
fn main() -> Bool {
    let x = K { k: 1 };
    with h = canon Eq<K> { h.eq(&x, &x) }
}
