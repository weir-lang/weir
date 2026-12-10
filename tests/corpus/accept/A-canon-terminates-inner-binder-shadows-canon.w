// corpus.md §5.W.17 A-canon-terminates-inner-binder-shadows-canon ✅ R-Canon: an inner `with h = canon Same<Int>` binds its own `h` over its body: the `h.eq` there performs on it, not on the outer `with h = canon Eq<Int>`, so `EqK` runs no `Eq` clause again and lies on no cycle (decision 7802; value true)

// R-Canon clause 9's graph takes a `with canon`'s edges from the ops performed on its capability (`performs`), where no binder of its body spelled like it is in scope (`walk::walk_scoped`, `walk::binder`). Counting the inner `h.eq(&n, &o.k)`, whose first argument is no strict part of `*__self`, as a perform on the outer `h` gave `EqK` a non-descending edge to every `Eq` handler, itself included, and R-Canon (the landing pass of decision 7746 left that mutant unkilled, mutants.land/883364ec-7fe277dc.txt). `Same` declares its op `eq` too, so the inner perform names an op the outer effect has.
//~ OUTCOME value true
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool terminates; }
effect Same<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool terminates; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
handler SameInt for Same<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
canon Same<Int> = SameInt;
struct K: forget copy { k: Int }
handler EqK for Eq<K> {
    tail eq(__self: &K, o: &K) {
        let n = __self.k;
        with h = canon Eq<Int> { with h = canon Same<Int> { h.eq(&n, &o.k) } }
    }
}
canon Eq<K> = EqK;
fn main() -> Bool {
    let a = K { k: 1 };
    with h = canon Eq<K> { h.eq(&a, &a) }
}
