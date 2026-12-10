// corpus.md §5.W.17 A-canon-terminates-for-index-assigned ✅ R-Canon: a `for` index shadowing a reborrow's name and assigned in the loop is its own binder, so the reborrow it shadows is still followed (decision 3855)
// As A-canon-terminates-for-shadow with `x = x +% 1` in the loop body: the assignment writes the index, which the loop binds over its body alone (`Bindings`, src/check/walk.rs, which `for` and `par` share one arm of), not the `let x = &__self.k` after it, so R-Canon clause 9 follows the `let` to a field of `*__self` and `EqK`'s edge to every `Eq` handler descends. Were the index not bound, the assignment would re-bind the `let` (R-canon-terminates-for-assigned's verdict). Value true. (kills `src/check/walk.rs:337:13: delete match arm ExprKind::For{var, lo, hi, body, ..} in Bindings<'a>::expr` and its `Par` twin at :344, now one arm)
//~ OUTCOME value true
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool terminates; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
struct K: forget copy { k: Int }
handler EqK for Eq<K> {
    tail eq(__self: &K, o: &K) {
        let x = &__self.k;
        let n = 0;
        for x in 0..2 { x = x +% 1; n = n +% x };
        with h = canon Eq<Int> { h.eq(x, &o.k) }
    }
}
canon Eq<K> = EqK;
fn main() -> Bool {
    let a = K { k: 1 };
    with h = canon Eq<K> { h.eq(&a, &a) }
}
