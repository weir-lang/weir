// corpus.md §5.W.17 R-iter-canon-bound-args-mismatch ❌ R-Canon: a `canon(E<τ̄>)` bound serves only `E` at those arguments (decision 4060)
// `I: canon(Iter<Bool>)` gives `canon Iter<I, Bool>`, not the `Iter<I, Int>` the handler takes: R-Canon at the declaration (clause 2), and `canon Iter<Doubled<Count>, Int>` does not resolve, since `Count` has no `canon Iter<Count, Bool>` (clause 5). Static only.
//~ ERROR R-Canon @16
//~ ERROR R-Canon @19
// --- shared setup ---
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
struct Count: destruct { n: Int, max: Int }
handler Iter__Count for Iter<Count, Int> {
    tail next(__self: &mut Count) { None<Int>() }
}
canon Iter<Count, Int> = Iter__Count;
struct Doubled<I>: destruct { inner: I }
handler Iter__Doubled<I>[it: Iter<I, Int>] for Iter<Doubled<I>, Int> {
    tail next(__self: &mut Doubled<I>) { it.next(&mut __self.inner) }
}
canon<I: canon(Iter<Bool>)> Iter<Doubled<I>, Int> = Iter__Doubled<I>;
fn main() -> Int {
    let d = Doubled<Count> { inner: Count { n: 0, max: 4 } };
    match with h = canon Iter<Doubled<Count>, Int> { h.next(&mut d) } { Some(x) => x, None => 0 }
}
