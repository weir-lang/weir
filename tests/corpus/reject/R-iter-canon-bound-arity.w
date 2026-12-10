// corpus.md §5.W.17 R-iter-canon-bound-arity ❌ W-TypeArity, R-Canon: `canon(Iter)` on an effect with a parameter after `Self` and no default gives it too few arguments (decision 4060)
// `I: canon(Iter)` requires `canon Iter<I>`, but `Iter<Self_, T>` takes two type arguments, `T` without a default: W-TypeArity at the bound. The handler's nested `it: Iter<I, Int>` is then served by no bound: R-Canon at the declaration. Static only.
//~ ERROR R-Canon @16
//~ ERROR W-TypeArity @16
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
canon<I: canon(Iter)> Iter<Doubled<I>, Int> = Iter__Doubled<I>;
fn main() -> Int { 0 }
