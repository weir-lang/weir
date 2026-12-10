// corpus.md §5.W.17 A-iter-item-param-nested ✅ R-Canon: a `canon(E<τ̄>)` bound names a trait's arguments after `Self`, so an adapter is generic over a trait with an item parameter (decision 4060; formerly R-Canon)
// `canon(Iter)` named only the effect, so `canon Iter<I>` at one argument resolved nothing of `Iter<Self_, T>`, and `Iter__Doubled`'s nested `it: Iter<I, Int>` was "served at no instance". `I: canon(Iter<Int>)` requires `canon Iter<I, Int>` (R-Canon clause 5), which resolves at `I = Count` through `canon Iter<Count, Int>`. Four steps of `Count` doubled: value 20.
//~ OUTCOME value 20
// --- shared setup ---
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
struct Count: destruct { n: Int, max: Int }
handler Iter__Count for Iter<Count, Int> {
    tail next(__self: &mut Count) {
        if __self.n < __self.max { __self.n = __self.n +% 1; Some<Int>(__self.n) } else { None<Int>() }
    }
}
canon Iter<Count, Int> = Iter__Count;
struct Doubled<I>: destruct { inner: I }
handler Iter__Doubled<I>[it: Iter<I, Int>] for Iter<Doubled<I>, Int> {
    tail next(__self: &mut Doubled<I>) {
        match it.next(&mut __self.inner) { Some(x) => Some<Int>(x +% x), None => None<Int>() }
    }
}
canon<I: canon(Iter<Int>)> Iter<Doubled<I>, Int> = Iter__Doubled<I>;
fn main() -> Int {
    let d = Doubled<Count> { inner: Count { n: 0, max: 4 } };
    let s = 0;
    for k in 0..8 {
        match with h = canon Iter<Doubled<Count>, Int> { h.next(&mut d) } {
            Some(x) => { s = s +% x },
            None => (),
        }
    };
    s
}
//| trait Iter<T> { fn next(&mut self) -> Option<T>; }
//| struct Doubled<I> { inner: I }
//| impl<I: Iter<Int>> Iter<Int> for Doubled<I> {
//|     fn next(&mut self) -> Option<Int> {
//|         match self.inner.next() { Some(x) => Some(x +% x), None => None }
//|     }
//| }
