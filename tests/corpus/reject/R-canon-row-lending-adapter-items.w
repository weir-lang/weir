// corpus.md §5.W.17 R-canon-row-lending-adapter-items ❌ R-Canon
// The twin of A-canon-row-nonlending-adapter-items whose row effect `Lg` has an op returning a borrow: a nested capability of the trait may hand out a handle, so the trait is not stateless (R-Canon clause 10) and the `A` handed to `f.call` is storage `next`'s parameters do not name (clause 3). Static only.
// --- shared setup ---
//~ ERROR R-Canon @30
effect Lg { tail op peek() -> &Int; }
effect Iter_0<Self_, T> { tail op next(__self: &mut Self_) -> Option<T> row {}; }
effect Iter_P<Self_, T> { tail op next(__self: &mut Self_) -> Option<T> row { Lg }; }
effect Fn1_P<Self_, A, R> { tail op call(__self: &mut Self_, a: A) -> R row { Lg }; }
struct Count: destruct { n: Int, max: Int }
handler Iter_0__Count for Iter_0<Count, Int> {
    tail next(__self: &mut Count) {
        if __self.n < __self.max { __self.n = __self.n +% 1; Some<Int>(__self.n) } else { None<Int>() }
    }
}
canon Iter_0<Count, Int> = Iter_0__Count;
struct Inc: forget copy {}
handler Fn1_P__Inc[p: Lg] for Fn1_P<Inc, Int, Int> {
    tail call(__self: &mut Inc, x: Int) { x +% 1 }
}
canon Fn1_P<Inc, Int, Int> = Fn1_P__Inc;
struct Map<I, F>: destruct { inner: I, f: F }
handler Iter_P__Map<I, F: canon(Fn1_P<A, B>), A, B>[p: Lg, it: Iter_0<I, A> row {diverge}] for Iter_P<Map<I, F>, B> {
    tail next(__self: &mut Map<I, F>) {
        match it.next(&mut __self.inner) {
            Some(x) => Some<B>(with f = canon Fn1_P<F, A, B>[p] { f.call(&mut __self.f, x) }),
            None => None<B>(),
        }
    }
}
canon<I: canon(Iter_0<A>), F: canon(Fn1_P<A, B>), A, B> Iter_P<Map<I, F>, B> = Iter_P__Map<I, F, A, B>;
fn main() -> Int { 0 }
