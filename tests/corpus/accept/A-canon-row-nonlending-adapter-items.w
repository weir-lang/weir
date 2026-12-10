// corpus.md §5.W.17 A-canon-row-nonlending-adapter-items ✅ R-Canon clause 10: `Map`'s canonical handler, generic in its items with row {Panic}, hands an `A` to its nested `Fn1_P` capability; `Panic` neither lends nor serves a region, so the trait is stateless (decision 5015)
// `Panic`'s op returns `!`, so a nested capability of a {Panic} trait makes no handle, and the `A` it is handed holds handles only into storage `Self` names (decision 4063). Formerly R-Canon clause 3 at the `canon` (line 25), when only an empty row was stateless. Value 14.
// --- shared setup ---
//~ OUTCOME value 14
effect Iter_0<Self_, T> { tail op next(__self: &mut Self_) -> Option<T> row {}; }
effect Iter_P<Self_, T> { fallible op next(__self: &mut Self_) -> Option<T> row { Panic }; }
effect Fn1_P<Self_, A, R> { fallible op call(__self: &mut Self_, a: A) -> R row { Panic }; }
struct Count: destruct { n: Int, max: Int }
handler Iter_0__Count for Iter_0<Count, Int> {
    tail next(__self: &mut Count) {
        if __self.n < __self.max { __self.n = __self.n +% 1; Some<Int>(__self.n) } else { None<Int>() }
    }
}
canon Iter_0<Count, Int> = Iter_0__Count;
struct Inc: forget copy {}
handler Fn1_P__Inc[p: Panic] for Fn1_P<Inc, Int, Int> {
    fallible call(__self: &mut Inc, x: Int) { add[p](x, 1) }
}
canon Fn1_P<Inc, Int, Int> = Fn1_P__Inc;
struct Map<I, F>: destruct { inner: I, f: F }
handler Iter_P__Map<I, F: canon(Fn1_P<A, B>), A, B>[p: Panic, it: Iter_0<I, A> row {diverge}] for Iter_P<Map<I, F>, B> {
    fallible next(__self: &mut Map<I, F>) {
        match it.next(&mut __self.inner) {
            Some(x) => Some<B>(with f = canon Fn1_P<F, A, B>[p] { f.call(&mut __self.f, x) }),
            None => None<B>(),
        }
    }
}
canon<I: canon(Iter_0<A>), F: canon(Fn1_P<A, B>), A, B> Iter_P<Map<I, F>, B> = Iter_P__Map<I, F, A, B>;
fn sum<I: canon(Iter_P<Int>)>[p: Panic](x: &mut I) -> Int {
    let s = 0;
    loop {
        match with h = canon Iter_P<I, Int>[p] { h.next(x) } {
            Some(v) => { s = add[p](s, v) },
            None => { return s },
        }
    }
}
fn main[p: Panic]() -> Int {
    let m = Map<Count, Inc> { inner: Count { n: 0, max: 4 }, f: Inc {} };
    sum<Map<Count, Inc>>[p](&mut m)
}
