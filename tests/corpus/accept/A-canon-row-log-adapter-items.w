// corpus.md §5.W.17 A-canon-row-log-adapter-items ✅ R-Canon clause 10: the {Lg} twin of A-canon-row-nonlending-adapter-items; `Lg`'s `log` returns `Unit`, so it lends nothing and the trait is stateless (decision 5015)
// Formerly R-Canon clause 3 at the `canon` (line 26). Value 9 (2 + 3 + 4), trace `log` ×3.
// --- shared setup ---
//~ OUTCOME value 9
//~ TRACE log, log, log
effect Lg { tail op log(m: Str) -> Unit; }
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
    tail call(__self: &mut Inc, x: Int) { p.log("log"); x +% 1 }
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
fn sum<I: canon(Iter_P<Int>)>[p: Lg](x: &mut I) -> Int {
    let s = 0;
    loop {
        match with h = canon Iter_P<I, Int>[p] { h.next(x) } {
            Some(v) => { s = s +% v },
            None => { return s },
        }
    }
}
handler L for Lg { tail log(m: Str) { event(m) } }
fn main() -> Int {
    with p = L {
        let m = Map<Count, Inc> { inner: Count { n: 0, max: 3 }, f: Inc {} };
        sum<Map<Count, Inc>>[p](&mut m)
    }
}
