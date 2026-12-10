// corpus.md §5.W.17 R-canon-nested-trait-plain-install ❌ R-Canon: a canonical handler taking a trait capability is installed only canonically (decision 4061)
// `Iter__Map`'s clauses are checked with `it` and `f` as canonical installations, which lend no state (R-Canon clause 10); a plain `with` could supply any handler of `Iter<Count, Int>`, one whose fields an item may borrow. Static only.
//~ ERROR R-Canon @31
// --- shared setup ---
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
effect Fn1<Self_, A, R> { tail op call(__self: &mut Self_, a: A) -> R; }
struct Count: destruct { n: Int, max: Int }
handler Iter__Count for Iter<Count, Int> {
    tail next(__self: &mut Count) {
        if __self.n < __self.max { __self.n = __self.n +% 1; Some<Int>(__self.n) } else { None<Int>() }
    }
}
canon Iter<Count, Int> = Iter__Count;
fn sum<I>[it: Iter<I, Int> row {diverge}](x: &mut I) -> Int {
    let s = 0;
    loop { match it.next(x) { Some(v) => { s = s +% v }, None => { return s } } }
}
struct Map<I, F>: destruct { inner: I, f: F }
handler Iter__Map<I, F, A, B>[it: Iter<I, A> row {diverge}, f: Fn1<F, A, B> row {diverge}] for Iter<Map<I, F>, B> {
    tail next(__self: &mut Map<I, F>) {
        match it.next(&mut __self.inner) { Some(x) => Some<B>(f.call(&mut __self.f, x)), None => None<B>() }
    }
}
canon<I: canon(Iter<A>), F: canon(Fn1<A, B>), A, B> Iter<Map<I, F>, B> = Iter__Map<I, F, A, B>;
struct Sq: destruct {}
handler Fn1__Sq for Fn1<Sq, Int, Int> { tail call(__self: &mut Sq, a: Int) { a *% a } }
canon Fn1<Sq, Int, Int> = Fn1__Sq;
fn main() -> Int {
    let m = Map<Count, Sq> { inner: Count { n: 0, max: 4 }, f: Sq {} };
    with c = canon Iter<Count, Int> { with s = canon Fn1<Sq, Int, Int> {
        with h = Iter__Map<Count, Sq, Int, Int>[c, s] { sum<Map<Count, Sq>>[h](&mut m) }
    } }
}
