// corpus.md §5.K.196 R-mut-gate-canon-nested-sole-canon ❌ R-Canon: R-canon-nested-trait-plain-install where `Iter__Map`'s is the program's only `canon` declaration, its trait capabilities installed plainly: a canonical handler taking trait capabilities is installed only canonically however many other handlers are canonical (R-Canon clause 10, decision 4061)
// (kills `src/check/reflect.rs:299:55: replace == with != in Index<'p>::nested_trait_caps`, as of c44e5395, under which a handler named by every `canon` declaration took no capability as a canonical installation: the plain install was R-Bound and the clause R-Loan)
//~ ERROR R-Canon @28
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
effect Fn1<Self_, A, R> { tail op call(__self: &mut Self_, a: A) -> R; }
struct Count: destruct { n: Int, max: Int }
handler Iter__Count for Iter<Count, Int> {
    tail next(__self: &mut Count) {
        if __self.n < __self.max { __self.n = __self.n +% 1; Some<Int>(__self.n) } else { None<Int>() }
    }
}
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
fn main() -> Int {
    let m = Map<Count, Sq> { inner: Count { n: 0, max: 4 }, f: Sq {} };
    with c = Iter__Count { with s = Fn1__Sq {
        with h = Iter__Map<Count, Sq, Int, Int>[c, s] { sum<Map<Count, Sq>>[h](&mut m) }
    } }
}
