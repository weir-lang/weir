// corpus.md §5.W.17 R-iter-fnmut-capture-written-while-held ❌ R-Loan: the captured local is written between two pulls of a `Map` whose closure holds `&mut` of it
// `t` holds `Tally { n: &mut k }`; writing `k` ends that exclusive loan (*Exclusivity*), so the second pull hands on a `t` holding the ended loan (R-Loan), as for any struct with an `&mut` field. A read of `k` there is no conflict: a read ends no loan. Static only.
//~ ERROR R-Loan @34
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
struct Tally: forget { n: &mut Int }
handler Fn1__Tally for Fn1<Tally, Int, Int> { tail call(__self: &mut Tally, a: Int) { *__self.n = *__self.n +% 1; a } }
canon Fn1<Tally, Int, Int> = Fn1__Tally;
fn main() -> Int {
    let k = 0;
    let t = Map<Count, Tally> { inner: Count { n: 0, max: 3 }, f: Tally { n: &mut k } };
    with h = canon Iter<Map<Count, Tally>, Int> {
        let a = match h.next(&mut t) { Some(v) => v, None => 0 };
        k = 10;
        let b = match h.next(&mut t) { Some(v) => v, None => 0 };
        a +% b
    }
}
