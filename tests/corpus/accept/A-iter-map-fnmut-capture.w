// corpus.md §5.W.17 A-iter-map-fnmut-capture ✅ R-Loan: a `Map` whose closure holds an `&mut` capture is pulled to the end, then the captured local is read (decision 4061; formerly R-Loan)
// The clause pulls through `&mut __self.inner`, then calls `f` through `&mut __self.f`: the nested capabilities lend no state, so the second `&mut` perform enters nothing the first one's result borrows. `k` is read once `t`, which holds `&mut k`, is dead. Value 1+2+3 + 3 = 9.
//~ OUTCOME value 9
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
    let s = with h = canon Iter<Map<Count, Tally>, Int> { sum<Map<Count, Tally>>[h](&mut t) };
    s +% k
}
