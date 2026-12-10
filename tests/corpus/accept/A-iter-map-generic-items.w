// corpus.md §5.W.17 A-iter-map-generic-items ✅ R-Loan, R-Spawn, R-Canon: an adapter generic in its items pulls an item through `&mut self.inner` and hands it beside `&mut self.f`: the item lends only that field's place, and a nested trait capability lends no state (decisions 4061–4063; formerly R-Loan, R-Spawn, R-Canon)
// `x: A` came from a perform handed `&mut __self.inner`, so its borrows, whatever `A` is, come from that one loan: Handing compares it as that place, apart from `&mut __self.f` (R-Loan), and it reaches region storage of `I` only, not of `F` (R-Spawn clause 15). `it` and `f` are canonical installations with empty rows, whose handlers have no fields (R-Canon clauses 1, 10), so `next`'s result borrows no state of theirs. The clause hands `f.call` an `A` value the nested `it` handed out, which holds handles only into what `next`'s parameter names (R-Canon clause 3). Squares of 1..4: value 30.
//~ OUTCOME value 30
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
    with h = canon Iter<Map<Count, Sq>, Int> { sum<Map<Count, Sq>>[h](&mut m) }
}
//| trait Iter { type Item; fn next(&mut self) -> Option<Self::Item>; }
//| impl<I: Iter, F: Fn1<I::Item, B>, B> Iter for Map<I, F> {
//|     type Item = B;
//|     fn next(&mut self) -> Option<B> { match self.inner.next() { Some(x) => Some(self.f.call(x)), None => None } }
//| }
