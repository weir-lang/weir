// corpus.md §5.W.17 A-iter-filter-loop ✅ R-Loan: a `Filter` clause pulls again in a loop and hands the item's borrow beside `&mut self.p` (decisions 4061, 4062; formerly R-Loan)
// Each pull is an `&mut __self.inner` perform on a nested canonical installation, which lends no state, so the loop's second pull enters nothing borrowed. `&x` lends the local `x`, whose value lends only `__self.inner`'s place, apart from `&mut __self.p`. A dropped item is `forget` (R-Canon clause 8). Even numbers to 10: value 30.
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
struct Filter<I, P>: destruct { inner: I, p: P }
handler Iter__Filter<I, P, A: forget>[it: Iter<I, A> row {diverge}, p: Fn1<P, &A, Bool> row {diverge}] for Iter<Filter<I, P>, A> {
    tail next(__self: &mut Filter<I, P>) {
        loop {
            match it.next(&mut __self.inner) {
                Some(x) => { if p.call(&mut __self.p, &x) { return Some<A>(x) } else { () }; destroy x },
                None => { return None<A>() },
            }
        }
    }
}
canon<I: canon(Iter<A>), P: canon(Fn1<&A, Bool>), A: forget> Iter<Filter<I, P>, A> = Iter__Filter<I, P, A>;
struct Even: destruct {}
handler Fn1__Even for Fn1<Even, &Int, Bool> { tail call(__self: &mut Even, a: &Int) { bit_and(*a, 1) == 0 } }
canon Fn1<Even, &Int, Bool> = Fn1__Even;
fn main() -> Int {
    let f = Filter<Count, Even> { inner: Count { n: 0, max: 10 }, p: Even {} };
    with h = canon Iter<Filter<Count, Even>, Int> { sum<Filter<Count, Even>>[h](&mut f) }
}
//| impl<I: Iter<A>, P: Fn1<&A, Bool>, A: forget> Iter<A> for Filter<I, P> {
//|     fn next(&mut self) -> Option<A> {
//|         loop { match self.inner.next() { Some(x) => { if self.p.call(&x) { return Some(x) } }, None => { return None } } }
//|     }
//| }
