// corpus.md §5.W.17 A-iter-zip-two-nested ✅ R-Loan: one canonical clause pulls two nested trait capabilities in turn (decision 4061; formerly R-Loan)
// `Iter.next(&mut __self.a)` then `Iter_.next(&mut __self.b)`: neither nested installation has a state for the first result to borrow, and the two `&mut` lend apart fields. Pairs (1,2), (2,3), (3,4) multiplied: value 20.
//~ OUTCOME value 20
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
struct Pair<X, Y>: destruct { x: X, y: Y }
struct Zip<A, B>: destruct { a: A, b: B }
handler Iter__Zip<A, B, X: forget, Y: forget>[ia: Iter<A, X> row {diverge}, ib: Iter<B, Y> row {diverge}] for Iter<Zip<A, B>, Pair<X, Y>> {
    tail next(__self: &mut Zip<A, B>) {
        match ia.next(&mut __self.a) {
            Some(x) => match ib.next(&mut __self.b) { Some(y) => Some<Pair<X, Y>>(Pair<X, Y> { x: x, y: y }), None => { destroy x; None<Pair<X, Y>>() } },
            None => None<Pair<X, Y>>(),
        }
    }
}
canon<A: canon(Iter<X>), B: canon(Iter<Y>), X: forget, Y: forget> Iter<Zip<A, B>, Pair<X, Y>> = Iter__Zip<A, B, X, Y>;
fn main() -> Int {
    let z = Zip<Count, Count> { a: Count { n: 0, max: 3 }, b: Count { n: 1, max: 9 } };
    let s = 0;
    with h = canon Iter<Zip<Count, Count>, Pair<Int, Int>> {
        loop { match h.next(&mut z) { Some(p) => { s = s +% p.x *% p.y }, None => { break } } }
    };
    s
}
