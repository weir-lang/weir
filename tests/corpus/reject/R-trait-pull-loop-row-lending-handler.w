// corpus.md §5.W.17 R-trait-pull-loop-row-lending-handler ❌ R-Bound: A-trait-pull-loop-row-bound given a plain handler whose clause performs `In`, which lends: its clause row is outside the bound `row {diverge}` (decision 3862)
//~ ERROR R-Bound @23
effect In { tail op peek() -> &Int; }
handler I(n: Int) for In { tail peek() { &self.n } }
effect Iter<Self_> { tail op next(__self: &mut Self_) -> Option<Int>; }
struct Count: destruct { n: Int, max: Int }
handler Iter__Count for Iter<Count> {
    tail next(__self: &mut Count) {
        if __self.n < __self.max { __self.n = __self.n +% 1; Some<Int>(__self.n) } else { None<Int>() }
    }
}
canon Iter<Count> = Iter__Count;
handler Peeking[c: In] for Iter<Count> {
    tail next(__self: &mut Count) { let p = c.peek(); __self.n = __self.n +% *p; Some<Int>(__self.n) }
}
fn sum<I>[it: Iter<I> row {diverge}](x: &mut I) -> Int {
    let s = 0;
    for k in 0..8 { match it.next(x) { Some(v) => { s = s +% v }, None => () } };
    s
}
fn main() -> Int {
    let c = Count { n: 0, max: 4 };
    with i = I(1) { with h = Peeking[i] { sum<Count>[h](&mut c) } }
}
