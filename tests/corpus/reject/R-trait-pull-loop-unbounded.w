// corpus.md §5.W.17 R-trait-pull-loop-unbounded ❌ R-Loan: A-trait-pull-loop-row-bound without the row bound: any handler of `Iter<I>` may be supplied, one whose Δ_inst op lends a state the write-back through `&mut I` may hold, which the second `next` enters (decision 3862)
//~ ERROR R-Loan @14
// The stand-in for the unknown Δ_inst is the capability's own state node (`op_deps`); a Core W parameter with no row admits a lending handler, so the rejection is sound.
effect Iter<Self_> { tail op next(__self: &mut Self_) -> Option<Int>; }
struct Count: destruct { n: Int, max: Int }
handler Iter__Count for Iter<Count> {
    tail next(__self: &mut Count) {
        if __self.n < __self.max { __self.n = __self.n +% 1; Some<Int>(__self.n) } else { None<Int>() }
    }
}
canon Iter<Count> = Iter__Count;
fn sum<I>[it: Iter<I>](x: &mut I) -> Int {
    let s = 0;
    for k in 0..8 { match it.next(x) { Some(v) => { s = s +% v }, None => () } };
    s
}
fn main() -> Int {
    let c = Count { n: 0, max: 4 };
    with h = canon Iter<Count> { sum<Count>[h](&mut c) }
}
