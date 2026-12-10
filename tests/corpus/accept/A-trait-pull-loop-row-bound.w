// corpus.md §5.W.17 A-trait-pull-loop-row-bound ✅ R-Loan, R-HandOut: a pull loop through a trait capability parameter whose bound row `{diverge}` names no effect that lends: the write-back through `&mut I` holds no Δ_inst state, so the second `next` enters nothing borrowed (decision 3862)
// `it.next(x)` stores through `&mut I` what a clause may store; with the instance unknown, a Δ_inst state is possible only where a Δ_inst op can lend, and those ops are within the clause row, here `{diverge}` (R-HandOut clause 4). The surface writes this row on every trait-bound capability parameter (the trait row, plus `diverge` unless every op is `terminates`), which every canonical installation is within (R-Canon clause 7). Value 1+2+3+4 = 10.
//~ OUTCOME value 10
effect Iter<Self_> { tail op next(__self: &mut Self_) -> Option<Int>; }
struct Count: destruct { n: Int, max: Int }
handler Iter__Count for Iter<Count> {
    tail next(__self: &mut Count) {
        if __self.n < __self.max { __self.n = __self.n +% 1; Some<Int>(__self.n) } else { None<Int>() }
    }
}
canon Iter<Count> = Iter__Count;
fn sum<I>[it: Iter<I> row {diverge}](x: &mut I) -> Int {
    let s = 0;
    for k in 0..8 { match it.next(x) { Some(v) => { s = s +% v }, None => () } };
    s
}
fn main() -> Int {
    let c = Count { n: 0, max: 4 };
    with h = canon Iter<Count> { sum<Count>[h](&mut c) }
}
//| fn sum<I: Iter>(it: &mut I) -> Int {
//|     let s = 0;
//|     for k in 0..8 { match it.next() { Some(x) => { s = s +% x }, None => () } };
//|     s
//| }
