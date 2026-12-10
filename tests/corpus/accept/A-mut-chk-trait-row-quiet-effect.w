// corpus.md §5.K.194 A-mut-chk-trait-row-quiet-effect ✅ R-Loan, R-HandOut: A-trait-pull-loop-row-bound with the bound row `{diverge, Tick}`: `Tick`'s op returns an `Int` and lends nothing, so the write-back through `&mut I` still holds no Δ_inst state (decision 3886)
// Kills `row_lends`' `name != DIVERGE && effect_lends(…)` with `&&` replaced by `||`, under which any named effect but `diverge` lent, so the second `next` entered a borrowed state (R-Loan). Value 1+2+3+4 = 10.
//~ OUTCOME value 10
effect Tick { tail op tick() -> Int; }
effect Iter<Self_> { tail op next(__self: &mut Self_) -> Option<Int>; }
struct Count: destruct { n: Int, max: Int }
handler Iter__Count for Iter<Count> {
    tail next(__self: &mut Count) {
        if __self.n < __self.max { __self.n = __self.n +% 1; Some<Int>(__self.n) } else { None<Int>() }
    }
}
canon Iter<Count> = Iter__Count;
fn sum<I>[it: Iter<I> row {diverge, Tick}](x: &mut I) -> Int {
    let s = 0;
    for k in 0..8 { match it.next(x) { Some(v) => { s = s +% v }, None => () } };
    s
}
fn main() -> Int {
    let c = Count { n: 0, max: 4 };
    with h = canon Iter<Count> { sum<Count>[h](&mut c) }
}
