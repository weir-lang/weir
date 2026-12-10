// corpus.md §5.K.194 R-mut-chk-trait-row-lending-effect ❌ R-Loan: A-trait-pull-loop-row-bound with the bound row `{diverge, In}`, `In`'s op returning a borrow: a handler within it may lend a Δ_inst state the write-back through `&mut I` holds, which the second `next` enters (decision 3886)
// Kills `row_lends`' `name != DIVERGE` replaced with `name == DIVERGE`, under which no named effect lent, so the row read as quiet as `{diverge}` alone. As R-trait-pull-loop-unbounded, the stand-in for the unknown Δ_inst is the capability's own state node; the rejection is sound.
//~ ERROR R-Loan @15
effect In { tail op peek() -> &Int; }
effect Iter<Self_> { tail op next(__self: &mut Self_) -> Option<Int>; }
struct Count: destruct { n: Int, max: Int }
handler Iter__Count for Iter<Count> {
    tail next(__self: &mut Count) {
        if __self.n < __self.max { __self.n = __self.n +% 1; Some<Int>(__self.n) } else { None<Int>() }
    }
}
canon Iter<Count> = Iter__Count;
fn sum<I>[it: Iter<I> row {diverge, In}](x: &mut I) -> Int {
    let s = 0;
    for k in 0..8 { match it.next(x) { Some(v) => { s = s +% v }, None => () } };
    s
}
fn main() -> Int {
    let c = Count { n: 0, max: 4 };
    with h = canon Iter<Count> { sum<Count>[h](&mut c) }
}
