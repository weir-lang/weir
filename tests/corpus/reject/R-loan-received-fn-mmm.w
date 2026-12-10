// corpus.md §5.S.2 R-loan-received-fn-mmm ❌ R-Loan: a function receiving `&mut &mut &mut Int` borrows `**x` shared, writes `***x`, then reads through the borrow (hole 7132: G3)
// The write through the third `&mut` lands on the stand-in `**x`'s `&mut` points to and ends `v`'s loan of `**x` (R-Loan clause 15). Unchecked, frozen-referent reports `**v`. Witness: spikes/r7100-entry/s-fn-mmm.w (cell G3, spikes/r7100-entry/entry-audit.md).
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
fn f(x: &mut &mut &mut Int) -> Int {
    let v = &**x;
    ***x = 5;
    **v
}
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    let mm = &mut m;
    f(&mut mm)
}
