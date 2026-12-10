// corpus.md §5.S.2 R-loan-received-fn-byval-mm ❌ R-Loan: a function receiving by value an `S { r: &mut &mut Int }` borrows `*x.r` shared, writes `**x.r`, then reads through the borrow (hole 7132: G3)
// The `&mut &mut Int` in the by-value field gets one stand-in per position, so `**x.r = 5` ends `v`'s loan of `*x.r`. Unchecked, frozen-referent reports `**v`. Witness: spikes/r7100-entry/s-fn-vmm.w (cell G3, spikes/r7100-entry/entry-audit.md).
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
struct S: forget { r: &mut &mut Int }
fn f(x: S) -> Int {
    let v = &*x.r;
    **x.r = 5;
    **v
}
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    f(S { r: &mut m })
}
