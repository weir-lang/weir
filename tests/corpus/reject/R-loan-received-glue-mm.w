// corpus.md §5.S.2 R-loan-received-glue-mm ❌ R-Loan: drop glue borrows `*self.r` of its field `r: &mut &mut Int` shared, writes `**self.r`, then reads through the borrow (hole 7134: G7)
// The field's two `&mut` positions get stand-ins below `*self`; the write through the inner one ends `v`'s loan. Unchecked, frozen-referent reports `**v`. Witness: spikes/r7100-entry/l-glue-mm.w (cell G7, spikes/r7100-entry/entry-audit.md).
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
struct S: destruct { r: &mut &mut Int } drop {
    let v = &*self.r;
    **self.r = 5;
    let z = **v;
}
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    let s = S { r: &mut m };
    destroy s;
    n
}
