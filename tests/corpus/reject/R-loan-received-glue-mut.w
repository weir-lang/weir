// corpus.md §5.S.2 R-loan-received-glue-mut ❌ R-Loan: drop glue borrows its field `self.r: &mut Int` shared, writes `*self.r`, then reads through the borrow (hole 7134: G7)
// Glue receives `*self` and below it a stand-in for each borrow position its fields hold (`receive_self`), so `*self.r = 5` ends `y`'s loan of `self.r` (R-Loan clause 15). Before, glue's field nodes had no origins and its `self` held nothing. Unchecked, frozen-referent reports `**y`. Witness: spikes/r7100-entry/l-glue.w (cell G7, spikes/r7100-entry/entry-audit.md).
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
struct S: destruct { r: &mut Int } drop {
    let y = &self.r;
    *self.r = 5;
    let z = **y;
}
fn main() -> Int {
    let n = 0;
    let s = S { r: &mut n };
    destroy s;
    n
}
