// corpus.md §5.S.2 R-loan-received-glue-mut-struct ❌ R-Loan: drop glue borrows `(*self.h).r` of its field `h: &mut S2` shared, writes through it, then reads through the borrow (hole 7134: G7)
// The `&mut Int` that `*self.h` holds gets a stand-in below the field's; the write ends `y`'s loan. Unchecked, frozen-referent reports `**y`. Witness: spikes/r7100-entry/l-glue-struct.w (cell G7, spikes/r7100-entry/entry-audit.md).
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct S: destruct { h: &mut S2 } drop {
    let y = &(*self.h).r;
    *(*self.h).r = 5;
    let z = **y;
}
fn main() -> Int {
    let n = 0;
    let s2 = S2 { r: &mut n };
    let s = S { h: &mut s2 };
    destroy s;
    n
}
