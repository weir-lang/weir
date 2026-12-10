// corpus.md §5.S.2 R-loan-received-glue-callee-mm-struct ❌ R-Loan: drop glue borrows `(**self.h).r` of its field `h: &mut &mut S2` shared, hands `&mut *self.h` to a callee that writes through it, then reads through the borrow (hole 7134, the stream's hunt)
// `w1`'s footprint for its parameter is everything below it, and the argument `&mut *self.h` lies over the field's stand-ins, so the call ends `y`'s loan, as a direct write does in R-loan-received-glue-mut-struct. Unchecked, frozen-referent reports `**y`. Witness: spikes/r7100-entry/hunt/ (row glue--mmS--callee1--unit) (cell G7, spikes/r7100-entry/entry-audit.md).
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn w1(x: &mut &mut S2) -> Unit { *(**x).r = 5; }
struct G: destruct { h: &mut &mut S2 } drop {
    let y = &(**self.h).r;
    w1(&mut *self.h);
    let z = **y;
}
fn main() -> Int {
    let n = 0;
    let s2 = S2 { r: &mut n };
    let m = &mut s2;
    let s = G { h: &mut m };
    destroy s;
    n
}
