// corpus.md §5.S.2 R-loan-received-fn-mm-struct ❌ R-Loan: a function receiving `&mut &mut S2` borrows `(**x).r` shared, writes through it, then reads through the borrow (hole 7132: G3)
// Every borrow position of `&mut &mut S2` gets a stand-in (decision 7130), so the write through the `&mut` at depth three lands on its stand-in and ends `y`'s loan. Before, a parameter had at most a referent and one node behind it. Unchecked, frozen-referent reports `**y`. Witness: spikes/r7100-entry/s-fn-mmS.w (cell G3, spikes/r7100-entry/entry-audit.md).
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn f(x: &mut &mut S2) -> Int {
    let y = &(**x).r;
    *(**x).r = 5;
    **y
}
fn main() -> Int {
    let n = 0;
    let s2 = S2 { r: &mut n };
    let m = &mut s2;
    f(&mut m)
}
//| struct S2: forget { r: &mut Int }
//| fn f(x: &mut &mut S2) -> Int {
//|     let y = &x.r;
//|     *x.r = 5;
//|     **y
//| }
//| fn main() -> Int {
//|     let n = 0;
//|     let s2 = S2 { r: &mut n };
//|     let m = &mut s2;
//|     f(&mut m)
//| }
