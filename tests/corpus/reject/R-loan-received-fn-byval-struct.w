// corpus.md §5.S.2 R-loan-received-fn-byval-struct ❌ R-Loan: a function receiving by value an `S { h: &mut S2 }` borrows `(*x.h).r` shared, writes through it, then reads through the borrow (hole 7132: G3)
// A by-value parameter's fields are received like its borrows: the `&mut S2` in `x.h` and the `&mut Int` in that `S2` each get a stand-in, so the write ends `y`'s loan. Before, nothing stood behind a borrow a by-value parameter's field holds. Unchecked, frozen-referent reports `**y`. Witness: spikes/r7100-entry/s-fn-vS.w (cell G3, spikes/r7100-entry/entry-audit.md).
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct S: forget { h: &mut S2 }
fn f(x: S) -> Int {
    let y = &(*x.h).r;
    *(*x.h).r = 5;
    **y
}
fn main() -> Int {
    let n = 0;
    let s2 = S2 { r: &mut n };
    f(S { h: &mut s2 })
}
//| struct S2: forget { r: &mut Int }
//| struct S: forget { h: &mut S2 }
//| fn f(x: S) -> Int {
//|     let y = &x.h.r;
//|     *x.h.r = 5;
//|     **y
//| }
//| fn main() -> Int {
//|     let n = 0;
//|     let s2 = S2 { r: &mut n };
//|     f(S { h: &mut s2 })
//| }
