// corpus.md §5.S.2 R-loan-received-fn-byval-rc ❌ W-Type, R-Spawn: a function receiving by value an `S { h: &Rc[heap] S2 }` writes through the `&mut` the `Rc` holds, then reads it through the same shared `h` (hole 7132: G3)
// `x.h` is a shared position through which a handle reaches an `&mut`: W-Type rejects the write through it (W-Type clause 15), the one report. Before decision 7770 `x.h` was a loan held from the caller (`LoanAt::Param`, R-Loan clause 11) which the write ended, R-Loan at the read, as decision 6723's write through `w = &b` was where it ran by name. Unchecked, frozen-referent reports the read. Witness: spikes/r7100-entry/s-fn-vRc.w (cell G3, spikes/r7100-entry/entry-audit.md).
//~ ERROR W-Type @9
//~ ERROR R-Spawn @15
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct S: forget { h: &Rc[heap] S2 }
fn f(x: S) -> Int {
    *(*x.h).r = 5;
    *(*x.h).r
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = f(S { h: &b });
    destroy b;
    v
}
