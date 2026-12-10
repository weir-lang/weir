// corpus.md §5.S.2 R-loan-handle-rc-holder-write ❌ W-Type: as R-loan-handle-rc-holder, the write through the `&mut n` an `Rc` holds made through `w = &b` itself, then read through `w` (hole 6723, found by `just mutate-set` seed 1, mutant 7747)
// `w` freezes what the `&mut n` in `b`'s payload reaches (decision 6701). W-Type rejects `*(*w).r = 5` (W-Type clause 15), the one report: R-Loan's at the read, the write ending `w`'s own loan (R-Loan clause 15), went with decision 7770. Unchecked, frozen-referent reports the read.
//~ ERROR W-Type @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let w = &b;
    *(*w).r = 5;
    let x = *(*w).r;
    destroy b;
    x
}
