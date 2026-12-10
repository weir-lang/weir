// corpus.md §5.K.197 R-model-frozen-ref-holder-write ❌ W-Type: R-model-frozen-ref-holder with the write made through `w = &q` itself, then read through `w`; unchecked, frozen-referent fires at the read in Kernel W as in the interpreter (hole 6723, found by `just mutate-set` seed 1, mutant 120376)
// `*w.r = 5` writes `n` through the `&mut n` the cell holds, reached through `w`, which freezes it (decision 6701): W-Type rejects it, the `&mut` read-only there (W-Type clause 15), the one report. Until decision 7770 deleted the route (and the model's `writeEndsWalked`), the write ended `w`'s loan once its place was walked, so `*(*w).r` was R-Loan.
//~ ERROR W-Type @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let a = arena[al]();
    let q = alloc_ref(a, S2 { r: &mut n });
    let w = &q;
    *w.r = 5;
    *(*w).r
}
