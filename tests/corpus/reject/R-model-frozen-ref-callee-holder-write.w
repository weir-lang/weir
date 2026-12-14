// corpus.md §5.K.197 R-model-frozen-ref-callee-holder-write ❌ W-Type, R-Spawn: R-loan-handle-rc-callee-holder-write with an `alloc_ref` cell's handle, inside Kernel W (hole 6724)
// W-Type rejects the write through the cell's `&mut n`, read-only there (W-Type clause 15), the one report. Until decision 7770 deleted entry loans of shared positions (`param_loan`), R-Loan also reported the read through `h`: `h` lent its referent at entry and the write ended that loan. Unchecked, frozen-referent reports the read.
//~ ERROR W-Type @7
//~ ERROR R-Spawn @12
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn wr(h: &Ref[_] S2) -> Int { *(*h).r = 5; *(*h).r }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let a = arena[al]();
    let b = alloc_ref(a, S2 { r: &mut n });
    wr(&b)
}
