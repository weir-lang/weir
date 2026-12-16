// corpus.md §5.S.2 R-loan-two-phase-op-list-repointed-stored ❌ R-Loan: `op_list(&d, m, { w = &*m; m = &mut c; 0usize })`: the device op's buffer operand is activated where its reservation points, `b`, though the later operand re-pointed `m` at `c`; the device's write ends `w`'s loan and `load_le(w, …)` uses it (R-Loan clause 16; R-Sys clause 3; decision 8080)
// The fuzzer's witness (mutant 93565, spikes/r7820-records/deep-findings/m93565-two-phase-reborrow-stored.w), accepted on unmutated master. Unchecked, the read after the listing meets `b` written under `w`: frozen-referent.
//~ ERROR R-Loan @22
//~ UNCHECKED violation frozen-referent
fn main[sy: Sys]() -> u32 {
    let b: Array[64] u8 = array_repeat(0u8, 64);
    let c: Array[64] u8 = array_repeat(0u8, 64);
    let w = &c;
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let m = &mut b;
            let r = sys_run[sy](op_list(&d, array_view_mut(m), {
                w = &*m;
                m = &mut c;
                0usize
            }));
            let x = sys_run[sy](op_close(d));
            ()
        },
        Err(e) => (),
    };
    load_le<u32>(array_view(w), 0usize)
}
