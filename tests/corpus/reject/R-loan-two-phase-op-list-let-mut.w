// corpus.md §5.S.2 R-loan-two-phase-op-list-let-mut ❌ R-Loan: `op_list(&d, m, { w = &*m; 0usize })` with `m = &mut b`, a device op's buffer held in a local: the reborrow `w = &*m` in the offset operand comes after the use of `m`; the device writes through argument 2, which ends `w`'s loan, and `load_le(w, …)` uses it (R-Loan clause 15; R-Sys clause 3; decision 7776)
// Only `write_through_operand` (from `device_args`) ends the loan; its mutant `→ ()` accepted this. Unchecked, the read after the listing meets `b` written under `w`: frozen-referent.
//~ ERROR R-Loan @18
//~ UNCHECKED violation frozen-referent
fn main[sy: Sys]() -> u32 {
    let b: Array[64] u8 = array_repeat(0u8, 64);
    let c: Array[64] u8 = array_repeat(0u8, 64);
    let w = &c;
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let m = &mut b;
            let r = sys_run[sy](op_list(&d, array_view_mut(m), { w = &*m; 0usize }));
            let x = sys_run[sy](op_close(d));
            ()
        },
        Err(e) => ()
    };
    load_le<u32>(array_view(w), 0usize)
}
