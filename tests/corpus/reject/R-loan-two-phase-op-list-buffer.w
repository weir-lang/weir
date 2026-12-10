// corpus.md §5.S.2 R-loan-two-phase-op-list-buffer ❌ R-Loan: `op_list(&d, &mut b, { w = &b; 0usize })`, a device op's `&mut Bytes` buffer: the two-phase operand `&mut b` lets the offset operand take `w = &b`; the device writes through argument 2, which ends `w`'s loan, and `load_le(w, …)` uses it (R-Loan clauses 14, 15; R-Sys clause 3; decision 7776)
// Only `write_through_operand` (from `device_args`) ends the loan; its mutant `→ ()` accepted this. Unchecked, the read after the listing meets `b` written under `w`: frozen-referent.
//~ ERROR R-Loan @17
//~ UNCHECKED violation frozen-referent
fn main[sy: Sys]() -> u32 {
    let b: Bytes[64] = bytes_new(64);
    let c: Bytes[64] = bytes_new(64);
    let w = &c;
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let r = sys_run[sy](op_list(&d, &mut b, { w = &b; 0usize }));
            let x = sys_run[sy](op_close(d));
            ()
        },
        Err(e) => ()
    };
    load_le<u32>(w, 0usize)
}
