// corpus.md §5.S.2 R-loan-two-phase-op-list-field ❌ R-Loan: `op_list(&d, &mut s.b, { w = &s.b; 0usize })`, a device op's buffer in a struct field: the two-phase operand `&mut s.b` lets the offset operand take `w = &s.b`; the device writes through argument 2, which ends `w`'s loan, and `load_le(w, …)` uses it (R-Loan clauses 14, 15; R-Sys clause 3; decision 7776)
// Only `write_through_operand` (from `device_args`) ends the loan; its mutant `→ ()` accepted this. Unchecked, the read after the listing meets `s` written under `w`: frozen-referent.
//~ ERROR R-Loan @18
//~ UNCHECKED violation frozen-referent
struct S: forget { b: Array[64] u8 }
fn main[sy: Sys]() -> u32 {
    let s = S { b: array_repeat(0u8, 64) };
    let c: Array[64] u8 = array_repeat(0u8, 64);
    let w = &c;
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let r = sys_run[sy](op_list(&d, array_view_mut(&mut s.b), { w = &s.b; 0usize }));
            let x = sys_run[sy](op_close(d));
            ()
        },
        Err(e) => ()
    };
    load_le<u32>(array_view(w), 0usize)
}
