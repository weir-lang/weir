// corpus.md §5.S.2 R-loan-two-phase-store-le-let-mut ❌ R-Loan: `store_le[p](m, 0usize, { w = &*m; 7u32 })` with `m = &mut b`: the reborrow `w = &*m` in the value operand comes after the use of `m` as argument 1, so that use ends nothing; the store then writes through `m`, which ends `w`'s loan, and `load_le(w, …)` uses it (R-Loan clause 15; decision 7776)
// Only `write_through_operand` ends the loan; its mutant `→ ()` accepted this. Unchecked, the read after the store meets `b` written under `w`: frozen-referent.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
fn main[p: Panic]() -> u32 {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let c: Array[4] u8 = array_repeat(0u8, 4);
    let m = &mut b;
    let w = &c;
    store_le<u32>[p](array_view_mut(m), 0usize, { w = &*m; 7u32 });
    load_le<u32>(array_view(w), 0usize)
}
