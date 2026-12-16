// corpus.md §5.S.2 R-loan-two-phase-store-be-field ❌ R-Loan: `store_be[p](&mut s.b, 0usize, { w = &s.b; 7u32 })`, a struct field's bytes: the two-phase operand `&mut s.b` lets the value operand take `w = &s.b`; the store writes through argument 1, which ends `w`'s loan, and `load_le(w, …)` uses it (R-Loan clauses 14, 15; decision 7776)
// Only `write_through_operand` ends the loan; its mutant `→ ()` accepted this. Unchecked, the read after the store meets `s` written under `w`: frozen-referent.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct S: forget { b: Array[4] u8 }
fn main[p: Panic]() -> u32 {
    let s = S { b: array_repeat(0u8, 4) };
    let c: Array[4] u8 = array_repeat(0u8, 4);
    let w = &c;
    store_be<u32>[p](array_view_mut(&mut s.b), 0usize, { w = &s.b; 7u32 });
    load_le<u32>(array_view(w), 0usize)
}
