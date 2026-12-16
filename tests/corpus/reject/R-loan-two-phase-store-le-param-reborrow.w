// corpus.md §5.S.2 R-loan-two-phase-store-le-param-reborrow ❌ R-Loan: `store_le[p](&mut *q, 0usize, { w = &*q; 7u32 })` through a parameter `q: &mut Array[4] u8`: the reborrow operand `&mut *q` is two-phase while the value operand takes `w = &*q`; the store writes through argument 1, which ends `w`'s loan, and `load_le(w, …)` uses it (R-Loan clauses 14, 15; decision 7776)
// Only `write_through_operand` ends the loan; its mutant `→ ()` accepted this. Unchecked, the read after the store meets the caller's `b` written under `w`: frozen-referent.
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
fn put[p: Panic](q: &mut Array[4] u8) -> u32 {
    let c: Array[4] u8 = array_repeat(0u8, 4);
    let w = &c;
    store_le<u32>[p](array_view_mut(&mut *q), 0usize, { w = &*q; 7u32 });
    load_le<u32>(array_view(w), 0usize)
}
fn main[p: Panic]() -> u32 {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    put[p](&mut b)
}
