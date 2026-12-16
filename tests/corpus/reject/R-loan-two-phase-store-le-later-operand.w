// corpus.md §5.S.2 R-loan-two-phase-store-le-later-operand ❌ R-Loan: `store_le[p](&mut b, 0usize, { w = &b; 7u32 })`: the store's `&mut b` operand is two-phase while later operands are checked, so `w = &b` in the value operand ends nothing; the store then writes through argument 1, which ends `w`'s loan, and `load_le(w, …)` uses it (R-Loan clauses 14, 15; decision 7776)
// Only `write_through_operand` ends the loan: taking a two-phase operand ends no shared loan taken after it. Under its mutant `write_through_operand → ()` (the survivor of the 6db3e2886 landing's pass) this was accepted. Unchecked, the read after the store meets `b` written under `w`: frozen-referent. A-loan-two-phase-store-le-repointed is the neighbour.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
fn main[p: Panic]() -> u32 {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let c: Array[4] u8 = array_repeat(0u8, 4);
    let w = &c;
    store_le<u32>[p](array_view_mut(&mut b), 0usize, { w = &b; 7u32 });
    load_le<u32>(array_view(w), 0usize)
}
