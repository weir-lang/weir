// corpus.md §5.S.2 R-loan-two-phase-store-le-view ❌ R-Loan: `store_le[p](v, 0usize, { w = &*v; 7u32 })` with `v = slice_mut[p](&mut b, 0, 4)`, a `&mut Slice u8` view: the reborrow `w = &*v` in the value operand comes after the use of `v`; the store writes through the view, which ends `w`'s loan, and `load_le[p](w, …)` uses it (R-Loan clause 15; decision 7776)
// Only `write_through_operand` ends the loan; its mutant `→ ()` accepted this. Unchecked, the read after the store meets the byte array written under `w`: frozen-referent.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
fn main[p: Panic]() -> u32 {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let c: Array[4] u8 = array_repeat(0u8, 4);
    let v = slice_mut[p](array_view_mut(&mut b), 0, 4);
    let w = slice[p](array_view(&c), 0, 4);
    store_le<u32>[p](v, 0usize, { w = &*v; 7u32 });
    load_le<u32>[p](w, 0usize)
}
