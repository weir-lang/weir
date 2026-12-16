// corpus.md §5.S.2 R-loan-two-phase-store-le-handler-state ❌ R-Loan: `store_le[p](&mut self.b, 0usize, { w = &self.b; 7u32 })` in a clause, `b` a `mut` field of the handler's state: the two-phase operand lets the value operand take `w = &self.b`; the store writes through argument 1, which ends `w`'s loan, and `load_le(w, …)` uses it (R-Loan clauses 14, 15; decision 7776)
// Only `write_through_operand` ends the loan; its mutant `→ ()` accepted this. Refused by the loan; unchecked, before decision 7842 frozen-referent did not see the write to the instance's own state within the clause that borrowed it, so the run read the stored 7 through `w` (outcome); since, a shared borrow of an exclusive instance's own state freezes it until a clause of the instance is entered, and the load through `w` is frozen-referent.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
effect Put { tail op put() -> u32; }
handler H[p: Panic](mut b: Array[4] u8, c: Array[4] u8) for Put {
    tail put() {
        let w = &self.c;
        store_le<u32>[p](array_view_mut(&mut self.b), 0usize, { w = &self.b; 7u32 });
        load_le<u32>(array_view(w), 0usize)
    }
}
fn main[p: Panic]() -> u32 {
    with t = H[p](array_repeat(0u8, 4), array_repeat(0u8, 4)) { t.put() }
}
