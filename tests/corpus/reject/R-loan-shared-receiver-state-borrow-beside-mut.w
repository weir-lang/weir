// corpus.md §5.S.2 R-loan-shared-receiver-state-borrow-beside-mut ❌ R-Loan, R-SharedState, W-Type: under a `shared` receiver a clause takes `&mut *self.p` (R-SharedState: it writes no state) and `&*self.p` beside it; the shared borrow ends nothing, the write through `m` ends it (found by mutation: `unfrozen_state`, decision 7335)
// A shared borrow of state a `shared` receiver's clause takes ends no `&mut` (`unfrozen_state`, R-Loan clause 4): no clause there writes state, so in a well-formed program no exclusive loan of it is live, and only an ill-formed one tells the exemption apart. The write `*m = 1` ends `s`'s loan, R-Loan at `*s`, not at the write.
//~ ERROR R-SharedState @9
//~ ERROR W-Type @9
//~ ERROR R-Loan @12
effect Poke { tail op poke() -> Int; }
handler HP(p: &mut Int) for Poke shared {
    tail poke() {
        let m = &mut *self.p;
        let s = &*self.p;
        *m = 1;
        *s
    }
}
fn main() -> Int { let n = 0; with c = HP(&mut n) { c.poke() } }
