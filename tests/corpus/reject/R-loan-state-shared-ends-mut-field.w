// corpus.md §5.S.2 R-loan-state-shared-ends-mut-field ❌ R-Loan: in a clause of a handler whose receiver is not `shared`, a shared borrow `&self.a` of a state field ends a live `&mut self.a`, used after (found by mutation: `unfrozen_state`'s `==` and `&&`, decision 7335)
// Two-way exclusivity holds for handler state too (R-Loan clause 14, decision 7182); only a clause under a `shared` receiver, which writes no state, borrows it without ending an `&mut` (`unfrozen_state`, clause 4). Rust refuses the same (E0502). No monitor sees it: `s` is read before the write.
//~ ERROR R-Loan @10
effect Poke { tail op poke() -> Int; }
handler HP(mut a: Int, mut b: Int) for Poke {
    tail poke() {
        let m = &mut self.a;
        let s = &self.a;
        let t = *s;
        *m = 1;
        t
    }
}
fn main() -> Int { with c = HP(0, 0) { c.poke() } }
