// corpus.md §5.S.2 R-frozen-state-shared-clause-under-finally ❌ R-Loan, R-SharedState: R-frozen-state-own-field-shared-receiver's clause entered from another handler's `finally`
// `F`'s `finally` performs `c.go()`, so a clause of the `shared` handler `H` runs above a `finally` frame. The borrow `&self.x` it takes is the clause's, not the `finally`'s (`M::in_finally` stops at the first clause frame from the top), so `Access::fin` stays unset, the borrow is `Fresh::Own`, and the unchecked run reports frozen-referent at `*p` after `self.x = 5`, where a borrow counted as the `finally`'s would read the 5 (decision 8204).
//~ ERROR R-SharedState @9
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
effect E { tail op go() -> Int; }
handler H(mut x: Int) for E shared {
    tail go() {
        let p = &self.x;
        self.x = 5;
        *p
    }
}
effect T { tail op t() -> Unit; }
handler F[c: E] for T { tail t() { () } finally { if c.go() == 5 { event("five") } else { event("one") } } }
fn main() -> Int { with h = H(1) { with f = F[h] { f.t() }; 0 } }
