// corpus.md §5.S.2 R-loan-state-handle-rc-shared ❌ W-Type: R-loan-state-handle-rc under a `shared` receiver (hole, decision 7359)
// W-Type reports `&mut **self.m` twice, as under an exclusive receiver. R-Loan's line, the write `*w = 5` ending `p`'s behind loan of `*self` (`state_target`), not exempt as the state a `shared` receiver's clause borrows (R-Loan clause 4, `unfrozen_state`), was deleted with decision 7770.
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
effect Go { tail op go() -> Int; }
handler S[fr: Free[heap]](mut m: Rc[heap] &mut Int) for Go shared {
    tail go() { let w = &mut **self.m; let p = &*self.m; *w = 5; let v = **p; v }
    finally { let b = self.m; destroy[fr] b }
}
fn main[al: Alloc, fr: Free]() -> Int { let x = 1; with h = S[fr](rc[al](&mut x)) { h.go() } }
