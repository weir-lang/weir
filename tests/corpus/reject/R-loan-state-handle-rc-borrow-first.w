// corpus.md §5.S.2 R-loan-state-handle-rc-borrow-first ❌ W-Type: R-loan-state-handle-rc with `p = &*self.m` taken before `w = &mut **self.m` (hole, decision 7359; Finding 7357, spikes/r7100-loan/state-handle/rc-in-PWXR.w)
// W-Type reports `&mut **self.m` twice, as in R-loan-state-handle-rc. R-Loan's line, `&mut **self.m` ending `p`'s loan of `*self` (`state_target`), was deleted with decision 7770.
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
effect Go { tail op go() -> Int; }
handler S[fr: Free[heap]](mut m: Rc[heap] &mut Int) for Go {
    tail go() { let p = &*self.m; let w = &mut **self.m; *w = 5; let v = **p; v }
    finally { let b = self.m; destroy[fr] b }
}
fn main[al: Alloc, fr: Free]() -> Int { let x = 1; with h = S[fr](rc[al](&mut x)) { h.go() } }
