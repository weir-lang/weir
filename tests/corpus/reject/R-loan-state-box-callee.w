// corpus.md §5.S.2 R-loan-state-box-callee ❌ R-Loan: a `Box[heap] &mut Int` in the handler's state, `p = &*self.m`, then a callee handed `&mut **self.m` writes `x`, then `**p` (hole, decision 7359; the `Box` control of Finding 7357 refused the direct write but not the callee)
// `borrow_target` fell back to `*self` only for a field path (`self_field_path`), not a box's payload, so `&mut **self.m` lent no storage and its activation ended nothing; `state_target` keys on the place holding the borrow lying in the state's storage instead (a box's payload there too), which also closes Finding 7356's asymmetry.
//~ ERROR R-Loan @7
//~ UNCHECKED violation frozen-referent
effect Go { tail op go() -> Int; }
handler S[fr: Free[heap]](mut m: Box[heap] &mut Int) for Go {
    tail go() { let p = &*self.m; mzs1(&mut **self.m, 5); let v = **p; v }
    finally { let b = self.m; destroy[fr] b }
}
fn mzs1(h: &mut Int, x: Int) -> Unit { *h = x }
fn main[al: Alloc, fr: Free]() -> Int { let x = 1; with h = S[fr](new[al] (&mut x)) { h.go() } }
