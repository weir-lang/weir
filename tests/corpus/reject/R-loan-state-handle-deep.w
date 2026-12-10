// corpus.md §5.S.2 R-loan-state-handle-deep ❌ W-Type: two handles deep, `Rc[heap] Rc[heap] &mut &mut Int` in the handler's state, the `&mut x` two levels below the inner payload: `w = &mut ****self.m`, `p = &**self.m`, `*w = 5`, then `***p` (hole, decision 7359)
// W-Type reports `&mut ****self.m` twice: an `&mut` reborrowed through a handle (read-only there, W-Type clause 15) and one pointing into storage an `Rc` reaches. R-Loan's line, `handle_holder` resolving handle by handle to the state's node (decision 7193), where `state_target` named `*self`, was deleted with decision 7770.
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
effect Go { tail op go() -> Int; }
handler S[fr: Free[heap]](mut m: Rc[heap] Rc[heap] &mut &mut Int) for Go {
    tail go() { let w = &mut ****self.m; let p = &**self.m; *w = 5; let v = ***p; v }
    finally { let b = self.m; destroy[fr] b }
}
fn main[al: Alloc, fr: Free]() -> Int { let x = 1; let y = &mut x; with h = S[fr](rc[al](rc[al](&mut y))) { h.go() } }
