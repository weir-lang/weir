// corpus.md §5.S.2 R-loan-state-handle-rc ❌ W-Type: in a clause, `w = &mut **self.m` reborrows the `&mut x` an `Rc` held in the handler's state holds, `p = &*self.m` borrows that payload, `*w = 5` writes `x`, then `**p` reads it (hole, decision 7359; Finding 7357, spikes/r7100-loan/state-handle/rc-in-WPXR.w)
// W-Type reports `&mut **self.m` twice: an `&mut` reborrowed through a handle (read-only there, W-Type clause 15) and one pointing into storage an `Rc` reaches. `handle_reach` once resolved where the payload's `&mut` points from the origins of the state's node, which in a clause holds none of what its fields borrow (decision 1460), so `p` took no loan; decision 7359 resolved it through `state_target` to `*self`, and R-Loan reported `p` ending `w`, until decision 7770 deleted `behind_loan`'s handle branch.
//~ ERROR W-Type @7
//~ UNCHECKED violation frozen-referent
effect Go { tail op go() -> Int; }
handler S[fr: Free[heap]](mut m: Rc[heap] &mut Int) for Go {
    tail go() { let w = &mut **self.m; let p = &*self.m; *w = 5; let v = **p; v }
    finally { let b = self.m; destroy[fr] b }
}
fn main[al: Alloc, fr: Free]() -> Int { let x = 1; with h = S[fr](rc[al](&mut x)) { h.go() } }
