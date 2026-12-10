// corpus.md §5.S.2 R-handle-mut-loan-state-handle-deep-read-first ❌ W-Type: R-loan-state-handle-deep's former neighbour: `p` read before `w` is made, which nothing observes: rejected all the same
// Formerly A-loan-state-handle-deep-read-first, value 6, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1); no `&mut` is made into storage an `Rc` or `Ref` reaches (K2); that storage is written by assignment or a built-in, whether or not anything uses the target afterwards.
//~ ERROR W-Type @6
effect Go { tail op go() -> Int; }
handler S[fr: Free[heap]](mut m: Rc[heap] Rc[heap] &mut &mut Int) for Go {
    tail go() { let p = &**self.m; let v = ***p; let w = &mut ****self.m; *w = 5; v +% *w }
    finally { let b = self.m; destroy[fr] b }
}
fn main[al: Alloc, fr: Free]() -> Int { let x = 1; let y = &mut x; with h = S[fr](rc[al](rc[al](&mut y))) { h.go() } }
