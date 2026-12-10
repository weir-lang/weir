// corpus.md §5.S.2 R-handle-mut-loan-state-handle-field-read-first ❌ W-Type: R-loan-state-handle-field's former neighbour: `p` read before the call, which nothing observes: rejected all the same
// Formerly A-loan-state-handle-field-read-first, value 6, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1); no `&mut` is made into storage an `Rc` or `Ref` reaches (K2); that storage is written by assignment or a built-in, whether or not anything uses the target afterwards.
//~ ERROR W-Type @7
struct HS: destruct { c: Rc[heap] &mut Int }
effect Go { tail op go() -> Int; }
handler S[fr: Free[heap]](mut m: HS) for Go {
    tail go() { let p = &*self.m.c; let v = **p; mzs1(&mut **self.m.c, 5); v +% **self.m.c }
    finally { let b = self.m; destroy[fr] b }
}
fn mzs1(h: &mut Int, x: Int) -> Unit { *h = x }
fn main[al: Alloc, fr: Free]() -> Int { let x = 1; with h = S[fr](HS { c: rc[al](&mut x) }) { h.go() } }
