// corpus.md §5.S.2 R-loan-state-handle-field ❌ W-Type: a struct field of the handler's state holding the `Rc` (`self.m.c`), `p = &*self.m.c`, then a callee handed `&mut **self.m.c` writes `x`, then `**p` (hole, decision 7359)
// W-Type reports `&mut **self.m.c` twice: an `&mut` reborrowed through a handle (read-only there, W-Type clause 15) and one pointing into storage an `Rc` reaches. R-Loan's line, the footed operand lending `*self` through `state_target` and ending `p`'s behind loan, was deleted with decision 7770.
//~ ERROR W-Type @8
//~ UNCHECKED violation frozen-referent
struct HS: destruct { c: Rc[heap] &mut Int }
effect Go { tail op go() -> Int; }
handler S[fr: Free[heap]](mut m: HS) for Go {
    tail go() { let p = &*self.m.c; mzs1(&mut **self.m.c, 5); let v = **p; v }
    finally { let b = self.m; destroy[fr] b }
}
fn mzs1(h: &mut Int, x: Int) -> Unit { *h = x }
fn main[al: Alloc, fr: Free]() -> Int { let x = 1; with h = S[fr](HS { c: rc[al](&mut x) }) { h.go() } }
