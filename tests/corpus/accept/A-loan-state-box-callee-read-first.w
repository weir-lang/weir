// corpus.md §5.S.2 A-loan-state-box-callee-read-first ✅ value 6: R-loan-state-box-callee's neighbour: `p` read before the call
// Value 1 + 5.
//~ OUTCOME value 6
effect Go { tail op go() -> Int; }
handler S[fr: Free[heap]](mut m: Box[heap] &mut Int) for Go {
    tail go() { let p = &*self.m; let v = **p; mzs1(&mut **self.m, 5); v +% **self.m }
    finally { let b = self.m; destroy[fr] b }
}
fn mzs1(h: &mut Int, x: Int) -> Unit { *h = x }
fn main[al: Alloc, fr: Free]() -> Int { let x = 1; with h = S[fr](new[al] (&mut x)) { h.go() } }
