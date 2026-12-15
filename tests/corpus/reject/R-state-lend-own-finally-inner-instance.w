// corpus.md §5.S.2 R-state-lend-own-finally-inner-instance ❌ R-HandOut, R-Loan: `finally[c]` installs `T[c]`, whose `go()` returns `r.peek()` through its Δ_inst; the body keeps `t.go()` across `self.x = 5`
// Found by the hunt of decision 8050. The inner instance's result borrows its Δ_inst's state, here `c`'s, the own instance's (R-HandOut clause 5; R-Loan clause 6): it lends `self`'s storage (decision 8050), which the write ends.
//~ ERROR R-HandOut @10
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
effect Rd { tail op peek() -> &Int; }
effect Go { tail op go() -> &Int; }
handler T[r: Rd](mut z: Int) for Go { tail go() { r.peek() } }
handler S(mut x: Int) for Rd {
    tail peek() { &self.x }
    finally[c] { with t = T[c](0) { let p = t.go(); self.x = 5; let v = *p; () } }
}
fn main() -> Unit { with h = S(1) { () } }
