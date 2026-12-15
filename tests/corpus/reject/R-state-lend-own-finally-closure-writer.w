// corpus.md §5.S.2 R-state-lend-own-finally-closure-writer ❌ R-HandOut, R-Loan: in `finally[c]`, `p = c.peek()`, a closure writing `self.x` called by name, then a closure reading `*p` called
// Found by the hunt of decision 8050. The call of `k` runs its write of `self.x` (R-Loan clause 15: code run writes what its body writes), which ends the result's loan of `self`'s state; the closure `kr` holds that loan, so calling it is R-Loan.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
effect Rd { tail op peek() -> &Int; }
handler S(mut x: Int) for Rd {
    tail peek() { &self.x }
    finally[c] { let p = c.peek(); let kr = || -> Int { *p }; let k = || -> Unit { self.x = 5 }; k(); let v = kr(); () }
}
fn main() -> Unit { with h = S(1) { () } }
