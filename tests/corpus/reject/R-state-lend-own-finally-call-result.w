// corpus.md §5.S.2 R-state-lend-own-finally-call-result ❌ R-HandOut, R-Loan: in `finally[c]`, `get2[c](&n)` (a callee handed the own capability and a local's borrow, returning either) kept across `self.x = 5`
// Found by the hunt of decision 8050. The result's own loan is `&n`'s, and before 8050 it refined that loan alone, at `n`'s path: the state it reaches through `c` lent nothing, so the write of `self.x` met none of it. The loan now also lends `self`'s storage at a path no loan knows (R-Loan clause 3), so the write ends it.
//~ ERROR R-HandOut @9
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
effect Rd { tail op peek() -> &Int; }
fn get2[k: Rd](r: &Int) -> &Int { if *r > 0 { k.peek() } else { r } }
handler S(mut x: Int) for Rd {
    tail peek() { &self.x }
    finally[c] { let n = 1; let p = get2[c](&n); self.x = 5; let v = *p; () }
}
fn main() -> Unit { with h = S(1) { () } }
