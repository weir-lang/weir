// corpus.md §5.S.2 R-state-lend-own-finally-write ❌ R-HandOut, R-Loan: in `finally[c]`, `p = c.peek()` (a result of the own capability, `&self.x`), then `self.x = 5`, then `*p`
// Found by proof (KWProofs' `ret_assignField`, decision 8012, round r7820). In `finally` the own capability stands for the own instance (R-Loan clause 6), so its op result borrows `self`'s state at a path no loan knows (clause 3); before decision 8050 the result reached the state's node but held no loan of it, and a write of a `self` path, which ends loans only (clause 15), ended nothing. Its loan now lends `self`'s storage, so `self.x = 5` ends it and `*p` is R-Loan. Frozen-referent sees the write at `*p`.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
effect Rd { tail op peek() -> &Int; }
handler S(mut x: Int) for Rd {
    tail peek() { &self.x }
    finally[c] { let p = c.peek(); self.x = 5; let v = *p; () }
}
fn main() -> Unit { with h = S(1) { () } }
