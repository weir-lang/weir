// corpus.md §5.S.2 R-state-lend-own-finally-callee-write ❌ R-HandOut, R-Loan: R-state-lend-own-finally-write with the write made by a callee handed `&mut self.x` (`bump`)
// Found by proof (decision 8012's p4). The callee's `&mut` operand writes `self.x` (R-Footprint), which ends the own capability's result's loan of `self`'s state (R-Loan clause 15, decision 8050); `*p` after it is R-Loan.
//~ ERROR R-HandOut @9
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
effect Rd { tail op peek() -> &Int; }
fn bump(q: &mut Int) -> Unit { *q = 5 }
handler S(mut x: Int) for Rd {
    tail peek() { &self.x }
    finally[c] { let p = c.peek(); bump(&mut self.x); let v = *p; () }
}
fn main() -> Unit { with h = S(1) { () } }
