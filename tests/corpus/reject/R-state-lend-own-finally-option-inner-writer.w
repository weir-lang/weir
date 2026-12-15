// corpus.md §5.S.2 R-state-lend-own-finally-option-inner-writer ❌ R-HandOut, R-Loan: in `finally[c]`, `Some<&Int>(c.peek())` kept across an inner instance `HW(&mut self.x)` whose clause writes `*self.g = 5`
// Found by the hunt of decision 8050. Making `&mut self.x` for the inner instance ends the result's loan of `self`'s state (R-Loan clause 15, decision 8050), which the `Option` holds; the `match` reading through it after the inner `with` is R-Loan.
//~ ERROR R-HandOut @10
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
effect Rd { tail op peek() -> &Int; }
effect Wr { tail op go() -> Unit; }
handler HW(mut g: &mut Int) for Wr { tail go() { *self.g = 5 } }
handler S(mut x: Int) for Rd {
    tail peek() { &self.x }
    finally[c] { let p = Some<&Int>(c.peek()); with d = HW(&mut self.x) { d.go() }; let v = match p { Some(r) => *r, None => 0 }; () }
}
fn main() -> Unit { with h = S(1) { () } }
