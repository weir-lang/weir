// corpus.md §5.D.1 R-loan-throw-leaves-a-borrow-stored-where-an-op-lends ❌ R-Loan: `f` stores `&*o` in what `e` lends, writes `*o` and throws: the borrow is there past the abort
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H(k: &mut &mut &Int) for E { tail get() { reb(*self.k) } tail rd() { ***self.k } }
handler Catch for Throw { raise throw(m: Str) { () } }
fn f[e: E, t: Throw](o: &mut Int) -> Unit { let q = e.get(); *q = &*o; *o = 3; t.throw("x") }
fn main() -> Int { let z = 1; let r0 = &z; let r = &mut r0; let n = 0; with h = H(&mut r) { with c = Catch { f[h, c](&mut n) }; h.rd() } }
