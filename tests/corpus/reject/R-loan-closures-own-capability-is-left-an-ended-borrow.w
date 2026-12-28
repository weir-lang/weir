// corpus.md §5.D.1 R-loan-closures-own-capability-is-left-an-ended-borrow ❌ R-Loan: the closure stores `&*p` where its own capability lends, then writes `*p`, and is called with `e`
//~ ERROR R-Loan @7
//~ UNCHECKED violation frozen-referent
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H(k: &mut &mut &Int) for E { tail get() { reb(*self.k) } tail rd() { ***self.k } }
fn g[e: E](o: &mut Int) -> Unit { let c = fn[d: E] |p: &mut Int| -> Unit { let q = d.get(); *q = &*p; *p = 3; () }; c[e](o) }
fn main() -> Int { let z = 1; let r = &z; let s = &mut r; let n = 0; with h = H(&mut s) { g[h](&mut n); h.rd() } }
