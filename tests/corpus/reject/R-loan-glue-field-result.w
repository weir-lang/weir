// corpus.md §5.S.2 R-loan-glue-field-result ❌ R-Loan: a function's result borrows `*p` through a `with` whose exit destroys a state field whose glue writes `*p` (hole 6580)
// `finally` destroys `self.s`, whose drop glue writes `*p` through its `&mut` field (R-Spawn clause 13), so the `with`'s value `&*p`, held across the exit, holds an ended loan when it leaves `f`. Unchecked it trips frozen-referent, in Kernel W's semantics as in the interpreter (decision 6510).
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
struct S: destruct { r: &mut Int } drop { *self.r = 9 }
effect Nop { tail op nop() -> Unit; }
handler H(s: S) for Nop { tail nop() { () } finally { let s = self.s; destroy s } }
fn f(p: &mut Int) -> &Int {
    with h = H(S { r: &mut *p }) { h.nop(); &*p }
}
fn main() -> Int { let n = 0; let w = f(&mut n); *w }
