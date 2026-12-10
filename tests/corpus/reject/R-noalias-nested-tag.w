// corpus.md §5.S.6 R-noalias-nested-tag ❌ R-Loan: an `&mut` copied through a callee's `noalias` parameter, handed beside the original to a clause marking it `noalias` (decision 7973)
// Route matrix row `clause-id-wow`: `idm`'s activation gives `b` its fresh tag, and `set`'s parameter gets another, so `self.q`, `b`'s copy, is not based on `x`. Unchecked, `set` writes `n` through `x`, then through `self.q`: `noalias`. Kills `Na::fresh`'s answer a constant (every activation one tag).
//~ ERROR R-Loan @8
//~ UNCHECKED violation noalias
effect Z { tail op set(x: &mut Int) -> Int; }
handler HZ(mut q: &mut Int) for Z { tail set(x: &mut Int) { *x = 1; *self.q = 2; *x } }
fn idm(x: &mut Int) -> &mut Int { x }
fn main() -> Int { let n = 0; let a = &mut n; let b = idm(a); with z = HZ(b) { z.set(a) } }
