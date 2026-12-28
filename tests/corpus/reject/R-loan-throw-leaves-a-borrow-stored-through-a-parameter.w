// corpus.md §5.D.1 R-loan-throw-leaves-a-borrow-stored-through-a-parameter ❌ R-Loan: `f` stores `&*o` in `*q`, writes `*o` and throws: the caller has `q` past the abort
//~ ERROR R-Loan @5
//~ UNCHECKED violation frozen-referent
handler Catch for Throw { raise throw(m: Str) { () } }
fn f[t: Throw](q: &mut &Int, o: &mut Int) -> Unit { *q = &*o; *o = 3; t.throw("x") }
fn main() -> Int { let z = 1; let r = &z; let n = 0; with c = Catch { f[c](&mut r, &mut n) }; *r }
