// corpus.md §5.K.208 A-loan-of-a-field-moved-into-a-call-that-throws ✅ R-Loan: a call takes a copy out of `*x20`, a closure that reads it and a struct that holds a loan of it, and throws to the `with` around it: all of them read (value 0)
// Found by breaking the self-hosted check: with a mutant of `all` (prints.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME value 0
struct P: forget copy { a: Int, b: Int }
struct N: forget { i: Int, p: P }
struct R: forget copy { r: &Int, n: Int }
handler Catch for Throw { raise throw(m: Str) { 0} }
fn f1[t: Throw](x8: P, x9: fn(Int) -> Int, x10: R) -> Int { if if x10.n < x8.a { false } else { true } { if coin() { t.throw("m") } else {};} else {}; 0}
fn f2(x20: &mut N) -> Int { let x21 = with c22 = Catch { let x23 = f1[c22]((*x20).p, |x24: Int| -> Int { let x26 = (*x20).p.b; 0}, R {r: &(*x20).p.b,n: (*x20).i}); 0}; if coin() { loop {};} else {}; 0}
fn main() -> Int { 0}
