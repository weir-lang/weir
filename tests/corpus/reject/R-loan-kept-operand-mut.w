// corpus.md §5.D.1 R-loan-kept-operand-mut ❌ R-Loan: R-loan-kept-operand where the result is an `&mut`: `id(&mut a)` ends the `&a` taken before it, as `&mut a` would (decision 16735; the open half of decision 13856)
//~ ERROR R-Loan @7
//~ UNCHECKED violation frozen-referent
struct S: forget { p: &Int, w: &mut Int }
fn id(x: &mut Int) -> &mut Int { x }
fn us(s: S) -> Int { *s.w = 5; *s.p }
fn main() -> Int { let a = 1; us(S { p: &a, w: id(&mut a) }) }
