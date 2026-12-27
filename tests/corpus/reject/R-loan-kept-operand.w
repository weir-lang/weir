// corpus.md §5.D.1 R-loan-kept-operand ❌ R-Loan: `ro(&mut a)`, whose result keeps the operand's loan, takes it as `&a` would, ending the `&mut a` held beside it: in a literal, in a store, in a `let` (clause 16; decision 16735)
// `ro` writes nothing, so its operand's activation ended no loan, and the value held both. Unchecked, frozen-referent reports the read.
//~ ERROR R-Loan @10
//~ ERROR R-Loan @11
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct S: forget { w: &mut Int, p: &Int }
fn ro(x: &mut Int) -> &Int { &*x }
fn us(s: S) -> Int { *s.w = 5; *s.p }
fn a(z: &Int) -> Int { let a = 1; us(S { w: &mut a, p: ro(&mut a) }) }
fn b(z: &Int) -> Int { let a = 1; let s = S { w: &mut a, p: z }; s.p = ro(&mut a); us(s) }
fn c(z: &Int) -> Int { let a = 1; let w = &mut a; let p = ro(&mut a); *w = 5; *p }
fn main() -> Int { let z = 0; a(&z) +% b(&z) +% c(&z) }
