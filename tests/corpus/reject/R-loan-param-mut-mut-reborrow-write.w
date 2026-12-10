// corpus.md §5.S.2 R-loan-param-mut-mut-reborrow-write ❌ R-Loan: `fn f(x: &mut &mut Int)` reborrows `v = &*x`, writes `**x` and reads `**v` (hole 6724)
// No handle: the `&mut` the write goes through is the caller's, held in `*x`, and no loan of this body stands for it, so clause 15's second part matched no exclusive loan. An `&mut` from outside stands for the referent node it points to, here `**x`, which `v`'s loan's storage `*x` holds: the write ends `v`'s loan, and `**v` is R-Loan. Unchecked, frozen-referent reports the read.
//~ ERROR R-Loan @5
//~ UNCHECKED violation frozen-referent
fn f(x: &mut &mut Int) -> Int { let v = &*x; **x = 5; **v }
fn main() -> Int { let n = 0; let m = &mut n; f(&mut m) }
