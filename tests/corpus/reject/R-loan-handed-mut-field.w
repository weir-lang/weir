// corpus.md §5.S.2 R-loan-handed-mut-field ❌ R-Loan: a value holding `&mut n` handed on by value ends a shared loan of `n` live across the call (hole 6580)
// `put(s)` is handed `s`, whose field `r` holds `&mut n`: the callee may write through it (R-Store clause 9), as a closure capturing `&mut n` would, so the call ends `w`'s loan `&n` (R-Loan clause 15) and `*w` is R-Loan. Only an `&mut` operand is footed (R-Footprint); a value holding one is not.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct S: forget { r: &mut Int }
fn put(s: S) -> Unit { *s.r = 9 }
fn main() -> Int {
    let n = 0;
    let s = S { r: &mut n };
    let w = &n;
    put(s);
    *w
}
