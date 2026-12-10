// corpus.md §5.S.7 R-mut-copy-holder-operand-reserved ❌ R-Loan: a `copy` struct holding an `&mut` is handed to `g` beside a shared reborrow taken through it: one report, the call's handing check, as the holder's copy is reserved until the call activates it (clause 16) (decision 7950)
// Kills `holder_copy`'s `if !reserved` turned `if reserved` (r7820 K6Gate mutant 50), under which the operand's copy ends `s` before the call and `s` is reported too, at line 11.
//~ ERROR R-Loan @10
struct C: forget copy { m: &mut Int }
fn g(c: C, s: &Int) -> Int { *s }
fn main() -> Int {
    let n = 1;
    let h = C { m: &mut n };
    let s = &*h.m;
    g(h,
      s)
}
