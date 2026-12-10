// corpus.md §5.S.7 R-mut-copy-operand-untyped-generic-call ❌ R-Loan, W-TypeArity: a generic call missing its type argument still activates its `&mut` operand by the callee's footprint, so the shared reborrow `s` it ends is reported beside the arity error (decision 7958)
// Kills `check_args_footed`'s shared-parameter test `&&` turned `||` (r7820 K6Gate mutant 6), under which the unsubstituted parameter `T` replaces the operand's type `&mut Int` and the R-Loan at line 11 is lost.
//~ ERROR W-TypeArity @10
//~ ERROR R-Loan @11
fn app<T>(x: T, f: fn(T) -> Int) -> Int { f(x) }
fn main() -> Int {
    let n = 1;
    let r = &mut n;
    let s = &*r;
    let k = app(r, |x: &mut Int| -> Int { *x = 2; 0 });
    *s +% k
}
