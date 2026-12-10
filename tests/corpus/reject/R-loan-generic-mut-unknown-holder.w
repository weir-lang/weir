// corpus.md §5.S.2 R-loan-generic-mut-unknown-holder ❌ W-Name, W-Type, R-Loan: a parameter of an unknown type naming `T` may hold code that sees `T` (`holds_code`), so the `&mut` handed at `T` still ends `t`'s loan beside the W-Name (decision 6585)
// `Unknown` names no struct or enum: W-Name at its parameter. The rest of the check goes on, and an unknown type may hold anything, a callback taking `T` included (`Index::holds_code`, as `may_write_through`), so `apply<&mut Int>(&mut o, …)` writes everything through `&mut o` (decision 6584) and `*t` is R-Loan. Reading an unknown type as holding no code would drop that R-Loan, as mutant `replace match guard self.declares(n) with true in Index<'p>::holds_code_in` did (decision 6585).
//~ ERROR W-Name @7
//~ ERROR R-Loan @11
//~ ERROR W-Type @11
//~ ERROR R-Loan @12
fn apply<T>(x: T, h: &Unknown<T>) -> Int { destroy x; 0 }
fn main() -> Int {
    let o = 5;
    let t = &o;
    let n = apply<&mut Int>(&mut o, &o);
    let m = *t;
    n +% m
}
