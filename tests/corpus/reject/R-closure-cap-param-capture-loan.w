// corpus.md §5.K.147 R-closure-cap-param-capture-loan ❌ R-Loan: a closure with a capability parameter depends on the borrow it captures: writing the borrowed place before the call ends the loan the closure holds
// The body's own capability `c` is skipped as a capture, and only it: `r` is still a dependency of `f` (decision 1131). No monitor: the unchecked run reads `*r` after the write and ends with value 4. (kills `src/check/expr.rs` `replace == with != in Checker::check_expr_kind` at the closure's capture filter, which skips every name but `c`)
//~ ERROR R-Loan @11
effect E { tail op get() -> Int; }
handler H for E { tail get() { 1 } }
fn main() -> Int {
    let b = 1;
    let r = &b;
    let f = fn[c: E] |x: Int| -> Int { *r +% c.get() +% x };
    b = 2;
    with h = H { f[h](1) }
}
