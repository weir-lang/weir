// corpus.md §5.K.147 A-closure-param-shadows-borrow ✅ R-Loan: a closure parameter shadowing a borrowing outer local is no capture: writing the borrowed place before the call is fine
// `f`'s `x` is its parameter, not the outer `x = &b`, so `f` holds no loan of `b` (decision 1131; value 3). (kills `src/check/expr.rs` `replace || with && in Checker::check_expr_kind` at the closure's capture filter, which takes a parameter's name as the outer local's)
//~ OUTCOME value 3
fn main() -> Int {
    let b = 1;
    let x = &b;
    let f = |x: Int| -> Int { x +% 1 };
    b = 2;
    f(b)
}
