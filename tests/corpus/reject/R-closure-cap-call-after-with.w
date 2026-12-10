// corpus.md §5.K.14 R-closure-cap-call-after-with ❌ R-Escape

// A closure that performs `c`'s op depends on `c`'s instance: calling it after the `with` is R-Escape at the call too. (kills `src/check/expr.rs:294:25: delete match arm Some(Binding::Cap(c)) in Checker<'p>::check_expr_kind`)
//~ ERROR R-Escape @10
//~ ERROR R-Escape @11
//~ UNCHECKED violation ambient
effect Log { tail op log(m: Str) -> Unit; }
handler L for Log { tail log(m: Str) { event(m) } }
fn main() -> Unit {
    let f = with c = L { |m: Str| -> Unit { c.log(m) } };
    f("late")
}
//| effect Log { tail op log(m: Str) -> Unit; }
//| handler L for Log { tail log(m: Str) { event(m) } }
//| fn main() -> Unit {
//|     let f = with c = L { |m: Str| -> Unit { c.log(m) } };
//|     f("late")
//| }
