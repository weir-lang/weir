// corpus.md §5.K.48 R-rt-callback-cap-row-inferred ❌ R-Bound: a closure passed to a `realtime` function panics through its function's capability parameter, whose row inference narrows to the alias; the caller supplies the root's panic handler, which allocates
// (kills `src/check/calls.rs:2074:21: delete match arm Some(Binding::Cap(ci)) in Checker<'p>::callback_residual`, `src/check/calls.rs:2062:33: delete ! in Checker<'p>::callback_residual`) the clause row of `relay`'s capability parameter is blamed on its bound, which inference narrows to `realtime`: the root's allocating panic handler then fails it at the call (R-Bound), not inside `relay`.
//~ ERROR R-Bound @8
fn render(acc: &mut Int, f: fn(Int) -> Int) -> Unit within realtime { *acc = f(*acc) }
fn relay[p: Panic](acc: &mut Int) -> Unit {
    render(acc, |x: Int| -> Int { if x < 0 { p.panic("negative") } else { x +% 1 } })
}
fn main[p: Panic]() -> Int { let a: Int = 1; relay[p](&mut a); a }
