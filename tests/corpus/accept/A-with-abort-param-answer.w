// corpus.md §5.A A-with-abort-param-answer ✅ R-Clause
// A `with` whose body never returns takes its type from the clause's `abort(x)`, where `x` is the clause's own parameter: the native slice infers the answer type from the clause's parameters, not from what is in scope at the `with` (decision 236).
//~ OUTCOME value 5
//~ TRACE
effect Fx { fallible op fx(x: Int) -> Int; }
handler Stop for Fx { fallible fx(x: Int) { if x > 3 { abort(x) } else { x +% 1 } } }
fn main() -> Int {
    let x = true;
    let i = 0;
    let r = with c = Stop { loop { i = c.fx(i); } };
    if x { r +% 1 } else { 0 }
}
