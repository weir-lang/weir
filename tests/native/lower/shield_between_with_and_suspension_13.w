// A `shield` lies between a capability's `with` and a suspension through it however the code that
// suspends reached the capability (core.md `shield` clause 3): a closure's own capability parameter
// bound by a call inside the shield (generated seed 5466), a closure's capture where the call, not
// the literal, is inside it (also in a callee, two calls down), a handler's Δ_inst capability in a
// clause or `finally` of a `with` inside it, an outer capability in a `with` body, a `dyn` box's
// capability parameter; so the handler's cancel halts, and a prelude executor offers none.
// Replaces tests/native.rs `shield_between_with_and_suspension_differential`.
fn run[q: Io](f: fn[i: Io]() -> Int) -> Int { f[q]() }
fn main() -> Int { with io = LocalExecutor { let v = shield { run[io](fn[i: Io] || -> Int { i.readable(); 2 }) }; if coin() { v } else { 7 } } }

//> outcome: value 7
//> trace:
