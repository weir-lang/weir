// A `shield` covers a suspending capability a call inside it supplies, and a closure's suspending
// capture where the call of the closure is inside it, in the callee too
// (`FnBuilder::cap_arg_shielded`, `LowerCtx::suspending_captures`, `capture_shields`): the cancel
// halts.
// Replaces tests/native.rs `shield_covers_capability_arguments_and_captures_differential`.
fn run(f: fn() -> Int) -> Int { shield { f() } }
fn main() -> Int { with io = LocalExecutor { let v = run(|| -> Int { io.readable(); 2 }); if coin() { v } else { 7 } } }

//> outcome: value 7
//> trace:
