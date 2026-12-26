// A `shield` covers a suspending capability a call inside it supplies, and a closure's suspending
// capture where the call of the closure is inside it, in the callee too
// (`FnBuilder::cap_arg_shielded`, `LowerCtx::suspending_captures`, `capture_shields`): the cancel
// halts.
// Replaces tests/native.rs `shield_covers_capability_arguments_and_captures_differential`.
struct G: destruct {} drop { event("G") }
handler Can[al: Alloc] for Io {
    once readable() cont k { if coin() { event("cancel"); cancel k; 0 } else { resume k(()) } }
}

fn run(f: fn() -> Int) -> Int { f() }
fn main[al: Alloc]() -> Int { with c = Can[al] { shield { run(|| -> Int { c.readable(); 2 }) } } }

//> outcome: value 2
//> trace:
