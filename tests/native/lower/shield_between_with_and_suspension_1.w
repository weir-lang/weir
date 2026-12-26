// A `shield` lies between a capability's `with` and a suspension through it however the code that
// suspends reached the capability (core.md `shield` clause 3): a closure's own capability parameter
// bound by a call inside the shield (generated seed 5466), a closure's capture where the call, not
// the literal, is inside it (also in a callee, two calls down), a handler's Δ_inst capability in a
// clause or `finally` of a `with` inside it, an outer capability in a `with` body, a `dyn` box's
// capability parameter; so the handler's cancel halts, and a prelude executor offers none.
// Replaces tests/native.rs `shield_between_with_and_suspension_differential`.
struct G: destruct {} drop { event("G") }
handler Can[al: Alloc] for Io {
    once readable() cont k { if coin() { event("cancel"); cancel k; 0 } else { resume k(()) } }
}

fn run[q: Io](f: fn[i: Io]() -> Int) -> Int { f[q]() }
fn main[al: Alloc]() -> Int {
    with c = Can[al] {
        let g = G {};
        let v = shield { run[c](fn[i: Io] || -> Int { let h = G {}; i.readable() on_abort { destroy h }; destroy h; 2 }) };
        destroy g;
        v
    }
}

//> outcome: value 2
//> trace: G, G
