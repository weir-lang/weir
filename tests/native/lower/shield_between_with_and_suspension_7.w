// A `shield` lies between a capability's `with` and a suspension through it however the code that
// suspends reached the capability (core.md `shield` clause 3): a closure's own capability parameter
// bound by a call inside the shield (generated seed 5466), a closure's capture where the call, not
// the literal, is inside it (also in a callee, two calls down), a handler's Δ_inst capability in a
// clause or `finally` of a `with` inside it, an outer capability in a `with` body, a `dyn` box's
// capability parameter; so the handler's cancel halts, and a prelude executor offers none.
// Replaces tests/native.rs `shield_between_with_and_suspension_differential`.
struct S: forget { r: &Int }
effect Hold { once op hold(x: &Int) -> Int; }
effect L { linear op l() -> Int; }
effect T { tail op t() -> Int; }
handler H for Hold { once hold(x: &Int) cont k { let v = *x; resume k(v +% 1) } }
handler HL for L { linear l() cont k { resume k(5) } }
handler HT for T { tail t() { 9 } }
handler Can[al: Alloc] for Io {
    once readable() cont k { if coin() { event("cancel"); cancel k; 0 } else { resume k(()) } }
}
fn apply(f: fn() -> Int) -> Int { f() }

effect Ask { once op op() -> Int; }
handler P[al: Alloc, io: Io] for Ask shared { once op() cont k { io.readable() on_abort { cancel k }; resume k(3) } }
fn main[al: Alloc]() -> Int { with c = Can[al] { shield { with p = P[al, c] { p.op() } } } }

//> outcome: value 3
//> trace:
