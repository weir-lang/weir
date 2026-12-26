// A `with` whose body is `!` still has a value when a suspending clause answers it: one that
// cancels (tail or not, generated seed 1870), or stores its continuation.
// Replaces tests/native.rs `diverging_body_answered_by_suspending_clause_differential`.
effect Park { once op park() -> Unit; }
effect Fx { fallible op fx(x: Int) -> Int; }
handler H for Park { once park() cont k { if coin() { cancel k } else { resume k(()) } } }
handler F for Fx { fallible fx(x: Int) { if x > 2 { abort(0) } else { x } } }
fn main[t: Throw]() -> Int {
    with p = H { p.park(); if true { t.throw("e") } else { () } };
    let x = with c = F { c.fx(3) on_abort { event("g") }; 3 };
    x +% 8
}

//> outcome: unwind "e"
//> trace:
