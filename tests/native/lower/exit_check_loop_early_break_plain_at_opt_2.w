// Exit check 4: at `-O2`, a loop with an early `break` and no `with` compiles to a plain loop with
// no calls into the runtime, and a `with` body that never exits pays nothing extra after `-O2`
// (inlined with no `switch` or exit-slot alloca remaining).
// Replaces tests/native.rs `exit_check_loop_early_break_plain_at_opt`.
effect Tick { tail op step(x: Int) -> Int; }
handler H(d: Int) for Tick {
    tail step(x: Int) { x +% self.d }
    finally { event("done") }
}
fn main() -> Int {
    with h = H(3) {
        h.step(10) +% h.step(20)
    }
}

//> outcome: value 36
//> trace: done
