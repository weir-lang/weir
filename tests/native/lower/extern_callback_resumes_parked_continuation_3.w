// A callback an extern calls that the lowering takes for one that may suspend is handed as a
// plain entry that steps it (`foreign_entry`), not as the step function, which the extern's
// indirect call ran on the environment as the frame (SIGSEGV at native generated seed 444):
// `A-extern-callback-steps-foreign-entry`'s callback, a step function by a `with` beside a
// closure calling a recursion still being lowered.
// Replaces tests/native.rs `extern_callback_resumes_parked_continuation_differential`.
extern "C" fn call_c(n: Int, cb: fn(Int) -> Int) -> Int { cb(n) }
extern "C-unwind" fn call_cu(n: Int, cb: fn(Int) -> Int) -> Int { cb(n) }
effect Kick { tail op kick() -> Unit; }
effect Go { tail op go() -> Unit; }
effect Ab { raise op ab() -> !; }
handler CatchAb for Ab { raise ab() { event("caught") } }
effect Sk3 { linear op park() -> Unit; tail op kick() -> Unit; }
handler Poker[s: Sk3] for Kick { tail kick() { s.kick() } }
handler Driver[s: Sk3] for Go { tail go() { with p = Poker[s] { let r = call_c(0, |a: Int| -> Int { p.kick(); a }); () } } }
handler Sched(mut q: Queue[Unit, linear]) for Sk3 {
    linear park() cont k { push(self.q, k) }
    tail kick() { let k = pop(self.q); resume k(()) }
    finally[s] { with t = CatchAb { with p = Poker[s] { let r = call_cu(0, |a: Int| -> Int { p.kick(); t.ab(); a }); () } }; drop_empty(self.q) }
}

fn main() -> Int {
    with s6 = Sched(queue()) { s6.park(); event("resumed") };
    2
}

//> outcome: value 2
//> trace: resumed, caught
