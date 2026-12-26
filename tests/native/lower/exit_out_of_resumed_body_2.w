// An exit out of a body a clause or `finally` resumed (W-Exit clause 6, decision 367): to the
// clause an unwind aimed at the `with` (code after `resume` skipped, guards run), the exit again
// past it; `break`, `continue` and `return`, and a body `finally` resumed.
// Replaces tests/native.rs `exit_out_of_resumed_body_differential`.
effect E { once op park() -> Unit; }
handler H(mut q: Queue[Unit, once]) for E {
    once park() cont k { push(self.q, k); 0 }
    finally { let j = pop(self.q); resume j(()) on_abort { event("fin guard"); drop_empty(self.q) }; event("fin rest"); drop_empty(self.q) }
}
fn f() -> Int { let x = with h = H(queue()) { h.park(); event("body"); return 5 }; event("after"); x +% 1 }
fn main() -> Int { f() }

//> outcome: value 5
//> trace: body, fin guard
