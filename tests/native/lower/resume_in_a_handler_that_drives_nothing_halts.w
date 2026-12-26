// A `resume` in the `finally` of a handler with no suspending clause and no `Slots` field lowers to
// a halt (core.md §1.3, decision 3712), as one in a handler whose clauses all run in place: its
// queue holds no continuation, so the `pop` before it halts, natively as in the interpreter, and
// the `resume` has no drive to lower to (`FnBuilder::undriven_drive`).
// Replaces tests/native.rs `resume_in_a_handler_that_drives_nothing_halts`.
effect T { tail op t() -> Unit; }
handler H(mut q: Queue[Unit, once]) for T {
    tail t() { () }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
fn main() -> Int { with h = H(queue()) { h.t() }; 0 }

//> outcome: halt "pop from an empty queue"
//> trace:
