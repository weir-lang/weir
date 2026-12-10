// corpus.md §5.J A-extern-callback-steps-foreign-entry ✅ a callback an extern calls, whose `with` the lowering takes to pass a suspension of its body on, steps on its own stack and returns there (R-FFI-Unwind clause 1; decision 7324)
// `f` calls `down`, still being lowered when the callback is, so it may suspend for the lowering, and the `with` beside it passes a suspension of its body on: the callback is a step function. The extern is handed its foreign entry, which steps it to its end; handed the step function, its indirect call would run on the environment as the frame. Nothing suspends past `call_c`.
//~ OUTCOME value 2
extern "C" fn call_c(n: Int, cb: fn(Int) -> Int) -> Int { cb(n) }
effect Sk { linear op park() -> Unit; }
handler Sched(mut q: Queue[Unit, linear]) for Sk {
    linear park() cont k { push(self.q, k) }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
fn down(n: Int) -> Int {
    if n <= 0 { 0 } else {
        call_c(n, |a: Int| -> Int {
            let f = |b: Int| -> Int { down(b -% 1) +% 1 };
            with s = Sched(queue()) { s.park(); event("resumed") };
            f(a)
        })
    }
}
fn main() -> Int { down(2) }
