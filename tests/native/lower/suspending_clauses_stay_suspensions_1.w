// A clause that must suspend is not run in place, so its op's performer stays a step function: one
// that holds its continuation in a queue, parks it on one path, resumes it outside its tail
// position, may cancel it or resumes it inside a `shield` on one path (the body runs inside it);
// and a tail-resumptive one where the interpreter's suspension does more than a call: beside a
// clause of its handler that drives outside its tail position over an `Alloc` (each clause run
// under that drive takes a frame chunk), in a prelude executor (which may cancel a `once`
// suspension) and in a task-making handler.
// Replaces tests/native.rs `suspending_clauses_stay_suspensions`.
effect Push { once op yield(x: Int) -> Unit; tail op total() -> Int; }
handler Sum(mut t: Int, mut q: Queue[Unit, once]) for Push { once yield(x: Int) cont k { if x == 3 { push(self.q, k); self.t } else { self.t = self.t +% x; resume k(()) } } tail total() { self.t } finally { let j = pop(self.q); resume j(()); drop_empty(self.q) } }
fn produce[p: Push](n: Int) -> Unit { for x in 0..n { p.yield(x) } }
fn main() -> Int { with s = Sum(0, queue()) { produce[s](6); s.total() } }

//> outcome: value 3
//> trace:
