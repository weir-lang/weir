// A clause that must suspend is not run in place, so its op's performer stays a step function: one
// that holds its continuation in a queue, parks it on one path, resumes it outside its tail
// position, may cancel it or resumes it inside a `shield` on one path (the body runs inside it);
// and a tail-resumptive one where the interpreter's suspension does more than a call: beside a
// clause of its handler that drives outside its tail position over an `Alloc` (each clause run
// under that drive takes a frame chunk), in a prelude executor (which may cancel a `once`
// suspension) and in a task-making handler.
// Replaces tests/native.rs `suspending_clauses_stay_suspensions`.
effect Push { linear op yield(x: Int) -> Unit; linear op flush() -> Unit; tail op total() -> Int; }
handler Sum[a: Alloc](mut t: Int) for Push { linear yield(x: Int) cont k { self.t = self.t +% x; resume k(()) } linear flush() cont k { let r = resume k(()); r } tail total() { self.t } }
fn produce[p: Push](n: Int) -> Unit { for x in 0..n { p.yield(x) } }
fn main[a: Alloc]() -> Int { with s = Sum[a](0) { s.flush(); produce[s](6); s.total() } }

//> outcome: value 15
//> trace:
