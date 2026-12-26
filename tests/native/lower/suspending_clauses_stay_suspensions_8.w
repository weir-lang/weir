// A clause that must suspend is not run in place, so its op's performer stays a step function: one
// that holds its continuation in a queue, parks it on one path, resumes it outside its tail
// position, may cancel it or resumes it inside a `shield` on one path (the body runs inside it);
// and a tail-resumptive one where the interpreter's suspension does more than a call: beside a
// clause of its handler that drives outside its tail position over an `Alloc` (each clause run
// under that drive takes a frame chunk), in a prelude executor (which may cancel a `once`
// suspension) and in a task-making handler.
// Replaces tests/native.rs `suspending_clauses_stay_suspensions`.
effect Push { tail op spawn(f: held fn() -> Unit) -> Unit; once op yield(x: Int) -> Unit; }
handler Sum(s: Slots[Unit, once]) for Push shared strict cross { tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) } once yield(x: Int) cont k { event("y"); resume k(()) } finally { loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }; slot_drop(self.s) } }
fn produce[p: Push](n: Int) -> Unit { for x in 0..n { p.yield(x) } }
fn main[al: Alloc]() -> Int { with s = Sum(slots[al]()) { s.spawn(|| -> Unit { produce[s](2) }); produce[s](1) }; 0 }

//> outcome: value 0
//> trace: y, y, y
