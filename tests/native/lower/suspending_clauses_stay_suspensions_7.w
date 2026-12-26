// A clause that must suspend is not run in place, so its op's performer stays a step function: one
// that holds its continuation in a queue, parks it on one path, resumes it outside its tail
// position, may cancel it or resumes it inside a `shield` on one path (the body runs inside it);
// and a tail-resumptive one where the interpreter's suspension does more than a call: beside a
// clause of its handler that drives outside its tail position over an `Alloc` (each clause run
// under that drive takes a frame chunk), in a prelude executor (which may cancel a `once`
// suspension) and in a task-making handler.
// Replaces tests/native.rs `suspending_clauses_stay_suspensions`.
fn wait[p: Io](n: Int) -> Unit { for x in 0..n { p.readable() } }
fn main() -> Int { with s = LocalExecutor { wait[s](3) }; 1 }

//> outcome: value 1
//> trace:
