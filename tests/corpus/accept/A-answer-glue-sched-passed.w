// corpus.md §5.K.168 A-answer-glue-sched-passed ✅ R-sched-point-answer-glue-loan's neighbour: a clause that passes the `with`'s value along instead of destroying it assumes nothing of `R`'s glue, so a body type whose glue suspends and moves the task is admitted, and destroyed where it is seen
// Decision 2421: only a clause that destroys `R` makes the answer bound quiet; `Pass`'s returns `resume`'s value, so the `with` has type `D` and `main` destroys it, a scheduling and migration point it sees. Value 0 by default, or a halt where `WorkStealing` cancels the suspended glue.
//~ OUTCOMES value 0 | halt "the executor cancelled the task"
struct D: destruct {} drop { with io = WorkStealing { io.readable() } }
effect P { linear op a() -> Unit; }
handler Pass for P { linear a() cont k { event("pass"); resume k(()) } }
fn main() -> Int {
    let d = with h = Pass { h.a(); D {} };
    destroy d;
    0
}
