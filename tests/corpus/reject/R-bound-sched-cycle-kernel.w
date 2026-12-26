// corpus.md §5.K.68 R-bound-sched-cycle-kernel ❌ R-Conform: two handlers that install each other, one `shared`, one whose `terminal` clause hands the other to a callee, which may then diverge: the rounds reach a fixpoint, and the clause is what is wrong
// Decision 3600 (T3; fragment seed 22635 reduced), 16532: `H0` is `shared` and its token is not, so narrowing it by any component missed `shared`, whatever the component: in the round where `H0` was not yet known to reach a scheduling point, `g0[w]()` counted as reaching one with no cause (`Fixed`), and the two handlers passed that cause to each other in alternate rounds for good, reported as "no fixpoint". `g0[w]()` may diverge through the cycle, which the `terminal` clause may not (R-Conform).
//~ ERROR R-Conform @11
effect E0 { tail op o00() -> Unit; }
effect E1 { terminal op o10() -> Unit; }
fn g0[c0: E0]() -> Unit { c0.o00() }
handler H0[d0: Fatal] for E0 shared {
    tail o00() { with w = H1[d0] { () } }
}
handler H1[df: Fatal] for E1 {
    terminal o10() { with w = H0[df] { g0[w]() }; df.fatal("t") }
}
fn main() -> Int { 0 }
