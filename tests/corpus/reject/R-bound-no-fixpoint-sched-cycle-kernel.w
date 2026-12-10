// corpus.md §5.K.68 R-bound-no-fixpoint-sched-cycle-kernel ❌ R-Bound, R-Conform: two handlers that install each other, one `shared`, one whose `terminal` clause hands the other to a callee: a scheduling-point cause set alternates between rounds, so inference reaches no fixpoint
// Decision 3600 (T3; fragment seed 22635 reduced): `H1`'s clause installs `H0`, whose clause installs `H1`, and passes `w` to `g0`, whose bound on `c0` is inferred; a `why.sched` cause set alternates between rounds ({`Cap(0, Quiet)`, `Fixed`}, then {`Cap(0, Quiet)`}, decision 3601), so weir reports "no fixpoint" at both handlers. `KW.check` agrees since its `Bound.violations` reads `quiet`; before, `CapSig.wider (.attr .quiet)` was false for every signature and its rounds converged. `g0[w]()` may diverge through the cycle, which the `terminal` clause may not (R-Conform).
//~ ERROR R-Bound @9
//~ ERROR R-Bound @12
//~ ERROR R-Conform @13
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
