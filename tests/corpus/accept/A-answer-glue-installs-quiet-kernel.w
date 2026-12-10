// corpus.md §5.K.17 A-answer-glue-installs-quiet-kernel ✅ R-answer-glue-own-handler's neighbour inside Kernel W: capability-free glue that installs a user handler whose clause reaches no scheduling point, so a clause destroying `R` still finds the body type quiet
// Decision 3600 (T2): `D`'s glue installs `Tn`, whose `tail` clause neither suspends nor enters anything, so the glue reaches no scheduling point by itself (`Eff::sched` comes only from a suspension, a scheduling entry, a callee's, glue's or a drive) and `Done`'s quiet answer bound holds at the `with`. `weir kernel` exports capability-free glue that installs a handler since `KW.check` models scheduling points; both checkers accept. Halts "done".
//~ OUTCOME halt "done"
//~ TRACE fatal:done
effect T { tail op go() -> Unit; }
handler Tn for T { tail go() { () } }
struct D: destruct {} drop { with w = Tn { w.go() } }
effect Q { linear op a() -> Unit; }
handler Done[f: Fatal, al: Alloc] for Q { linear a() cont k { let r = resume k(()); destroy r; f.fatal("done") } }
fn main[f: Fatal, al: Alloc]() -> Int {
    let d = with h = Done[f, al] { h.a(); D {} };
    destroy d;
    0
}
