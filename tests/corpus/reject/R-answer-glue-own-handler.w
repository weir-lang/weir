// corpus.md §5.K.17 R-answer-glue-own-handler ❌ R-Bound: as A-answer-destroy-quiet, with a body type whose capability-free glue suspends on a user handler it installs: a scheduling point by itself, which quiet no longer admits
// Decision 2421: `D`'s glue performs no effect but suspends on `Now`, so `Done`'s quiet answer bound, which `destroy r` infers, now fails at the `with` (R-Clause clause 9). No child is pending here, so nothing meets the scheduling point (unchecked: halt "done"); R-sched-point-answer-glue-loan is the shape with one. Inside Kernel W since decision 3600 (T2): `KW.check`'s `answerLoud` reads the glue's own scheduling point from its summary, as weir's `answer_lacks` does.
//~ ERROR R-Bound @10
effect P { once op pause() -> Unit; }
handler Now for P { once pause() cont k { resume k(()) } }
struct D: destruct {} drop { with w = Now { w.pause() } }
effect Q { linear op a() -> Unit; }
handler Done[f: Fatal, al: Alloc] for Q { linear a() cont k { let r = resume k(()); destroy r; f.fatal("done") } }
fn main[f: Fatal, al: Alloc]() -> Int {
    let d = with h = Done[f, al] { h.a(); D {} };
    destroy d;
    0
}
