// corpus.md §5.K.207 R-bound-answer-glue-body-never-suspends ❌ R-Bound: a clause destroys what `resume` answers, so the body's type may have no glue that performs, also where the body performs nothing on the handler
// The body makes a `D` alone, whose glue pauses under a handler of its own: no clause resumes it, and its type is judged all the same.
//~ ERROR R-Bound @10
//~ UNCHECKED outcome
effect Ps { once op pause() -> Unit; }
handler Now for Ps { once pause() cont k { resume k(()) } }
struct D: destruct {} drop { with w = Now { w.pause() } }
effect Q { linear op a() -> Unit; }
handler Done[f: Fatal, al: Alloc] for Q { linear a() cont k { let r = resume k(()); destroy r; f.fatal("done") } }
fn main[f: Fatal, al: Alloc]() -> Int { let d = with w = Done[f, al] { D {} }; destroy d; 0 }
