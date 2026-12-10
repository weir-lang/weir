// corpus.md §5.K.17 A-answer-destroy-quiet ✅ `once a() cont k { let r = resume k(()); destroy r; f.fatal("done") }`

// destroying `r: R` needs the answer bound `destruct` (not `forget`) and *quiet* (destroying it performs nothing, R-DropRow), which `struct D: destruct {} drop { event("drop") }` satisfies: its glue needs destruction and performs no effect. Halt "done", trace `drop, fatal:done`. (kills the `AnswerDestruct` guard mutants) `destroy r` of the `with`'s value in a clause infers an answer bound of `destruct` (not `forget`) and quiet: `D`, whose glue needs destruction but performs nothing, satisfies it.
//~ OUTCOME halt "done"
//~ TRACE drop, fatal:done
struct D: destruct {} drop { event("drop") }
effect P { once op a() -> Unit; }
handler Done[f: Fatal, al: Alloc] for P { once a() cont k { let r = resume k(()); destroy r; f.fatal("done") } }
fn main[f: Fatal, al: Alloc]() -> Unit { let d = with h = Done[f, al] { h.a(); D {} }; destroy d }
