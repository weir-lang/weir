// corpus.md §5.P A-bound-canonical-not-greedy ✅ `handler Twice[f: Fatal] for P { once a() cont k { let r = resume k(()); let s = r; f.fatal("done") } }` installed with an exclusive `Die[pr]` for `f`

// Two R-Migrate failures: at `resume` (event: the resume envelope's migration) and at `f.fatal` (event: `f`'s `any`). The inferred interface is "the resumed body does not migrate, `f: any`", which `Die` satisfies. Decision 120's search kept `shared` for `f` instead (the state fact of both) and rejected `Die`: the case the step order decided. Halt "abort". `Twice`'s clause holds `s: R` and the token `f` across `resume` and `f.fatal`: each R-Migrate failure blames its migration point, so the resume envelope is narrowed to no migration and `f` to `any`. The step-at-a-time search kept `shared` for `f` instead and rejected the exclusive `Die`.
//~ OUTCOME halt "abort"
effect P { once op a() -> Unit; }
handler Twice[f: Fatal, al: Alloc] for P { once a() cont k { let r = resume k(()); let s = r; f.fatal("done") } }
handler Die[p: Process] for Fatal { terminal fatal(m: Str) { p.abort() } }
fn main[pr: Process, al: Alloc]() -> Unit { with d = Die[pr] { let x = with h = Twice[d, al] { h.a(); 5 }; () } }
