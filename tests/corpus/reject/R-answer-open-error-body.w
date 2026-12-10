// corpus.md §5.K.24 R-answer-open-error-body ❌ W-Name
// As A-answer-copy with the body `rc[al](nope)`: its type `Rc[heap] {error}` mentions a reported mistake, so the `with` checks no answer bound against it and only W-Name is reported, not an R-Bound for a non-copy body. (kills `src/check/handlers.rs:874:38: replace || with && in Checker<'p>::answer_check`)
//~ ERROR W-Name @6
effect P { once op a() -> Unit; }
handler Twice[f: Fatal, al: Alloc] for P { once a() cont k { let r = resume k(()); let s = r; let t = r; f.fatal("done") } }
fn main[f: Fatal, al: Alloc, fr: Free]() -> Unit { let x = with h = Twice[f, al] { h.a(); rc[al](nope) }; destroy x; () }
