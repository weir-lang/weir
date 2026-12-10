// corpus.md §5.K.17 A-answer-copy ✅ `let r = resume k(()); let s = r; let t = r;` reads the `with`'s value twice, so the answer bound is copy; the body type `Int` satisfies it

// Halt "done". (kills `answer_check`'s `!is_copy` and `Index::is_copy`'s `Ty::Answer` arm)
//~ OUTCOME halt "done"
//~ TRACE fatal:done
effect P { once op a() -> Unit; }
handler Twice[f: Fatal, al: Alloc] for P { once a() cont k { let r = resume k(()); let s = r; let t = r; f.fatal("done") } }
fn main[f: Fatal, al: Alloc]() -> Unit { let x = with h = Twice[f, al] { h.a(); 5 }; () }
