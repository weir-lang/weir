// corpus.md §5.K.17 A-answer-portable ✅ `let r = resume k(()); hop(); r`, where `fn hop() -> Unit { with w = WorkStealing { w.readable() } }` may migrate the task

// only a portable answer bound removes the R-Migrate, and `Int` satisfies it. Value 5. (kills `answer_check`'s `!portable` and `Index::portable_in`'s `Ty::Answer` arm)
//~ OUTCOME value 5
effect P { once op a() -> Unit; }
fn hop() -> Unit { with w = WorkStealing { w.readable() } }
handler Hold[al: Alloc] for P { once a() cont k { let r = resume k(()); hop(); r } }
fn main[al: Alloc]() -> Int { with h = Hold[al] { h.a(); 5 } }
