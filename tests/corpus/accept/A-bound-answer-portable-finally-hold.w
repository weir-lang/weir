// corpus.md §5.K.17 A-bound-answer-portable-finally-hold ✅ A clause's inner `with` has body type `R`, held while `G2`'s `finally` migrates

// the held value's non-portability is the answer bound's (core.md R-Bound clause 7's table), so `H` infers a portable answer, which `Int` satisfies. Before this decision's fix the pending value's fact was `Fixed` (R-Migrate in `H`). Outcome value 1. (decision 126 mutation pass; kills `portable_cause`'s non-`Var` arm (bug fix))
//~ OUTCOME value 1
effect E { tail op e() -> Unit; }
handler G2 for E { tail e() { () } finally { with io = WorkStealing { io.readable() } } }
effect Q { once op a() -> Unit; }
handler H[al: Alloc] for Q { once a() cont k { with g = G2 { resume k(()) } } }
fn main[al: Alloc]() -> Int { with h = H[al] { h.a(); 1 } }
