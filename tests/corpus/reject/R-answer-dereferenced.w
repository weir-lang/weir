// corpus.md §5.K.17 R-answer-dereferenced ❌ W-Type, R-Escape, R-Linear: `&mut *r` of a `resume`'s answer `r`, whose type no clause fixes, dereferences what may be no borrow (decision 16732)
// The probe for the answer type typed the clause's value as an `&mut` of a reported mistake and fixed the answer at that, which matches every body, so the clause and the `with` were both accepted. Unchecked, `*` meets the body's 5.
//~ ERROR R-Escape @8
//~ ERROR R-Linear @8
//~ ERROR W-Type @8
//~ UNCHECKED ill-formed
effect P { once op a() -> Unit; }
handler Hold[al: Alloc] for P { once a() cont k { let r = resume k(()); &mut *r } }
fn main[al: Alloc]() -> Int { with h = Hold[al] { h.a(); 5 } }
