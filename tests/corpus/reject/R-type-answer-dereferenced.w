// corpus.md §5.K.207 R-type-answer-dereferenced ❌ W-Type: what a `resume` answers is of the `with`'s type, which no clause here fixes, and it is no borrow
// Found by the fuzzer, beside the self-hosted check, which judged a handler whose answer a fault hides as if its type were not known, so that the fault went unsaid.
//~ ERROR W-Type @6
//~ UNCHECKED ill-formed
effect P { once op a() -> Unit; }
handler Hold[al: Alloc] for P { once a() cont k { let r = resume k(()); let x = *r; r } }
fn main[al: Alloc]() -> Int { with h = Hold[al] { h.a(); 5 } }
