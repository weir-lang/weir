// corpus.md §5.K.17 R-answer-copy-noncopy ❌ R-Bound

// As A-answer-copy with `struct N: forget {}` as the body type. Unchecked, the second read finds `r` moved out (object-liveness monitor). As A-answer-copy, with a non-copy body type: R-Bound at the body; unchecked, the second read finds the value moved out.
//~ ERROR R-Bound @9
//~ UNCHECKED violation object-liveness
struct N: forget {}
effect P { once op a() -> Unit; }
handler Twice[f: Fatal, al: Alloc] for P { once a() cont k { let r = resume k(()); let s = r; let t = r; f.fatal("done") } }
fn main[f: Fatal, al: Alloc]() -> Unit { let x = with h = Twice[f, al] { h.a(); N {} }; () }
