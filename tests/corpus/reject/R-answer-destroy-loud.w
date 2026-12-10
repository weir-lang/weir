// corpus.md §5.K.17 R-answer-destroy-loud ❌ R-Bound

// As A-answer-destroy-quiet with `struct G: destruct {} drop[p: Panic] { p.panic("glue") }` as the body type: destroying it performs `Panic`, outside the quiet answer bound (R-Bound at the body). Unchecked, the clause runs `G`'s glue with no `Panic` in scope (ambient monitor). As A-answer-destroy-quiet, with a body type whose glue panics: destroying it performs effects, outside `Done`'s answer bound; unchecked, the clause runs the glue with no `Panic` in scope.
//~ ERROR R-Bound @9
//~ UNCHECKED violation ambient
struct G: destruct {} drop[p: Panic] { p.panic("glue") }
effect P { once op a() -> Unit; }
handler Done[f: Fatal, al: Alloc] for P { once a() cont k { let r = resume k(()); destroy r; f.fatal("done") } }
fn main[f: Fatal, p: Panic, al: Alloc]() -> Unit { let g = with h = Done[f, al] { h.a(); G {} }; destroy[p] g }
