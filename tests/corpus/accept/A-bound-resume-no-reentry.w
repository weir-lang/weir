// corpus.md §5.P.2 A-bound-resume-no-reentry ✅ `handler H for P { once a() cont k { let l = L {}; resume k(()); eat(l); … } }` holds linear `l` across `resume`

// Checked once, the resumed body is unknown, so inference narrows the resume envelope to no A edge; the body `h.a(); event("body")` takes none past the `with`. Value `()`, trace `body, clause`.
//~ OUTCOME value ()
//~ TRACE body, clause
struct L: linear {}
fn eat(l: L) -> Unit { discard l }
effect P { once op a() -> Unit; }
handler H[al: Alloc] for P { once a() cont k { let l = L {}; resume k(()); eat(l); event("clause") } }
fn main[al: Alloc]() -> Unit { with h = H[al] { h.a(); event("body") } }
