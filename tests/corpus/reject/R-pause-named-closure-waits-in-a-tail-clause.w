// corpus.md §5.J R-pause-named-closure-waits-in-a-tail-clause ❌ R-Conform: a `tail` clause calls a closure by name that pauses through what it is given
//~ ERROR R-Conform @7
//~ UNCHECKED outcome
effect Y { tail op read() -> Int; linear op rest() -> Unit; }
handler H for Y shared { tail read() { 1 } linear rest() cont k { resume k(()) } }
effect G { tail op go() -> Int; }
handler K[c: Y] for G shared { tail go() { let g = fn[y: Y] || -> Int { y.rest(); 1 }; g[c]() } }
fn main() -> Int { with c = H { with q = K[c] { q.go() } } }
