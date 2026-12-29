// corpus.md §5.J R-pause-named-closure-waits-within-a-limit ❌ R-Residual: a function within `edges {A}` calls a closure by name that pauses through what it is given
//~ ERROR R-Residual @6
//~ UNCHECKED violation effect-row
effect Y { tail op read() -> Int; linear op rest() -> Unit; }
handler H for Y shared { tail read() { 1 } linear rest() cont k { resume k(()) } }
fn site[c: Y]() -> Int within edges {A} { let g = fn[y: Y] || -> Int { y.rest(); 1 }; g[c]() }
fn main() -> Int { with c = H { site[c]() } }
