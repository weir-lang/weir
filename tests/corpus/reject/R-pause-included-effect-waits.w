// corpus.md §5.J R-pause-included-effect-waits ❌ R-Residual: a capability of an effect that includes another is given for the included one, which the callee pauses through
//~ ERROR R-Residual @8
//~ UNCHECKED violation effect-row
effect Y { tail op read() -> Int; linear op rest() -> Unit; }
effect Z : Y { tail op more() -> Int; }
handler H for Z { tail read() { 1 } linear rest() cont k { resume k(()) } tail more() { 2 } }
fn g[y: Y]() -> Int { y.rest(); 1 }
fn f[z: Z]() -> Int within edges {A} { g[z]() }
fn main() -> Int { with z = H { f[z]() } }
