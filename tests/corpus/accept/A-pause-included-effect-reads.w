// corpus.md §5.J A-pause-included-effect-reads ✅ a capability of an effect that includes another is given for the included one, which the callee only reads
//~ OUTCOME value 1
effect Y { tail op read() -> Int; linear op rest() -> Unit; }
effect Z : Y { tail op more() -> Int; }
handler H for Z { tail read() { 1 } linear rest() cont k { resume k(()) } tail more() { 2 } }
fn g[y: Y]() -> Int { y.read() }
fn f[z: Z]() -> Int within edges {A} { g[z]() }
fn main() -> Int { with z = H { f[z]() } }
