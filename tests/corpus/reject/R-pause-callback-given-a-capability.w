// corpus.md §5.J R-pause-callback-given-a-capability ❌ R-Residual: a callee gives its callback a capability with a suspending op: the closure is not seen, so every op counts
// R-Call clause 2: a call with no summary. The closure here pauses.
//~ ERROR R-Residual @12
//~ UNCHECKED violation effect-row
effect Y { tail op read() -> Int; once op wait() -> Unit; linear op rest() -> Unit; }
handler H for Y {
    tail read() { 1 }
    once wait() cont k { resume k(()) }
    linear rest() cont k { resume k(()) }
}
fn g[y: Y](h: fn[y: Y]() -> Unit) -> Int { h[y](); 1 }
fn f[y: Y]() -> Int within edges {A} { g[y](fn[y: Y] || -> Unit { y.rest() }) }
fn main() -> Int { with y = H { f[y]() } }
