// corpus.md §5.J R-pause-finally-waits ❌ R-Residual: a callee installs a handler whose `finally` pauses
//~ ERROR R-Residual @13
//~ UNCHECKED violation effect-row
effect Y { tail op read() -> Int; once op wait() -> Unit; linear op rest() -> Unit; }
handler H for Y {
    tail read() { 1 }
    once wait() cont k { resume k(()) }
    linear rest() cont k { resume k(()) }
}
effect Q { tail op q() -> Int; }
handler K[y: Y] for Q { tail q() { 1 } finally { y.rest() } }
fn g[y: Y]() -> Int { with q = K[y] { q.q() } }
fn f[y: Y]() -> Int within edges {A} { g[y]() }
fn main() -> Int { with y = H { f[y]() } }
