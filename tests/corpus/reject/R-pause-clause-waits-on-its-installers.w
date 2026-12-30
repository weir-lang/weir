// corpus.md §5.J R-pause-clause-waits-on-its-installers ❌ R-Residual: a callee performs an op whose clause pauses through the capability its handler was given
// The op itself suspends to the handler `g` installs, inside the limit; its clause then suspends to `y`, outside.
//~ ERROR R-Residual @14
//~ UNCHECKED violation effect-row
effect Y { tail op read() -> Int; once op wait() -> Unit; linear op rest() -> Unit; }
handler H for Y {
    tail read() { 1 }
    once wait() cont k { resume k(()) }
    linear rest() cont k { resume k(()) }
}
effect Q { once op q() -> Int; }
handler K[y: Y] for Q shared { once q() cont k { y.rest(); resume k(1) } }
fn g[y: Y]() -> Int { with q = K[y] { q.q() } }
fn f[y: Y]() -> Int within edges {A} { g[y]() }
fn main() -> Int { with y = H { f[y]() } }
