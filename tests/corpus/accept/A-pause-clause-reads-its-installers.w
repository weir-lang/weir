// corpus.md §5.J A-pause-clause-reads-its-installers ✅ a callee performs a `once` op whose clause performs a `tail` one of what its handler was given
//~ OUTCOME value 1
effect Y { tail op read() -> Int; once op wait() -> Unit; linear op rest() -> Unit; }
handler H for Y {
    tail read() { 1 }
    once wait() cont k { resume k(()) }
    linear rest() cont k { resume k(()) }
}
effect Q { once op q() -> Int; }
handler K[y: Y] for Q shared { once q() cont k { let n = y.read(); resume k(n) } }
fn g[y: Y]() -> Int { with q = K[y] { q.q() } }
fn f[y: Y]() -> Int within edges {A} { g[y]() }
fn main() -> Int { with y = H { f[y]() } }
